import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s33195 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7822284264148849655836) (lf 286725) (lf 286725)) (node (lf 130304007577765) (lf 1130493675550572552) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 792716001010696212) (lf 114912724033677) (lf 114912724033677)) (lf 17248936113)) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 1130493677161185312) (lf 101717107957911) (lf 101717107957911)) (node (lf 118761551708356) (lf 7453367393773962166294) (lf 118761551708356) (lf 118761551708356)) (lf 2105595)) (node (node (lf 5972959241) (lf 125355869110316) (lf 5972959241) (lf 5972959241)) (node (lf 106115691323553) (lf 1130534363252768862) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869853) (lf 7453340380972290916390) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 105563922071696) (lf 8634031099575349706824) (lf 105563922071696) (lf 105563922071696)) (node (lf 126458200178882) (lf 882780300735184904) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007335) (lf 972888577166475338) (lf 15504007335) (lf 15504007335)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 9150503880653881835548) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 1130488178260787212) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 972865486348091412) (lf 14027448523) (lf 14027448523)) (lf 2056439)) (node (node (lf 5436219409) (lf 128657088397396) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 1130534359360454692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 909828290133966874) (lf 14430134423) (lf 14430134423)) (lf 2105537)) (node (node (lf 18143888236565) (lf 9150449851752004452406) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 972852292208459784) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 7969903260431649685546) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408183)) (node (node (lf 1351717) (lf 9150566957436944203852) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 738667307118788620) (lf 14027399305) (lf 14027399305)) (lf 59930564976683) (lf 3473785))) (node (node (node (lf 1188989885118226436) (lf 8634103132980131954716) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 35737416605713) (lf 138000520839188) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513254010118275088) (lf 882809985133166612) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 8121147495)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (node (lf 499741) (lf 1130517867088445482) (lf 499741) (lf 499741)) (node (lf 119311441764553) (lf 999900283084193824) (lf 119311441764553) (lf 119311441764553)) (lf 3260681)) (node (node (lf 2214846487) (lf 119858981978166) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 6493974564656153624584) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 104465953521726) (lf 15772475619) (lf 15772475619)) (lf 3195211)) (node (node (lf 127005875364007) (lf 9150611997831264501844) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 828747003226963980) (lf 129206509478091) (lf 129206509478091)) (lf 7315742797) (lf 3506559))) (node (node (node (lf 95118293049477) (lf 1490998) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 1130522263792844822) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 7453205264187376533526) (lf 14295916691) (lf 14295916691)) (lf 1693419988264583272)) (node (node (lf 118209782145171) (lf 9150485875051465343020) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550638) (lf 1130511271360757822) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610379350219) (lf 7969759141945038684196) (lf 122610379350219) (lf 122610379350219)) (lf 3227927)) (node (node (lf 12819095703) (lf 8634031095177303195712) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 855785093397463048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681061) (lf 7969930293024530235454) (lf 130307497681061) (lf 130307497681061)) (lf 3359067)) (node (node (lf 128654404575394) (lf 9150612001129799385178) (lf 128654404575394) (lf 128654404575394)) (node (lf 51132458688581) (lf 7010528436916257636364) (lf 51132458688581) (lf 51132458688581)) (lf 7449960551) (lf 7379472334386467536924)))) (node (node (node (node (lf 548899) (lf 8633941003393546321948) (lf 548899) (lf 548899)) (node (lf 1062946280693907620) (lf 138001058430984) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 972859988789870612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140753462198480)) (node (node (lf 1695919) (lf 136352864600136) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 138001058627616) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 7969930271034297679894) (lf 52232775720983) (lf 52232775720983)) (lf 2105565)) (node (node (lf 6107160603) (lf 8634103141776224976940) (lf 6107160603) (lf 6107160603)) (node (lf 141300197630113) (lf 7231754255613330292744) (lf 141300197630113) (lf 141300197630113)) (node (lf 12839352759550854397980) (lf 936839988938145830) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3195179)) (node (node (lf 2886000675) (lf 125357748158536) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 909801898499457032) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 999913473465630800) (lf 16577781927) (lf 16577781927)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 8486457122796149047324) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 1130496974353940492) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 855774093314916372) (lf 1695947) (lf 1695947)) (lf 2056419)) (node (node (lf 14026940557) (lf 128657222615126) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 1130507971215212582) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 7674755346455666966554) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 15944730714125) (lf 8633977046484216512566) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 828744803935240200) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 936842187961401386) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391803)) (node (node (lf 15369281699) (lf 136353133035596) (lf 15369281699) (lf 15369281699)) (node (lf 119310502109321) (lf 101164465160204) (lf 119310502109321) (lf 119310502109321)) (lf 13355938164705535475786) (lf 3219847))) (node (node (node (lf 109960827576452) (lf 112161729380396) (lf 109960827576452) (lf 109960827576452)) (node (lf 1369129474381430800) (lf 138003608223764) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027432137) (lf 104460584468500) (lf 14027432137) (lf 14027432137)) (lf 974935)) (node (node (lf 12013756563) (lf 8043600165833586163756) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1130534359763107882) (lf 1564735) (lf 1564735)) (node (lf 1117012018962530504) (lf 7969849211738563002400) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195149)) (node (node (lf 4228112411) (lf 128655075131446) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 7969714090555602108424) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 936859785516154954) (lf 15772442787) (lf 15772442787)) (lf 3457357)) (node (node (lf 126456052433063) (lf 9150566962934502342742) (lf 126456052433063) (lf 126456052433063)) (node (lf 129207314800843) (lf 7969687071156861091852) (lf 129207314800843) (lf 129207314800843)) (lf 7315497005) (lf 105563585773596))) (node (node (node (lf 774704907479523460) (lf 136351656640566) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12349489316) (lf 1130493676758532122) (lf 12349489316) (lf 12349489316)) (node (lf 14698569923) (lf 7453232285785140805654) (lf 14698569923) (lf 14698569923)) (lf 136905775325369)) (node (node (lf 117659959222418) (lf 8412634126500250615852) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015575691422) (lf 1130525565012131902) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245066955) (lf 7969786163542802956324) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (node (lf 15503794371) (lf 972878683709308936) (lf 15503794371) (lf 15503794371)) (node (lf 129757741858980) (lf 7674755369545411149892) (lf 129757741858980) (lf 129757741858980)) (lf 3211615)) (node (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 7010555458514021908492) (lf 44535388872717) (lf 44535388872717)) (lf 13503516619794991923246) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1130517864806744072) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 882790193923571732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140753461969072)) (node (node (lf 2214731789) (lf 1671244) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1130522264463933472) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248672278) (lf 7010483408616565243930) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7986864191)) (node (node (lf 120407060603027) (lf 7527136373262611120182) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027619828400288) (lf 630578721601978376) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832804045) (lf 7453277332776530870314) (lf 14832804045) (lf 14832804045)) (lf 3326251)) (node (node (lf 11476967587) (lf 7896161338824648720460) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 936823496263729160) (lf 57730333810761) (lf 57730333810761)) (lf 66527500755017) (lf 3359091))) (node (node (node (lf 13221568645) (lf 9150548916650155622428) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 1130517865075179532) (lf 12819226795) (lf 12819226795)) (node (lf 1958095) (lf 909820588183601172) (lf 1958095) (lf 1958095)) (lf 1859763)) (node (node (lf 11879587985) (lf 128657491050586) (lf 11879587985) (lf 11879587985)) (node (lf 4228276251) (lf 137999850209318) (lf 4228276251) (lf 4228276251)) (node (lf 5973401685) (lf 7453232291282698944544) (lf 5973401685) (lf 5973401685)) (lf 3416479)) (node (node (lf 121506840682637) (lf 9150503894947532996662) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 7969669054559328321544) (lf 46734412161093) (lf 46734412161093)) (node (lf 1004422578034032798) (lf 7969849220534656024624) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3350935)) (node (node (lf 15369281669) (lf 8486466160781729382484) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 936825693675880460) (lf 50032947060803) (lf 50032947060803)) (lf 131407411765419) (lf 3441021))) (node (node (node (lf 1155085) (lf 1409068) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 1130493676490096662) (lf 12953460909) (lf 12953460909)) (node (lf 941365585509941392) (lf 936859778536783892) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130775)) (node (node (lf 10182981046450943836164) (lf 105564659515436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592311) (lf 1130525564072607792) (lf 4362592311) (lf 4362592311)) (node (lf 136354006221000) (lf 7674755349754201849888) (lf 136354006221000) (lf 136354006221000)) (lf 3326221)) (node (node (lf 6375858207) (lf 9150611981338590085174) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 7453232278088559411208) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162520133) (lf 7453367415764194721854) (lf 59930162520133) (lf 59930162520133)) (lf 3293521)) (node (node (lf 7181033515) (lf 136353804124246) (lf 7181033515) (lf 7181033515)) (node (lf 1053962173398221003) (lf 7453205258689818394636) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15906726061) (lf 119857237147676))) (node (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 138001058578458) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 7453277321781414592534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058410315055288)) (node (node (lf 1543675913) (lf 116559775957036) (lf 1543675913) (lf 1543675913)) (node (lf 35738221944865) (lf 1130517869235929162) (lf 35738221944865) (lf 35738221944865)) (node (lf 9224371956933029675210) (lf 7969849213937586257956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326235)) (node (node (lf 4362346513) (lf 126456722931776) (lf 4362346513) (lf 4362346513)) (node (lf 14430101699) (lf 7674701293364533772296) (lf 14430101699) (lf 14430101699)) (node (lf 1892455) (lf 936856481612562500) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 59926672416781) (lf 138000118751274) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301387) (lf 909828289194442764) (lf 121510062301387) (lf 121510062301387)) (lf 16040911055) (lf 7084369465202851627036)))) (node (node (node (node (lf 106663500726404) (lf 8043699236229295472668) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449485359) (lf 1130534357481406472) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 101165807435796) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 1130500274499485732) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 7453223280784909303834) (lf 122610110881943) (lf 122610110881943)) (lf 210014640521278)) (node (node (lf 119857371906203) (lf 105565330604086) (lf 119857371906203) (lf 119857371906203)) (node (lf 6644392003) (lf 792708304429285384) (lf 6644392003) (lf 6644392003)) (node (lf 1826911) (lf 101166479114282) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 12013854883) (lf 9150539935839179931724) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 999873891047030792) (lf 14027399365) (lf 14027399365)) (lf 1621361843598295112) (lf 3375481))) (node (node (node (lf 882795696314450053) (lf 125354795368476) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16040583343) (lf 137999044263956) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 972874282441244692) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958565)) (node (node (lf 1204243) (lf 2031736) (lf 1204243) (lf 1204243)) (node (lf 1414164371881738266) (lf 855777395541000234) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 66526426865737) (lf 882806692772347936) (lf 66526426865737) (lf 66526426865737)) (lf 3383707)) (node (node (lf 120956816408716) (lf 8043744286519220420662) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681079912863791333380) (lf 7453178234893030866952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 8781623053369664536624) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 1324114368627269666) (lf 126458065109076) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12175328513094859710530) (lf 1071933684510261260) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 9224444023324234301610) (lf 3359103))) (node (node (node (lf 9887797121270329483268) (lf 105565330604086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 138001058545686) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 7453178242589612261398) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 5838921751) (lf 7527172396562072010796) (lf 5838921751) (lf 5838921751)) (node (lf 516127) (lf 138002669437008) (lf 516127) (lf 516127)) (node (lf 52232909840411) (lf 8781623044573571514400) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 14966595743) (lf 8633995066380284166208) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 7674611221371986198536) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280612) (lf 882809987549134910) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490133)) (node (node (lf 129204227498147) (lf 125358956118106) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 7969732107153134878732) (lf 44535388921925) (lf 44535388921925)) (lf 15906676941) (lf 128653330300956))) (node (node (node (lf 647199) (lf 126456722931776) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 1130517866014703642) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 972878684648833046) (lf 121510330785989) (lf 121510330785989)) (lf 893021)) (node (node (lf 5972877321) (lf 117659287601196) (lf 5972877321) (lf 5972877321)) (node (lf 1441187618913386528) (lf 1130534361910591562) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9224371956382669815962) (lf 1071946878650482724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 88521290514576) (lf 9150620994035402981440) (lf 88521290514576) (lf 88521290514576)) (node (lf 117661570236610) (lf 7453367386077380771848) (lf 117661570236610) (lf 117661570236610)) (node (lf 65428391780391) (lf 8781623064364780814404) (lf 65428391780391) (lf 65428391780391)) (lf 3457381)) (node (node (lf 97318390292645) (lf 137997836255240) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 7674755338759085572108) (lf 130305886871749) (lf 130305886871749)) (lf 1076488969238724782) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 548869) (lf 8043645193033766928412) (lf 548869) (lf 548869)) (node (lf 130304007577741) (lf 1130494775062216712) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 101165136265236) (lf 121510062301325) (lf 121510062301325)) (lf 16040730801)) (node (node (lf 1695889) (lf 1638472) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 1130494776672829472) (lf 105015777091751) (lf 105015777091751)) (node (lf 120960574963908) (lf 7674728322658879438870) (lf 120960574963908) (lf 120960574963908)) (lf 2056429)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 630578715964833800) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820749) (lf 7674728331454972461094) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 1335331) (lf 117661166649416) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 7674755336560062316552) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8781623067663315697738) (lf 16577847527) (lf 16577847527)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 8043735265026314502172) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 1130491476795719692) (lf 7449468967) (lf 7449468967)) (node (lf 1712335) (lf 87967909806100) (lf 1712335) (lf 1712335)) (lf 2023651)) (node (node (lf 9731940489) (lf 136353669906516) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 1130496976098770982) (lf 12953526455) (lf 12953526455)) (node (lf 16577716439) (lf 7453340374375221149722) (lf 16577716439) (lf 16577716439)) (lf 3187075)) (node (node (lf 18143888236557) (lf 7822320307239519846454) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 74773770174472) (lf 1663171) (lf 1663171)) (node (lf 122610245099727) (lf 8191264189316566958122) (lf 122610245099727) (lf 122610245099727)) (lf 3424567)) (node (node (lf 1315075282931302404) (lf 125358016593996) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14564270217) (lf 747674506507747340) (lf 14564270217) (lf 14564270217)) (lf 61030076801099) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 9150611967044938924060) (lf 110510650499205) (lf 110510650499205)) (node (lf 11215908654132681342992) (lf 16845832212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858317001) (lf 909831583300042772) (lf 114912858317001) (lf 114912858317001)) (lf 8121147479)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (node (lf 4362575917) (lf 1130522265135022122) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043093) (lf 101165808025632) (lf 136903762043093) (lf 136903762043093)) (lf 3293449)) (node (node (lf 4228128799) (lf 9150566945342316298294) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 828750301493461000) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 909834889216999492) (lf 15504007363) (lf 15504007363)) (lf 3293515)) (node (node (lf 100067236438178) (lf 9150621005030519259220) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410282221763) (lf 7010456379322219577356) (lf 120410282221763) (lf 120410282221763)) (lf 7315742765) (lf 3539327))) (node (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 1130525562327777302) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 7969714098252183502870) (lf 14698602707) (lf 14698602707)) (lf 1693419988264583256)) (node (node (lf 118209782210711) (lf 7822338316140471222316) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550622) (lf 1130514569895690302) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610379350171) (lf 765702103586127908) (lf 122610379350171) (lf 122610379350171)) (lf 3277079)) (node (node (lf 14966579351) (lf 9150539929242110165056) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 882806691161735176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 8191291221909447508030) (lf 125909316706469) (lf 125909316706469)) (lf 3391835)) (node (node (lf 128654538793122) (lf 128658162139236) (lf 128654538793122) (lf 128654538793122)) (node (lf 42336231399437) (lf 7453250294686092181516) (lf 42336231399437) (lf 42336231399437)) (lf 61030076833871) (lf 7895981168451274506268)))) (node (node (node (node (lf 1161964990027153412) (lf 7527172387765978988572) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1062946280693907596) (lf 1130507969201946632) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 82470351585300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140753462198448)) (node (node (lf 113261375897744) (lf 116561923440716) (lf 113261375897744) (lf 113261375897744)) (node (lf 135802102669479) (lf 1130507970812559392) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822162) (lf 936831192845123606) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1941725)) (node (node (lf 10404368998033204142098) (lf 9150611975841031946284) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1153027620231119024) (lf 7453115184498247565320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853205) (lf 8191327237512327004198) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 3422871587) (lf 126457259802696) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745221) (lf 8781559980984648679432) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 1071971067906293840) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 8634031075386093895708) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 1130500272888872972) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 909818389160312852) (lf 14966972619) (lf 14966972619)) (lf 2056403)) (node (node (lf 10805715081) (lf 1785946) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 1130514568285077542) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 8191264180520473935898) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 18143888187405) (lf 7896125297933001785398) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 7010438362724686807048) (lf 15235375299) (lf 15235375299)) (node (lf 122610177982622) (lf 972870984980430890) (lf 122610177982622) (lf 122610177982622)) (lf 3440955)) (node (node (lf 11611185285) (lf 8634103159368411021388) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013001) (lf 855760899175251980) (lf 119311039013001) (lf 119311039013001)) (lf 13355929156955920744490) (lf 3375485))) (node (node (node (lf 13422895236) (lf 116559775957036) (lf 13422895236) (lf 13422895236)) (node (lf 11879702701) (lf 138004682096660) (lf 11879702701) (lf 11879702701)) (node (lf 114912724066449) (lf 909834881834975252) (lf 114912724066449) (lf 114912724066449)) (lf 974903)) (node (node (lf 14161240211) (lf 8412535047308448284716) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 1130507971886301232) (lf 4362592311) (lf 4362592311)) (node (lf 119311374647496) (lf 8191210140623480274976) (lf 119311374647496) (lf 119311374647496)) (lf 3244301)) (node (node (lf 6375596059) (lf 136351656640566) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 720650714149552136) (lf 112713432342661) (lf 112713432342661)) (node (lf 8634112179769926238370) (lf 972888582535184458) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833)) (node (node (lf 1035927981531652258) (lf 125358687682646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314768067) (lf 828750301761896460) (lf 129207314768067) (lf 129207314768067)) (lf 1941739) (lf 112160655638556))) (node (node (node (lf 918820095555379332) (lf 109964048269376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1507506) (lf 1130494776270176282) (lf 1507506) (lf 1507506)) (node (lf 14698569875) (lf 7969741119849947774998) (lf 14698569875) (lf 14698569875)) (lf 141303956054201)) (node (node (lf 117659959279767) (lf 8633995055385167888428) (lf 117659959279767) (lf 117659959279767)) (node (lf 1581121) (lf 138001460822078) (lf 1581121) (lf 1581121)) (node (lf 122610245066907) (lf 792723701350400036) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 35736342749213) (lf 8634058116775067467840) (lf 35736342749213) (lf 35736342749213)) (node (lf 14430101705) (lf 101164197412872) (lf 14430101705) (lf 14430101705)) (node (lf 125909249589412) (lf 909834883848290372) (lf 125909249589412) (lf 125909249589412)) (lf 3244383)) (node (node (lf 24741897609229) (lf 136355146301546) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 7453277316283856453644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943847) (lf 8486276978811053899804)))) (node (node (node (node (lf 1335443) (lf 8412616103305648078876) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 1130522262853320712) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 909811792090447892) (lf 1695823) (lf 1695823)) (lf 140753327751344)) (node (node (lf 3288473613) (lf 125358016593996) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 1130525562998865952) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384979) (lf 7231844337501482516506) (lf 14564384979) (lf 14564384979)) (lf 7449862207)) (node (node (lf 120407194820755) (lf 7822284278442500816950) (lf 120407194820755) (lf 120407194820755)) (node (lf 1597507) (lf 675614712372822024) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 7969786166841337839658) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 12013838499) (lf 116561923440716) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 8191327221019652587528) (lf 48933703852041) (lf 48933703852041)) (lf 66527500738633) (lf 3391859))) (node (node (node (lf 11074117765) (lf 119857237147676) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 1130525561656688652) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 972870983906312212) (lf 16040845519) (lf 16040845519)) (lf 1728691)) (node (node (lf 14027071633) (lf 1867876) (lf 14027071633) (lf 14027071633)) (node (lf 4228210715) (lf 1130534359494672422) (lf 4228210715) (lf 4228210715)) (node (lf 66526426882121) (lf 7453250305681208459296) (lf 66526426882121) (lf 66526426882121)) (lf 3449251)) (node (node (lf 87971467575436) (lf 116560447045686) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530505183301) (lf 675614717875765256) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7969903263730184568880) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 1026915284114751620) (lf 9150548947436481200212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 972854491231715340) (lf 58829979623499) (lf 58829979623499)) (lf 129207851638955) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 125355869110316) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1130494776001740822) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 999910174259494932) (lf 1728595) (lf 1728595)) (lf 16712130743)) (node (node (lf 1237015) (lf 8412580083304722071596) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1130534360165761072) (lf 4362592303) (lf 4362592303)) (node (lf 136354006204616) (lf 7969903254934091546656) (lf 136354006204616) (lf 136354006204616)) (lf 3162383)) (node (node (lf 10805829787) (lf 9150639002936354357302) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 7674593206973476683784) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930430971973) (lf 7674728344649111994430) (lf 59930430971973) (lf 59930430971973)) (lf 3342673)) (node (node (lf 7181000739) (lf 9150611998930776129622) (lf 7181000739) (lf 7181000739)) (node (lf 1053962173263995074) (lf 7969714092754625363980) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1941733) (lf 1277980))) (node (node (node (lf 253969) (lf 119859653066816) (lf 253969) (lf 253969)) (node (lf 34638307680295) (lf 1130507970409906202) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 7969786155846221561878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140754200232120)) (node (node (lf 5972877333) (lf 8412670155297269645356) (lf 5972877333) (lf 5972877333)) (node (lf 11806208975238779502624) (lf 1130522267282505802) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9224371956933029675162) (lf 936838889426518052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773)) (node (node (lf 106113677910173) (lf 128655746220096) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503843523) (lf 7969849198544423469064) (lf 15503843523) (lf 15503843523)) (node (lf 61029942616103) (lf 8781587035567761784900) (lf 61029942616103) (lf 61029942616103)) (lf 3375461)) (node (node (lf 90673421238059478307651620) (lf 138001460928574) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323595) (lf 7453340366678639755276) (lf 130306155323595) (lf 130306155323595)) (lf 16040911023) (lf 7379517370382741323804)))) (node (node (node (node (lf 1089541) (lf 112160655638556) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 76973665845260) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 855771894291628052) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 5435957257) (lf 1736788) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1130507971080994852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577667287) (lf 7453232287984164061210) (lf 16577667287) (lf 16577667287)) (lf 210014103650366)) (node (node (lf 119857237680274) (lf 8412580088802280210486) (lf 119857237680274) (lf 119857237680274)) (node (lf 1614019) (lf 101164196724744) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 7453340383171314171946) (lf 6376087639) (lf 6376087639)) (lf 3309873)) (node (node (lf 15235080355) (lf 117661435084876) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 675616911396077580) (lf 14564270277) (lf 14564270277)) (lf 1925227) (lf 3408249))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 137999446966292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 104465953177620) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958549)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371881672730) (lf 1130507971483648042) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 5973385289) (lf 909828290536620064) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 120957017759884) (lf 117659958689846) (lf 120957017759884) (lf 120957017759884)) (node (lf 112713432342723) (lf 7674539163777948139528) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772459235) (lf 909831590682116158) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 1324114369164197927) (lf 128657088397396) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12175328519692063703115) (lf 7231799293808627335180) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 9224435015574619766954) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 112162400469046) (lf 95118293082253) (lf 95118293082253)) (node (lf 450611) (lf 1130507970141470742) (lf 450611) (lf 450611)) (node (lf 14430150867) (lf 6493974572352735019030) (lf 14430150867) (lf 14430150867)) (lf 1117028512710705334)) (node (node (lf 10256777044239291965458) (lf 7822320301741961707564) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4228309039) (lf 138003206307928) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 7453232293481722200100) (lf 50033349713947) (lf 50033349713947)) (lf 3293455)) (node (node (lf 10671579287) (lf 7896161332227578953792) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 7969759126551875895304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678058756990325784612) (lf 7674755366246876266558) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359063)) (node (node (lf 95669055742114) (lf 126458467762266) (lf 95669055742114) (lf 95669055742114)) (node (lf 51132727140427) (lf 738667311682322444) (lf 51132727140427) (lf 51132727140427)) (lf 15906676909) (lf 136349911810076))) (node (node (node (lf 647215) (lf 136352327729216) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 1130522264061280282) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237829) (lf 7453340372176197894166) (lf 121510599237829) (lf 121510599237829)) (lf 892989)) (node (node (lf 2214764553) (lf 9150548925446248644652) (lf 2214764553) (lf 2214764553)) (node (lf 106115691389105) (lf 1130525566220091472) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810525) (lf 7453250308979743342630) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 105563922088092) (lf 112163608428616) (lf 105563922088092) (lf 105563922088092)) (node (lf 126457663258818) (lf 7674728314962298044424) (lf 126457663258818) (lf 126457663258818)) (node (lf 13208400242012188368994) (lf 999906876395864132) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539301)) (node (node (lf 97318390292621) (lf 1130485978969063432) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 7969903243938975268876) (lf 112713566560397) (lf 112713566560397)) (lf 16040960209) (lf 100066027552796))))) (node (node (node (node (node (lf 286739) (lf 105563585773596) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 1130496974085505032) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 855766396733407252) (lf 130306155323533) (lf 130306155323533)) (lf 15906513073)) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 1130496975696117792) (lf 105015777091735) (lf 105015777091735)) (node (lf 120960776315076) (lf 7969876227838769135638) (lf 120960776315076) (lf 120960776315076)) (lf 2056413)) (node (node (lf 50029725442067) (lf 128654404042796) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197695665) (lf 5682227753418909384712) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 7969876236634862157862) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 2617548835) (lf 119860189937736) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 7969903241739952013320) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 8191327260602071187536) (lf 135805726941351) (lf 135805726941351)) (lf 3391851))) (node (node (node (lf 1409392645) (lf 116558702215196) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 1130493675819008012) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 765702099425329172) (lf 14966989007) (lf 14966989007)) (lf 2023635)) (node (node (lf 10805715085) (lf 119861129461846) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1130500274633703462) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 7674728324857902694426) (lf 14967038103) (lf 14967038103)) (lf 3195139)) (node (node (lf 33537319477275) (lf 7896107283534492270646) (lf 33537319477275) (lf 33537319477275)) (node (lf 1728707) (lf 5903633718300100444168) (lf 1728707) (lf 1728707)) (node (lf 122610245099679) (lf 909820590197129258) (lf 122610245099679) (lf 122610245099679)) (lf 3522871)) (node (node (lf 11611185315) (lf 126457528238156) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013061) (lf 765688905285664780) (lf 119311039013061) (lf 119311039013061)) (lf 61030076604459) (lf 3539321))) (node (node (node (lf 9664798852) (lf 100067101294636) (lf 9664798852) (lf 9664798852)) (node (lf 1369121227842879504) (lf 138001460477972) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448525) (lf 972881979022753812) (lf 14027448525) (lf 14027448525)) (lf 8121147447)) (node (node (lf 12013723795) (lf 7084369473998944649260) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 1130525563669954602) (lf 4362575901) (lf 4362575901)) (node (lf 136903762043081) (lf 7231979448788838760480) (lf 136903762043081) (lf 136903762043081)) (lf 3326217)) (node (node (lf 6375612447) (lf 125356540198966) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 7010483398720960593928) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 936856486981271620) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 126455515504802) (lf 119861129461846) (lf 126455515504802) (lf 126455515504802)) (node (lf 129206375243971) (lf 7231817308207136849932) (lf 129206375243971) (lf 129206375243971)) (lf 7315693645) (lf 94568469331996))) (node (node (node (lf 112711552835717) (lf 126456051843126) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 1130534358420930582) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 720658410730946582) (lf 14430134467) (lf 14430134467)) (lf 1693419988130267224)) (node (node (lf 100066162565266) (lf 8043699245025388494892) (lf 100066162565266) (lf 100066162565266)) (node (lf 105565935485086) (lf 1130517868430622782) (lf 105565935485086) (lf 105565935485086)) (node (lf 121510733439179) (lf 7010555471708161441828) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 14966841503) (lf 117660629778496) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 909828288926007304) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307497435301) (lf 936853183077679166) (lf 130307497435301) (lf 130307497435301)) (lf 3490139)) (node (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 7969759128750899150860) (lf 51132458688525) (lf 51132458688525)) (lf 7449960527) (lf 8043555121041219354652)))) (node (node (node (node (lf 1204357) (lf 7822320292945868685340) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1130511267736879112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 101165404733460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723101360)) (node (node (lf 1187857) (lf 117661435084876) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1130514567882424352) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 972859989864153110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140754267504860)) (node (node (lf 87421711769747) (lf 8634112148975479734316) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620231119008) (lf 7674476113383164837896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832853197) (lf 972868785957175334) (lf 14832853197) (lf 14832853197)) (lf 3260715)) (node (node (lf 6644097059) (lf 128656283091016) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 7969930263337716285448) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 999917871512141912) (lf 66527500755045) (lf 66527500755045)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 9150539909450900865052) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 1130507969470382092) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 972868784883023892) (lf 16040714443) (lf 16040714443)) (lf 2056371)) (node (node (lf 11879456905) (lf 125358956118106) (lf 11879456905) (lf 11879456905)) (node (lf 4228358171) (lf 1130517866820010022) (lf 4228358171) (lf 4228358171)) (node (lf 48934106603593) (lf 936833391868379162) (lf 48934106603593) (lf 48934106603593)) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 8043699250522946633782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 7453160220494521352200) (lf 1613893) (lf 1613893)) (node (lf 122610177917086) (lf 909828291610361904) (lf 122610177917086) (lf 122610177917086)) (lf 3506491)) (node (node (lf 15369347237) (lf 9150611993433217990732) (lf 15369347237) (lf 15369347237)) (node (lf 972891882211803272) (lf 882782497342128140) (lf 972891882211803272) (lf 972891882211803272)) (lf 131407411962059) (lf 3391869))) (node (node (node (lf 13422952585) (lf 117659287601196) (lf 13422952585) (lf 13422952585)) (node (lf 12953460911) (lf 1130488178931875862) (lf 12953460911) (lf 12953460911)) (node (lf 14027432081) (lf 936856480001851412) (lf 14027432081) (lf 14027432081)) (lf 7986667575)) (node (node (lf 945853788618670227) (lf 8633895976193365557292) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 532543) (lf 1130514568956166192) (lf 532543) (lf 532543)) (node (lf 136354006221012) (lf 7453367399271520305184) (lf 136354006221012) (lf 136354006221012)) (lf 3260685)) (node (node (lf 4228112407) (lf 8486529194683838267446) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 7453223270889304653832) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 114361558171728) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (node (lf 981897982156300482) (lf 7010483400919983849484) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906726117) (lf 116558702215196))) (node (node (node (lf 918828891648401540) (lf 112163071557696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1458340) (lf 1130496975293464602) (lf 1458340) (lf 1458340)) (node (lf 8043744303020015894674) (lf 7453250300183650320406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140754200477912)) (node (node (lf 963870386419851410) (lf 9150503889449974857772) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738356260913) (lf 1130534361105285182) (lf 35738356260913) (lf 35738356260913)) (node (lf 122610245001371) (lf 909828290805055524) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 4362346525) (lf 9150566950839874437184) (lf 4362346525) (lf 4362346525)) (node (lf 15503843529) (lf 7231979435594699227144) (lf 15503843529) (lf 15503843529)) (node (lf 1062975421309026468) (lf 7969930296323065118788) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277151)) (node (node (lf 26941055082509) (lf 137998776573974) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 7969786150348663422988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943823) (lf 8633850931400998748188)))) (node (node (node (node (lf 1597587) (lf 8633977032190565351452) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1130525561388253192) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 972862187813158932) (lf 5436465227) (lf 5436465227)) (lf 958547)) (node (node (lf 5435957261) (lf 126457528238156) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 1130534359092019232) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967054551) (lf 7453205266386399789082) (lf 14967054551) (lf 14967054551)) (lf 210014640652382)) (node (node (lf 86871888846994) (lf 7896071254737473241142) (lf 86871888846994) (lf 86871888846994)) (node (lf 5033730115) (lf 693629111150739464) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 792726999885283370) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 15235063971) (lf 8412670172889455689804) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 972852293282758664) (lf 57729796874249) (lf 57729796874249)) (lf 1621353597059760200) (lf 3424627))) (node (node (node (lf 13221601413) (lf 8634058096983858167836) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 1130534357749841932) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 855780690384781332) (lf 1712209) (lf 1712209)) (lf 1126035161941164210)) (node (node (lf 14027202705) (lf 1884262) (lf 14027202705) (lf 14027202705)) (node (lf 3422904347) (lf 1130500274902138922) (lf 3422904347) (lf 3422904347)) (node (lf 5973401673) (lf 7453277327278972731424) (lf 5973401673) (lf 5973401673)) (lf 3514795)) (node (node (lf 120957017759898) (lf 8486457137089800208438) (lf 120957017759898) (lf 120957017759898)) (node (lf 55531042054213) (lf 5903651732698609958920) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 8191327243009885143088) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 999876089398591500) (lf 58829979639883) (lf 58829979639883)) (lf 9224444023324234498250) (lf 3506557))) (node (node (node (lf 9887652997286160605188) (lf 126455380754476) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12953460881) (lf 1130496975025029142) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 1071967769371164692) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 3691175955) (lf 8486367059599694495788) (lf 3691175955) (lf 3691175955)) (node (lf 4362592287) (lf 138001461477438) (lf 4362592287) (lf 4362592287)) (node (lf 1794139) (lf 8191327234213792120864) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 10805829783) (lf 109964048269376) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 7969741112153366380552) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 7969876249829001691198) (lf 57731139018789) (lf 57731139018789)) (lf 3391829)) (node (node (lf 10994736874783114616866) (lf 9150621006130030886998) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1053962173398212802) (lf 7010501415318493364236) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1941709) (lf 125354795368476))) (node (node (node (lf 647185) (lf 1572928) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 1130511268944838682) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237843) (lf 855785094336987158) (lf 121510599237843) (lf 121510599237843)) (lf 2056427)) (node (node (lf 2214780937) (lf 8486457131592242069548) (lf 2214780937) (lf 2214780937)) (node (lf 1441187619047702576) (lf 1130525565817438282) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224371956933029609626) (lf 8191327236412815376420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178789)) (node (node (lf 106113677893777) (lf 136352327729216) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503909059) (lf 8191210127429340741640) (lf 15503909059) (lf 15503909059)) (node (lf 65427989127207) (lf 8191327254005001420868) (lf 65427989127207) (lf 65427989127207)) (lf 3391845)) (node (node (lf 90673421238057828838834188) (lf 138003608412254) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 855760901994168332) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994831) (lf 7527091322972686172188)))) (node (node (node (node (lf 872488965) (lf 8412634117704157593628) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 137998104690700) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 882793492458504212) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 3288604689) (lf 125358553464916) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1130514568150859812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384919) (lf 7453250302382673575962) (lf 14564384919) (lf 14564384919)) (lf 2105593)) (node (node (lf 119857371898002) (lf 8486367065097252634678) (lf 119857371898002) (lf 119857371898002)) (node (lf 13624713411) (lf 855758700151996424) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 7453367404769078444074) (lf 6376087631) (lf 6376087631)) (lf 3326257)) (node (node (lf 12013887651) (lf 9150548943038434689100) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 693631310173995020) (lf 13490495625) (lf 13490495625)) (lf 61030211084363) (lf 3424633))) (node (node (node (lf 1140924421) (lf 128653330300956) (lf 1140924421) (lf 1140924421)) (node (lf 1450033) (lf 137999849668628) (lf 1450033) (lf 1450033)) (node (lf 1513254010252525584) (lf 111063023042580) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2023543)) (node (node (lf 1812111379) (lf 128658162139236) (lf 1812111379) (lf 1812111379)) (node (lf 532541) (lf 909820591069544490) (lf 532541) (lf 532541)) (node (lf 8120901717) (lf 936849888300892192) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 1302559) (lf 8412679167994082541622) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 7969687068957837836296) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 972881985465417790) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 10847144912193109418018) (lf 136353669906516) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12175328519692063694914) (lf 7453160222693544607756) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1941613) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 116560447045686) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499315) (lf 1130514567211335702) (lf 1499315) (lf 1499315)) (node (lf 14698586323) (lf 828750302432985110) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 100615985488019) (lf 7896107278036934131756) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 138003608961118) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287955625000986) (lf 7010528450110397169700) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326223)) (node (node (lf 12819095707) (lf 116561118134336) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 8781415865796572561416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 7969903271426765963326) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 1053937981860438178) (lf 128657491050586) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 59928820162635) (lf 7453232280287582666764) (lf 59928820162635) (lf 59928820162635)) (lf 15906480301) (lf 6715389547731715719196))) (node (node (node (lf 1216014783430770704) (lf 112163608428616) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11437512784544503578646) (lf 1130525562596212762) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573217476) (lf 7969849206241004863510) (lf 990910679573217476) (lf 990910679573217476)) (lf 761917)) (node (node (lf 5972959253) (lf 119858310889516) (lf 5972959253) (lf 5972959253)) (node (lf 106115691389089) (lf 1130534362313244752) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869909) (lf 7453277330577507614758) (lf 6241869909) (lf 6241869909)) (lf 3211559)) (node (node (lf 864779649745649808) (lf 8043735289215570313288) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 126458200129730) (lf 7969876220142187741192) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040911075) (lf 936859780147445834) (lf 16040911075) (lf 16040911075)) (lf 3457383)) (node (node (lf 95119232770189) (lf 1130488177992351752) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 936825695286984716) (lf 121510062301381) (lf 121510062301381)) (lf 16040960177) (lf 8633895967397272535068))))) (node (node (node (node (node (lf 548883) (lf 8486367050803601473564) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 1130500272620437512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 909809593067159572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248690353)) (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 1130500274231050272) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 7674755344256643710998) (lf 1761367) (lf 1761367)) (lf 2105581)) (node (node (lf 6107144219) (lf 136350985551916) (lf 6107144219) (lf 6107144219)) (node (lf 141300197695649) (lf 5903588682303826657288) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241755165) (lf 7969930279830390702118) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 2885984291) (lf 8634058121173113978952) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 8191264170624869285896) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 972891875701358672) (lf 16040911015) (lf 16040911015)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 8412670146501176623132) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 1130494775330652172) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 792723697592205332) (lf 16040730831) (lf 16040730831)) (lf 2023603)) (node (node (lf 11879456909) (lf 1753174) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 138001058676774) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577650839) (lf 882790196339834906) (lf 16577650839) (lf 16577650839)) (lf 3219847)) (node (node (lf 51129505521691) (lf 109963377180726) (lf 51129505521691) (lf 51129505521691)) (node (lf 1859779) (lf 6493929528659879837704) (lf 1859779) (lf 1859779)) (node (lf 122610177982670) (lf 8781559999676346351658) (lf 122610177982670) (lf 122610177982670)) (lf 3359035)) (node (node (lf 125905692565667) (lf 128656551526476) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 792710503452540940) (lf 114912455598217) (lf 114912455598217)) (lf 58830516477995) (lf 3187075))) (node (node (node (lf 109960827576452) (lf 105564659515436) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 138002265882644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448521) (lf 999903577189629972) (lf 14027448521) (lf 14027448521)) (lf 974951)) (node (node (lf 14161207443) (lf 7379517379178834346028) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 138000118644778) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 7453340377673756033056) (lf 136903762026697) (lf 136903762026697)) (lf 3178765)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 7453205256490795139080) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 107764488405060) (lf 15772442819) (lf 15772442819)) (lf 3391821)) (node (node (lf 126456052375714) (lf 8634058128869695373398) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 7453178237092054122508) (lf 129207314784459) (lf 129207314784459)) (lf 7315693613) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 128655075131446) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606373) (lf 1130491477735243802) (lf 12416606373) (lf 12416606373)) (node (lf 14430134419) (lf 7969732112650693017622) (lf 14430134419) (lf 14430134419)) (lf 141303956299961)) (node (node (lf 117658348609682) (lf 112161729380396) (lf 117658348609682) (lf 117658348609682)) (node (lf 864796144030826654) (lf 1130522266477199422) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 121510733373595) (lf 7453277329477995986980) (lf 121510733373595) (lf 121510733373595)) (lf 3326231)) (node (node (lf 8191210140627843104918) (lf 9150548936441364922432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430052547) (lf 936849886690279432) (lf 14430052547) (lf 14430052547)) (node (lf 129757741859012) (lf 972881980096708670) (lf 129757741859012) (lf 129757741859012)) (lf 3178845)) (node (node (lf 26941055131685) (lf 128658296356966) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 765688909446594572) (lf 59928551710733) (lf 59928551710733)) (lf 7449927727) (lf 94568469331996)))) (node (node (node (node (lf 1335429) (lf 8043681221830785957916) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 1130514566271811592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 855768595756695572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153052362329948336)) (node (node (lf 1140957193) (lf 119860458373196) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 1130517866417356832) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557713788950) (lf 828750302701420570) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986864223)) (node (node (lf 120407194837147) (lf 7379562420672666271798) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231053472) (lf 7969624018563054534664) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832853149) (lf 7010555475006696325162) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 8191291192222633558024) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 1071975465952804952) (lf 57731273498697) (lf 57731273498697)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 1130514566540247052) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 792726996127137812) (lf 1827023) (lf 1827023)) (lf 1859795)) (node (node (lf 14026940553) (lf 126458467762266) (lf 14026940553) (lf 14026940553)) (node (lf 4093992987) (lf 1130525563401519142) (lf 4093992987) (lf 4093992987)) (node (lf 66526426882133) (lf 972862188887408666) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 88521223397517) (lf 112162400469046) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505150531) (lf 7674521149379438624776) (lf 55530505150531) (lf 55530505150531)) (node (lf 122609909481630) (lf 7453340386469849055280) (lf 122609909481630) (lf 122609909481630)) (lf 3522875)) (node (node (lf 125905692565637) (lf 117661971955796) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 909804095509004300) (lf 1663051) (lf 1663051)) (lf 131407411962027) (lf 3416479))) (node (node (node (lf 109960827576452) (lf 119858310889516) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751766673) (lf 1130491477466808342) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 972885277557686292) (lf 14027399313) (lf 14027399313)) (lf 16712130791)) (node (node (lf 5704491029) (lf 7527136367765052981292) (lf 5704491029) (lf 5704491029)) (node (lf 35738356211743) (lf 1130517867491098672) (lf 35738356211743) (lf 35738356211743)) (node (lf 1117012018962530504) (lf 7969876233336327274528) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293453)) (node (node (lf 6375596055) (lf 8634103147273783115830) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 738665112659066888) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930430972003) (lf 118759604682840) (lf 59930430972003) (lf 59930430972003)) (lf 3244369)) (node (node (lf 7181017131) (lf 128657222615126) (lf 7181017131) (lf 7181017131)) (node (lf 1053955576194228418) (lf 7231844329804901122060) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 15906726093) (lf 117658213859356))) (node (node (node (lf 918828892453732493) (lf 116561118134336) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1507492) (lf 1130500273828397082) (lf 1507492) (lf 1507492)) (node (lf 51132995510293) (lf 7010555464011580047382) (lf 51132995510293) (lf 51132995510293)) (lf 140754200477880)) (node (node (lf 2214780949) (lf 7896161321232462676012) (lf 2214780949) (lf 2214780949)) (node (lf 35738356162593) (lf 1130514570298343492) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 7453340379872779288612) (lf 120410684874907) (lf 120410684874907)) (lf 3293467)) (node (node (lf 35736342732817) (lf 125357211287616) (lf 35736342732817) (lf 35736342732817)) (node (lf 15503909065) (lf 7453340364479616499720) (lf 15503909065) (lf 15503909065)) (node (lf 129757741613220) (lf 8191291225207982391364) (lf 129757741613220) (lf 129757741613220)) (lf 3318163)) (node (node (lf 59926672416805) (lf 137999447662624) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 792710507210866700) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597603) (lf 9150485866255372320796) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 137997836943368) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 792721498568917012) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 2214731785) (lf 128656551526476) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 1130496975964553252) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653084887) (lf 7969714100451206758426) (lf 135804653084887) (lf 135804653084887)) (lf 210014640652350)) (node (node (lf 981871590655615122) (lf 8043645207327418089526) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5570650179) (lf 720650709317615624) (lf 5570650179) (lf 5570650179)) (node (lf 995415378645057692) (lf 909828291207708714) (lf 995415378645057692) (lf 995415378645057692)) (lf 3211569)) (node (node (lf 11476983971) (lf 8634031101774372962380) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 8781623031379431981064) (lf 57730333745161) (lf 57730333745161)) (lf 1621361843598311496) (lf 3252619))) (node (node (node (lf 13221798021) (lf 9150566931048665137180) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 137998775795732) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 909823886718533652) (lf 44535523156041) (lf 44535523156041)) (lf 991349)) (node (node (lf 7674638256168252833928) (lf 1917034) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414164371881738282) (lf 138001058709546) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8120901719) (lf 855785095008075808) (lf 8120901719) (lf 8120901719)) (lf 3547567)) (node (node (lf 990879889489084556) (lf 9150539923744552026166) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 7231817306008113594376) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 972874283515314224) (lf 7181475939) (lf 7181475939)) (lf 3440961)) (node (node (lf 1324087980348203042) (lf 125358553464916) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12175256455500821782594) (lf 76972793430028) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 9224444023324234498218) (lf 3539325))) (node (node (node (lf 9887797112474236461060) (lf 128654404042796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 864788446912544912) (lf 1130500273559961622) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107603027) (lf 118754235842580) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 3691241495) (lf 8633941012189639344172) (lf 3691241495) (lf 3691241495)) (node (lf 516151) (lf 138002266783818) (lf 516151) (lf 516151)) (node (lf 51133398212635) (lf 972865487422292000) (lf 51133398212635) (lf 51133398212635)) (lf 3244303)) (node (node (lf 12819112095) (lf 112163071557696) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 7453250292487068925960) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304280644) (lf 8191237178713918963774) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597)) (node (node (lf 129204361732267) (lf 9150639020528540401750) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 7453223273088327909388) (lf 1679437) (lf 1679437)) (lf 1941677) (lf 126454307012636))) (node (node (node (lf 385055) (lf 125357211287616) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 1130514567479771162) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 909828289865531414) (lf 119311307530437) (lf 119311307530437)) (lf 2056411)) (node (node (lf 5972959255) (lf 8634031084182186917932) (lf 5972959255) (lf 5972959255)) (node (lf 1441187619047702560) (lf 138002266128458) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9224362949183415074970) (lf 8781623046772594769956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 864779649745649808) (lf 8634103152771341254720) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503909071) (lf 855758702970912776) (lf 15503909071) (lf 15503909071)) (node (lf 61029808365607) (lf 972885278631592004) (lf 61029808365607) (lf 61029808365607)) (lf 3424613)) (node (node (lf 90673421238059478307602444) (lf 1130480481410842632) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 7453367388276404027404) (lf 121509793849541) (lf 121509793849541)) (lf 131407411994799) (lf 7896026204447548293148)))) (node (node (node (node (lf 1409359877) (lf 8633995046589074866204) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 1130485979237498892) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 909815090625380372) (lf 7449862223) (lf 7449862223)) (lf 13651122103079349665842)) (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 1130525563267301412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038163) (lf 7453277323980437848090) (lf 14967038163) (lf 14967038163)) (lf 17249018049)) (node (node (lf 1286173) (lf 8633941017687197483062) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 909801896485748744) (lf 14161584323) (lf 14161584323)) (node (lf 6376087583) (lf 7674755355251759988778) (lf 6376087583) (lf 6376087583)) (lf 3359031)) (node (node (lf 15235113123) (lf 119860458373196) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 720652908340871180) (lf 14564335817) (lf 14564335817)) (lf 61030211084331) (lf 3449251))) (node (node (node (lf 4899086345) (lf 136349911810076) (lf 4899086345) (lf 4899086345)) (node (lf 35737416622125) (lf 138000118136852) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010252492816) (lf 118759604551700) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 991351)) (node (node (lf 1812127763) (lf 136354743648356) (lf 1812127763) (lf 1812127763)) (node (lf 499757) (lf 1130514568553513002) (lf 499757) (lf 499757)) (node (lf 8120901705) (lf 972878685319921696) (lf 8120901705) (lf 8120901705)) (lf 3227913)) (node (node (lf 2214846491) (lf 9150548930943806783542) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 693629116385280008) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 999903583229689918) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 127005875298467) (lf 8634103163766457532500) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 7674521151578461880332) (lf 120410416455883) (lf 120410416455883)) (lf 7315742821) (lf 3441023))) (node (node (node (lf 112711552868493) (lf 119858981978166) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 1130517865746268182) (lf 1466531) (lf 1466531)) (node (lf 14295916739) (lf 7010483406417541988374) (lf 14295916739) (lf 14295916739)) (lf 13872496543863466164312)) (node (node (lf 118208171532435) (lf 109962706092076) (lf 118208171532435) (lf 118208171532435)) (node (lf 864796144030826654) (lf 138004682702958) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765561280206010400794) (lf 7453250307880231714852) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195157)) (node (node (lf 14966579355) (lf 8486457142587358347328) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 7453277314084833198088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304034852) (lf 8191264200311683235902) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490135)) (node (node (lf 128654538801323) (lf 136354072559706) (lf 128654538801323) (lf 128654538801323)) (node (lf 44535388921869) (lf 747674510937079820) (lf 44535388921869) (lf 44535388921869)) (lf 1957999) (lf 7084324429206577840156))) (node (node (node (lf 1302673) (lf 116561655005256) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 1130534358689366042) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960776315090) (lf 8191210135125922136086) (lf 120960776315090) (lf 120960776315090)) (lf 1711431637323710524)) (node (node (lf 5972860937) (lf 8634058105779951190060) (lf 5972860937) (lf 5972860937)) (node (lf 141300197744825) (lf 1130525566756962392) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241869901) (lf 909828290939273254) (lf 6241869901) (lf 6241869901)) (lf 3227943)) (node (node (lf 105563922088080) (lf 116561655005256) (lf 105563922088080) (lf 105563922088080)) (node (lf 126458200178888) (lf 8191237149027105013768) (lf 126458200178888) (lf 126458200178888)) (node (lf 131407143526567) (lf 8191327257303536304202) (lf 131407143526567) (lf 131407143526567)) (lf 3228009)) (node (node (lf 97318390243469) (lf 1130491476527284232) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 720658405899026452) (lf 130306155323589) (lf 130306155323589)) (lf 17248936145) (lf 9150404801462079504412))))))
set_option maxRecDepth 524288 in
private def p33195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a4a0e8c6830cea074471f824f046a2b7c1048e93832e078a56fc24f15be39ce17d8e5b85060b82127ce3f15422acc0c281d103ca1a0c127807300ee04f472d8a951d062b4c104823105d20b941fac27105d63a5a127ce3f15422acc0c28e93049e074474c8ad3045607ec564821b1ce60fd41748271036e1bfc3cb86d70116104c03e43f583a23a4c0fd8ac9043605945808e4d00fa1b5c35586ff1cba09c41fa4e739d263a645698e83152a093c04b8e7287eb0fd41704e999c7e2a84559818503a20794341823d041208c474c8e63013a2a5473c8ade9d3308c412784131c9a022c0b28b009cc7085403e8e570dae0bac35582e10dfe09c40db4e519ca21bea729c6771ca6395c57e8e4d1cc538fe71f8e991432292c56f80f1050a299273ac12f1cf938fe73a8a951c7e0b8273ace7514323a667498033049e011274bc2431bda06da74ac7a70df53a4e0e88e8b1d062a54749816114ca03bc5254e9383a23a2c11583f505c93a1e26c8e869d231ea43754e8b8d0619d4105820f04623a32127c1d10d0619d403f808105ca093c745820b1d1f083c746c19103c53a2e0e8807f01020b941278ad305d6392c0f286810152029457e8a950622396c1418ab3042a394a744c07d0da61a8c3a584389d0f042c37586a71d0b1b5403e4e8382ae3a061158e7f86020b920e8c1d115bd390e3408e429cfb19dc08c4e7b80fe095a73cc15705fa0b9273bc15d1c7139d607d8a4a9cdf1b8c3c487009ca31e9c35d41d19cde394415181d11cce2b2434282e500fe05740ab825715a6079c0f48aa1146a00cc09a80689cdf39441428a6503a2399c564808104562b4c0f381e9154228d40198a4b008a03c450c4e5183a2399c56482e11c960bf417d8a9515a6079c0f48aa1146a00cc525804501f6286236fc7a90dbd393e01780449c7f0bf456f43f585f62b7a171c3f507a1074e357870283a319dc33a884f03a205940ae8b0114fe136471f41d18cea215c7338ac903a2074c17189010b7e14dc33b884f1c9e0b2472882e105ca09c4040823504562acc56981b70dfe1aac36b8e6f00fa024c04c8a351ce72864738c02d008939be72683b50d3616a43de87858f5e1e12728cadf05d619d442b8e671592074472782fd05f62a54569809d1cae104c7284e6d850a0392735c70300fa1abc36d4e698cee3962733c6751ccb08c40ef4e639b862c02727ce5b152a393c53f814714ca2b7c730c2851cbf0bf41704e4f9cb62a5409e80730cee046408f812f149628d401280550d921a9c38b8e4e87530ea40254e4f9cb62a5409e807700e6393c17282eb0602090c5694e5b827a19dc09f81411cb539760c481b69c9f04f433b80891c9e19dc0a7814b1cb7299453f8e598186047272bc2431cab01f438a87a70da5394e33b86750142090c38a86a30da601f420a8e3e9ca319dc04e82430e2a1a8c369807d1c9a393e2968b009c9b19dc33a841b1c7f37c457c42e38d061a04171822b0c150b8e1718e4b05d205840ab8a65152a38fc07a8a189c7f38fc0224e4b80fe392604082e89c8f063c0e14e45831e0712721c081015a390618882e49c7f1a0c314802f006215b271ec63f0d2e367432f4e3b80620e9a71cc67702390b8e17186830d0218a431085670b1637143044da18c7e3682171c28315bd0b86171808505c138de04382e49c6b0d1c392c51108f91ade35b87249c6706640cd86348cc711cc3ac86630d6b1ad43d14e318e660bda35cc7990d721ee4717c63f0d31382e70587268d671e74359873705e938b612e826a9c2b059470a82e49c571a743364e299bbe0062713c6b90e65389639986b90f72387a711c191006606ca710c45b098611fa70fc64b0d31387622d8e1b8a2611fa70cc2f704fa385e399871f8f761c7a70ac0890a5d384e31b86629c2314343464e0f81b209f2706c5150f2b175434647658f2a187a3abc79f0ead1cb63b287710e591d863dd87609c171eec3cc4e098162095a391c6b30e4609f23adc7bb0eb5381e12a824d0115381600980150a95380e3148db49c0308c40ed4dff845e07726fec5cf0a1a0f1c2034dfb8c9637e6168827a9bef003400a835c9beb129424f80cc9be702b40224dcb8646372a6f8c42906460f526f7c2451bdb1bec3d387149bd701fc041852c8a5312942944de98106021c0bc4de786f619541bc4de58156011a6f1c7890dc5378633f87770f3e1ec26efc193032a18d26eec42906f1376e336864f0ca20e026ecc0b30756011a6ebc0ab02aa05da6eac4330115374e311862f095110f620a843c9ba305540bc4181815601120bdc18100fe05ea0bec08502f9373e05680489b9b1e9c3a54dcb88520f326e4ca0f09b228526e3c4a90caa37126dfc31d1b7d371621183990a570c6c1bd45278a56021c2934dc382b210942964dc188460e841bd43a7815e0e9c0234dbf87de10841e64dbd88460e841bc4dbb8cfe0bd43d687af0e6936e60d881a9003136de3158db58a2a1a326d9c7bb0f5536c611981de9b5f065c0ed4dad8c6e19842ac8dab8f361dd63d787749b5307cc6d3c67f0e261e3c3d94da58c6618940ad815d0539137e27f83b309bd368e319826a9b23161c6c84da18cc2367e34b8d9d8f32366e3dd87b89b3318dc32286629b2f117c23080189b2b096c1658d93857a0ada6c8c197045e072a32fc6370cbd) (ReplayFast.packedGroup 6 0x29865308a9101ea284a331c63708ae12f427e86628d6b1ad43ac4f378452391a79ac2fb05c13cce31f86609c63122428c84a9139d1d8e3de87af0ec51c9e75987270f7638c23cec79f0f393cc636d807c9e5f29cc7348a5a9e5b2964795ce6914e11f063af87710f813ca633a88b68eab1ebc3aa4f2783c62aea765cecb1cb93c963498a7c9e4719d472e81b71d6229b2790c2fb14e1247e16b8675059a247a713c2f51c4e1c9a78fce5d05a2092278ecae3083a2bb278cc6751e313c6e0ae82e89e3307840ef8013010a38e2788c38f00460102787c58d1b5939a60ad8e689d67096c16b82b89d5b03d40788a3b1cea2872721c013001a29460d9826c8a3b08f431486210a3a0744358858b14a1372653685a514ed2b6603f80ab1c8520d66e489fc8a3b399c75686210c5a08e4174883515b20a7c7348ef70d0208f4172831105d619dc33a884f1e1e17e40458571011a05d475987c50a5a14740838a7c9e1f104c21684270866147c72b80a115f62bc426c8a788a3f042428f8a7c95b308e475682e9106a399c33a82950b0e17e40e28413084e10cc0098e771d3a0b941758ab715b2084c0508e569d5b08e441a823d0cea021c0b081570bf2161c7564eff884e022a77bc213042a2a8a51fc4330a5920d611e8a3f1dee20d2776c41b1dd93bde11c8e631cf23bdc141858703913bde5298ef71505398e0b0828505d128e67318a39143a04845104a398256048c51c4e639476299c0948a22947f3c447878a97047239e411e86850c563c64006802d00623bfc73b8137090602747338e630f8a212c0678a3e9e331a043418045015e184a788cf111e3239b60b08e6c9e33399c54b82391cf23b847878e63140a3c5e5428f1581ea2952731c239042a19d40c48e63082617e42b88def1d5d3c46316862b1e220584789c15d01993c4654b82391de13c3e54b8239027a3bc2786ca8d02822972785c2fd015605da778cef105d13b7676e8a4d027e293a784c13d150a04fc0a08a6d1cd22952761cdf11d852a5e11e8eda8e0f1e9c3834a25952e28945144ef185460b92355c6770cea37c455f46a3843201f436b86ab0dfe1b4c35187151de13c1e118867503be078c0f281831cc53bc67788e5c9e0b1e5c37f4f0394aa28fc0788a049e03026404989f6952f07b40f48a969dff1a14006802d005e39dc7458a23026e2a0451d8a67025207b43e24efd8f2e1afa77dc6770cea37c4507483583a21ac477d8161050a3984174808904622a8c0728e6914d62a0c34286770cea00541ea8a3d026a2aac09085a5106a13642968aae9df71ac45298ef71506055c73c82fd1df302040bf4ef781de28f277ac3a300953bce05180449de309c41708eef85d60922776cdf115553a8603e8ea101b53bae050807c9dd31eec3934ee7816605fa772c08705d13b8e33b86751be13b8604e809913fd3b7e0ab82fd02fd3b760a0814714cd2a763848a9d04893b6e34186810c15271e24489c6944b079c5124ed98c5a18840ab8e79053e0ba276bc7a90d913b5672a82449da709c472e4db38c3e19fc6d987909da33b3434c4ecf8c6e38bc766c67f1b661ee2763ceab15f53af601980689d773af40b08eab158a052c75d807d1cae1b5c17586ab05c21bfc13881ba9d7b0234050809901262b045028ec714513aee0b08eab158a13640a58e6903ca1a9c03e808d014202640498ac1140a28a475e83a11d751a9e0f286d50dae1a9c35586eb0e821bfc0dd81b904e200140048e4b02160edc08f83d700a601bc5144ecb83aa1bf4764c7a90e113b1e0168ec58742011a38dc71b0dfd3aae2178eaa9d872aac5078eaf013237ba760c13f024601f402b8ebf8da61e9c3634ebd805a01a275dc0471d731a1475bc02d02710b8e21082e29d6b1b5c03e4eb382c239a417282e905d609c412487150d461b4c37d807d037604245354eb18306078a757c18903710b8e33b867505c53ab6340862d0c420a7c18882e09d5719dc2944ea98026078a753c23103c53a9673a8a869d4719dc33a841d1be22b3274dc1e901263a6a47fcdf114ed1ac60e886b111fe3a62743c05504861b2454ec7a90e2d2a66210808a91ff3a2c73382350d0a19dc33a82831cf20b8417481c305d6021c09e816502ba005c0c1818f026e0f5447f8a8714de28ac54c8ab515a22b3409184d903d61f9247fce87153a23fc0f381e914493a1e34281370cee28a454b8a6d150a2afc56281ed024613643f246b1846a1ac40c78e871d311b863cb86e09d431b8438dc7970dad1abe357871a9d3f370c3074e9d9d3a29f40a78a4c9d3b051c0a58a629d37086472b4e998c5a09aa71fca6d028e2952358c6b1046a18b471f81c29d2708d4743c283038539063c486ec91ff087c33b8675083a169447f81d50e121a9c36a807d013a299c26c8a928d63074431686b11c7f0a0c1344adf8d0201fc0528e4094a319d442b85e110a91ac60098e77002e003c341823515be08240da86770cea0b241708e4b05d20bac0348087027a05940b08157023e0f543588a5714aa293c5318a5104323a1a358c683041219d471f8a9d0b4a1ac44334a9d843e2b3454e8a8d15ea3a1e0f3809d083e395a358c6770cea169442b88b1057e096c325827b0e421ac439482b909b22a7c0f38ad09c7f2a1455a8a6d158a2afc04e8219017e107c7434adf8cea)) (q (ReplayFast.packedGroup 6 0x178c75e46ad810a19d40c1818903c6295213ac03d02c6059452d8a37149a294c0ac8a4f012e09d411086fb0f4e1c5435682491f211ab60b1803d146e29340b28a5b0e061dbc367827984f20acc52a4279946e058c5268159149e025c042867503be3e040f28fb9143d09d6110813d010e021433b86751d261c0c37d876f0f4e1b6c38a807d056629540f181df002e07941ea824314ba295c20e84151f2d00f6316862101a603d47e2827504f20b2413b82a10d5a00f4371827701a61c0405f82770442021c04286750566394c0dd81b70ae2060c2fc81e31f35394e09e86770e061dbc37280db0a362502380c2c9146e059c56e8ad106061c047e3403d81ea3f1413a827904ee1ab411080991d3600f43718e5316011b8e13b86e30d59394e1108e531e470acc5624e53827a021c04286770cea078c0ef801703ca0f5472b841d15e900f6110827701323a6c3568a37027a021401e86930cea394c7c381e503bd3a6e04380850cea17e42b88ad59bda06ea356c221146e02147e48f230e061bec3b787a70db61c543498a7f0d5a29bc04c82488d5b28dc09e860314f2026c20b807c84f328dc3568a7301ea2a2c7e280d30c5a1884150808504f23d4c13a8fcb15aa3a6c33b86751be22b8c7dec4d910e53af611180991f313a6e793813d00fe021433a817306063e4404c82151f4e2bb420f8e5703ca077c55d8e9b03ce28b475e8a9a9f4f085404380850cea17e42b881b91bdb37b412446ad810a034c07a82791ea609d47e28a371db2299c7d386ad042a086c5438a851f4b094473346ad827a021c042867515120bec54380990d5a2a542fc857104921c643cb86ff03723abc7d246ef83c62a12356ca87083e3c1c3518a8484eb03d40698a37010a0b3413c827514e63b64533427982b205945454275810a034c07a82cd1ea60bac7e280870d0a19dc31686210d0619d47d382a11f9609d410a821b04463e4455d8aed03c63e0400b8a2d0c060f54572840d15c60f7c26c888e84eb3c9c05f813d010e19dc33a827515ca026c20b807d0da61b5436b87a70f521e5c35d86a50dd61d0437f81b90ae237c457184d90216047c13c831300060bce1bd8383008109e603f800b076e006c00e83d700d628b213acfcb04f209d479380bf0d5a06e4381876f1dc62b8c20d84d905e51ab604380850cea15c42fc8aed0ae62baa179c9f3027a1b6c35686ef00fa042c04c811f058a3ef4179800b0e6a0c5c18c8fcd8f5e1e4c30f4fcb8cee19d46f88ae309b225027d3cfc501ea034c04286850cee1a0c76c82e104e23b8c54684d9007a085410d8223150e2a1454a8f811446180c547840d15030f7c447403d817e3b8c54684d90836034c09e808700763e9c381876f0db61ab437286ef00fa036c0858ee1013600f45308487023e2a3c540839f030a0de4189800a9ea72ba476c8a928e03088404286750566041c56281e303be3e040c181e5146606dc047801d00aa3d4c38146e384ee08840ac80bf027a19dc293848701b61b8c3c487011f4d3f2653e815914cd3f1607a80d3010a2a0c76c8aa9059a03d45418159155e3bb404280d31db22aa43168621054228dc535813d010e19dc33a8fc51546078c0ef801703ca0f5455584d91f8e09445528099042e395a7e3c67705ae245a7e2c0f5150602140698ed9155228dc1598a6a9f873b8c5664fc19dfa1c627dec07f003600740118a2d1f7a2b82793c0850cea060c0c48f269f7f04845224fbd880201aa7ddc31b06f13ee600e812300a928ee5648f57154128de51d8a369f6f08741098aca9d633ac47dacdf115e93ac604380850cea10747588b009ddb19dc33a8eec9f6708945644fb185de09227d7cdf115c53eb607a8a8c9f57021c0428fa98cea3ac62c385f89d27021433a8e5d036e3ac452a4a3b82a639a474980f514753e9e04286751cba06dc7d2ceb115093e8e07a8a929f433ac45624f9f883e393238dc71b03753e766f88a8c9f371a4c5644f9980fa1b4c3d38715049128de7348153146d3e5e52f860314c93e5633b8675083637c452e4f9388363b8c5714f91959609dc52b4f8f84563c6a7c6c76f0e1d3e2e1428f349f1308b42fc4f879f0629fa7abc1911ead3e160b1849901cd3e0e1598ac88e7f1e5c39f4f818cea07ec0ef4f7f9d7e01f27bec4171ef701f46e6c43f1b9a1b4a7bcc22d0c113dde55a8f7585662b2a7b9c0a704ad3d5e33a81f903c13a4e0788f569523063c7494a6195222982521c0f114852a0604b808f150e2a047a78a229ee33bf43654f6b81623daa7b7c15d1edb08ac1724f6b82a638e40098e690c5a188474182a10452022c7b381c49e6718dc7994f678be21a043418f669ed31a1433b822904ae01fc053813b02313d9e21186089ecb0af416682f49ec71a0c33a8f61841e08347afc22703c53d7633a8f449eb7053c0a68e2f05723d663de87298f5e1ca2386c7890e193ab633b81190d0a04ec0288e691d5a28de51b8f5781f6293a718c6210cea18ac71846d18ea61cc43684f5583aa01543878f538ede1b3a7a8c0a703fe095a7a7c0a703fe3af27a6ce8314dd3d2e3ce87369e9302c40bf4f47834209b27a2c197045e078a7a1c62d054609aa7a0c22903853cfe330867f0f361ebc3d64f3d805e09b279dc00d005a3ce609d811a95232a44527810113f52a4607c80f713fd) (ReplayFast.packedGroup 6 0x9d404c808f013600f45378a2114f20b8c3018fce807b1bbc0ab81591ce600f41598ae8807b39cc0428087007a3ea478a8ee30dde05640ab81550cee188433a862b0566296c5768ae30b4a261c25489c715cd261e3778157010a021c01e827501363ea473982b315da023c7718ae30b4a28b45728f1500fe19dc33a839f130e11442008ae1071e2baa739c085010e00f47d486ef02b2055c7ae8fe495073f8457c4a5995d22b9451684d915051bbe13a8099012e00f454386ef1ce62a22377c275012e00f47ae8f53150909d601e8087010a19dc33a82751be23ea47e74275807a3d7409e8087010a3c5413a815502ae05647d18eb100fa1b543d486eb0e121d047d48a5902161bbc7eb4a598cea19dc6f88fe514b20b0415982b513e62ba457185a51f8a0eec00483170632141c3478fd103a929661598aec8ddf042c05f8a5884eb09d479386ee94b30acc52d427584ea1bbc0b28fb48ddf00f47ae8a5904ea02140438fa303a2087c3778e73156d296613a803d0dde3ac478a8f5d027a01f47df8e7302c22a2407a8a589f7f1b543d487410dd604f433b86751f7e042c0038fe505662bb46f88fc515c53efe7f282b31f7e2a2a7f2cfd315751b7636e807c9e2b00f47ae8f1502ae05647ed8fe385663f627f0c69315e93f7e53184d914b93e8e7d1821d043e3ea45764fa39eba2aec7d48fb29e2b3e8c78a8f2782ca14641598f2715153c5601e8f5d1e2a2a127eec6ab083a2b227dac03d1eba2aec7da8ac89f473f747ef8fa314c53f7e7ee86770cea13646f88a8d01ea29727eec03d1eba3f640b082b31fb53ac604380850cee19d47d48f9f1d613f6e33b867515d237c426c8ae29fb31aac26c8ac49faf02fc52a4f2781ea3c9a7eac08700fe1a1433b86830cea01a40378011006a0f542034fd39f2e2b227e8c5c91b653f3e01e8f5d146e3f2e7948dc914fd3f162d283bc9f730ac41568db29e2b00f47ae8f149f6b00f47ae8a850d262b1478ac1631e293ece10e8fb29f5708747bd4fa19ce62b727cec69315a13e6e33b86751f693e5e3498ac49e4f2ba40b18a5a9d271b4c03e4a8385c62b8a377c6810d0609d430545e39f6e085c55d427980fa3b5436987a70e2a3ec455d81e7153509d67d5803d827a09d42f1816102aa00f43778a8315522abc776809700fa1b4c3d3871504f23ec455242798bc605543778a83012e00f409e8275155e3bb403e86d30f4e1d2c13c860315622ab437ac395087d1bbe01e8087010a19d413c85f90ae2178c0aa82750dea1bbc54980971e4e3e5456882ef1f4e060c0c48e929f2b19d433b860315f63e466f8841515e93c9e09e807d0dae1e5c37f80850cea1b8c7578fa09d27078c5624e4d94da289e0c486e291ff19dc33a841b11fd1bbe01e8087010a19d413c85f90ae2178c0aa813d0cee289c3778e4d0dc6106c7ce4e4d8132026c5438603151d1bbe0428675030606243774a278dea00f404380850cea09e42fc8571027a19dc04b8df1144e060c0c481e30d56106c03e86d70f2e1bfc16b81ba944f1b8c0dc841708361bec57887a70c061c547d88acc8deb00f404380850cea09e42fc85710bc605540b08275027a2a2c7938ae9012e3e4c371403d810a178c0aa8161007a28dc3428a270442085410d8f2f15162aec5658f81026e1bd45164a27810a178c0aa8161146e1a145358a831552087410b8aa3154a3e0409b8a270deb048c3e942798bc6058413c82f385e6088c1128aa885e72acc1108aec84f33a4c2f1816104ea04f4042867504f22bb45808e4d00fa1b4c3d386f505e62b240f181df030606440f28aa10042068a179ca37056629fa13cce930bc6058413a8a3704f22abc5748a7d05e63c8a75ec41d1f690bce09e8087010a19dc33a81e3002e060c0c883d5153e2bd4010841d05e509e674985e31f2209e420f813d00fa1b4c3d3871502c21a4c042867515762b2c0ef81e5048909e62f1816102aa3e4420f8a37027a09e45358a7314ce29bc1778ebc9f23107c7498a370cee19d47c88f2914d63e546f88dc89f2b28dc09e8087010a19d40f18f81002e060c510801d05e701f437186d30ae21e9c35d82f29f23178c0aa81611f221a4c5454f91883e3a4c09e807d04f21b4c3d386c70bc6058434980850cea2aec0ef8f8103ca3ee45164f878d262aea13cc41f1d2604f403e86d50f521d0438486eb0bc605540b086770cea37c420f813d1ea61a4c5548f2713e62b8c26c85a503aa0eec1de82af056a1a3c13c4f5385662a2a749c5e302aa058451b8085012e02640478a6715162a1c5118f810e030acc54245e3807a28dc526827514c6021c33b8675010a178c52a81e3002e0f5452e84d911551b8e73581b88bc700f413a8a631f2a294c356813d010e021433a821b0bc629942fc857103721c0c3b786db00fa026404d8a570c06297a2f1c03d14a6086c13a8a631f2a1ab451b8a4d13da04f40428ee314ba13642d2868f0d260abc15a8a5b1db2293c04b807d0daa1ea437587090e8207541dd83bd04f317240038317063236cc093810a84eb00f40b1816514b60b3401e816314a61ab451b8a4d02ca296c1108159149e025c3168621054204f404380850cee19d413a81b90ae2178c2fc8a5714ca37c452e841d00fa1b4c3d386c704f1178e3568a4f012e296c09e8681047a0c3c48f8fa714ca))) (q (q (ReplayFast.packedGroup 6 0x42c2838db29fc31b6c4e38ebd88462b924e3c6db007a19dc4e384130a5a19dc33a8f911f3e3af45804f918cee19d46f8860315f6106c57849c79f22052436d8fe1138e0bcc7f782b3007a3ffe3498afb158a02d46e64fef82923ff403e49c7807a08b43019007155a2b041108189138d3f8636d843108462bec3498afc9f2300f454f4ab38f521d0236dc6db007a19dc559852c9b9b089c0454ab3885e1b6e08286770cea3f8455886db15d22aa40a58df115c62acc1798aed00fa1b4c36a87a70f521aec3a09003062600247f78383130e0dea559c03d045a401c5758abb072a086c7bd4ab18cee19d420b8f908db73f8455882f3156619d433b8df1029201f46e68fff05661b6a800c49d01cd3ffe1c1814900fa1b5c3cb86ff06260024800837a8db71b543d48741020a3ffc36d4ab1829200f41169007156205241108f7b072a0acc5634fab80fa1b4c3d386bb008200043714ab195620e547d58aa2a00f19d40ef900584a6022a7f0c1050cee19d404484131fc22ba44f9814b1be210c457182f315da01f436986d50f4e1ea436386eb0e121d048018003000e002418b831902160b048028abb056a16940ea83bb0d1e17241ed8db2a00b19d408481df145a07941ef8058a0073f141db8abb07be04245164fef800601027f0c413020a19dc33a814908620bcc03e86d50f521d046f88ffd1fde3ffc7e28fe09fff1a4c57a8ac5076e04241ef8a329fdf10c4209814905e601f47fe803d15663ffc1c983830dae1e5c37f831300120acc7f7848706fa40062b882d703793fbe20980890cea09cc3498a63158a2bfc0f1849d1fdd2ace557869315653ffe36987a70e96104c21f4ffd85661b6a7fdca2d02122aea7f7c01301cd04160828677007a3fbc2964ff98cee2b946e18a8a9fef040c09f8edd15163fd614a82e89fe7029c7f44ff18cee19d41ea4fef820a10cc2128fed8d021a0c3044feb8432088c5524fe98452022a7f3c677150e370c5674a238cee3f5c6e18a850212288a7ebca3102122b027e8cac9021228d27d6c2371f513e8633b803d082614b27c0c2291f5109ce0a48272938f19d44e34f15807a39ce33b852c953f19dc51dc42f0a591c0e2438ea08db71b5c3cb86ff15923d7455982c905e600f433a8a3b044e06140f181b7002609c413b80e514c915e601e83b08aef085c1108aa48a3f1a043418233146e184a1d8c677147d09ce05f82771d41041633b86751be23c5408280970132023c5498ad114663a0c57481091e4507be211808a8213089c7c0410582123c545808af5083a041457481ef155e3e8435841ef82123c5458081ef158a040c1398ad10a3e1a8a139c03d045639cc17241ef807a19d47ae82311cce2abc0f182e905ca0794111818304e20bac0db87030df61dbc3d386db0e2a01f4121813f15a23a0c54941059e2a04147ae8f22820b3c547918f15155e0424580841d0292089403e84d709b60414568822500fa1b5c3cb86ff0da61e9c38a89f50cea092476a82ed03ca07840c181910dc606dc54f85790aee09cc0f78db2820b1b543d486a50da61e9c3638f150cea089c7c081df03c628cc0f28183003a3eb402a83b1020a002a52cc42114b13f3e2108fbf816a022a78ac6750cee37c478a4aed83a22bb27dac54d03653eb600e80589e2b13640848f9f02962be478a8fad157e3ed4571823504562b547e74fb589b204247934fad9e2a042426c8fbe95ab025c04c8ad515193c5608484d915f23c5455f821f1f3e052c7d6807d012e02645468acd1d063ed27d6c10909b22be478a8abf043e00f436b87970dfe3c9c57182e904e239745558fad0d613c5626c8f150132023c5668f81145d3f3e55586a315993efe57c82311f6b1a4c5714fad852a3a0c7d68fde9e4f1a4c57c4f158212136457c8f9f029600f433a8f5d03c62aac0098183044601f436b87970dfe06dc13880e505d23f7c13b8ae29d6310b452c4ded9bda3972739c2fb15b92b9e04c808f14551bbe377807c95af1a04341861295ab3a0c5664a598cee19d478a4a378d0619d40ef81e301160644739410982122b5451b8a5904722b9c5744a5994c62b9c57480f5152639e456e4a37820e042451b8ad7086a3ac4108822d047208cc52c8abb1f262b2c047801d03d23dfc02a4eb195ae109c01e86770cea3ac478acf2707a13ac656b8427146e136456a8fdf15c603d45468fa91db12b5e51b8ad704723f6a56bc6830cea2b5c33b842d07a21a141ea831d1f6a1042731c1e70a392b5e51b84d915aa3f7c571823901ea2a3473c8ad695ab042456a8ae715d208e47318adc95cf00f4341867505662b147ae823303be2b9c0f18aaf15ea060c0c882211e2a3ac457d4f158cea026c20a86e315bf15c421885f895ab00f433b867509b228dc7ed823905d20b94138829505d62b7c21385f91be2180c2b88aab159a026410a8ad495bf28dc7ed8239007a0b9473184d90d0a19dc34186751e2a10b41e883d501160c7412a8adf08213ed601e868101163d4e05386129e2b2b8c11c8f149e4f11340454f159cc62b5a51bc4d9021200f4341867505663f647ae823303be078c0c1819115ce28dc758c4230116180c739c0a9041d2b9e33a823303c6005c33b842d07a928de33a8af1155610c404d84170442271e2fc89878ae21b8a377c6d704eb3bf4020403d946e) (ReplayFast.packedGroup 6 0x19dc33a8a73049e2aea157c2af045a001c01e8431200e1aac5608aa3158e10541108395153e04147bd42af811e026c7eb424f9d520472082c14d02a2298c7348a7c800f00f433b8675020a001c04680990136093c1578ae7159e0b8c56a83dd1ffa07421eec2391dfd0abe1278007012e2a22127c3dd020a001c04c808f0136093c15786770cea1a9c5168aed05c63fdc57146a785660f7600380990136093c04b83dd1fce3e021eec007011e3fec003808f012e026c511824f1fa200f47ff80070132023c04d8423055d093e1ee84270c06001c04c803d01363dd412743dd800e026c0478099055f2b3c57282b31fad001e082803d055e001c209807b0d4e0f740e886b1146e2a9c7f58a5b1fb90f76353800708262b0c157803d0d0208e417282e905d609c41ee86db1d621bac03d84131e2a29846f68eed155d2986566841b15a10f7611c8413007a093c29483dd1d622afc20d8f1515891a9e36d8007082600f401d86770d4e3e4c57485311b86129424a8a609c7f047c0bb46a785661a9a575c2cd1f8d1a9e00382af020a1a9c7cf8a37154e2ab420e8fa11f352b861778fc6955b19dc3408aed1602370c1878a9505de21ca553c0071f3e2b0c7d08afa946f3a8c56946a7800e0abc01e85290d56106c2bc8ac48a53104c28f424f959e2ad41198a36800f0abc0828fa3000e14a40e886b1049e1a9c52dc03b0cee19d445885e1039e169476146a7855e001c29486b1049e07447d18ac3020a040c01e86770cea0f7452d8feb154622c42f086ab1d7638fc03e86a71da9296e0038ac31f46108c1eecac104620f72294c007055e00f4340823905ca0ba456b84270a521bae14183110166022a294c00704720abc01e8fa30a52084c3758ad7084e0b941758f15155e052c7cc46eb9f4614a4109803d000e178e11c82e904e20b941758dec8a53001c11c8fa315860f742138fa91f4600f41578ac3000e08e41ee84271fd619d42fc85711d622afc174827102062a8c78a8ef70e363aec74e43dd807a0ba413882e505d619d45608f5d1cce078c55681e50306085474b40079f462b0c15781050cee19d45538ae11eba178c03e86d50f521bac384874115d60f741598ae515da37c457185a51f8a0eec003800907ae042c0ea811f03ca07a451680a900dd0f765758ac315c23d7401e867715922aec29483dd0a62296a1eecac907ba296a575cae1055e2b5c2138fac95c32b0c55381050cee19d457582f300fa1b5436b87a90f2e1d0437f8ebd05662b945548aed1be22b8c7578fc50ae20c546e28ae09d7b2b0c5538aeb05e601f436a87a90e821b4c3d386bb1f460abc082803d0cee19d47c88ae51d7a2aa455d8df1146e2b8c0408fb71b8a2b84011831500820edc1c183d708a13ede33a85711f6d3e465618aa715d60bcc03e86d30f4e1c547c88fa29f6f1b8c7c3c18303c23c460f28ed495d72b0c55382af1f0e3edc03e86d30f4e1aec7df82b3155206244c38dc515c23c445754f1f80fa1b5c3cb86ff0da61e9c38a8f1e9f7f2b0c55382af1f0e3edc03e86d30f4e1c547d18ae51f230b341244f8788620abc01e8f870a3e2aea7c3cf9115862a9c2188fa3055e00f410b807d0da61e9c38a8f8704923ec41758ee715092a9e0a4813f1ff22a9a7c8cfa3158619d45568ac115ca088411981df029207947c84fa395860abc082803d0cee19d45678fa31f7e2b4c7e18ffd88463fac55a8ff78b4a22c27f5c231146d3efe7d18ac3055e2b3c01e8675084e08e451b82e90bf22ad413885711f522a9478a821b15a2052c38d4fa3855e3e8c5618acf1f02109478a4fa395860abc5678427007a147c7bb4f9d83be2aea7c8c2cd1cad3e1e01e851e9f032b2c763cf9d15a52b0e21a86db855e2b5a127c2f31fd6093a347cef704362a92157c03d0db608a415784131fde3ea47cf8fbf0cee14b457d42af855e1b6c114803d0d1e3a0c17482951d8e3efc5614ec788462b0e54780f514bd1a3e15786db04523d7401e85291f523b1c34782b315853b1e7df8ae495873e1c5644529885e14a475e8a5b8d263c8a294c43108462bf2157c6db045200f433b8ec7055e05240a38ff71d062a9c2948a5a855f0abc36d803d04520b947638e06855f3b1c36d803d055e1a3c54f8ae88d1f3d7401e86770a5a3c8a1eec4a5092a295407c8ac2855f3b1c36d82291f4601f436a87a90e823d7408286770cea1a3c1ee89f315762bb46f882af15c51a3e7638f810db50f763498ffc855f169480183bb062e0c6415a82af0d1e0f6c1ee8db29d8f10c421a8fec954f05240a58ae88db700f431686210db608ac17282e905f60a7c5538fef1d8e3aac7c84ec7845607447cf841d1d8e3f3c7558af49fdf104c7398ab09fc3169455b4aa7954e1b6c115803d1c0e0b9278ec6371b412a9e36d803d1d062a9c54f8f1c954f1b6c21881d1045600f417282fb154e00f411582e904e23f82544c03d04560b9417d8e8315113f8611181050cee19d44ee85e10e371c6c03e4f1d829604fc54949c78436397236dc6770cea1b6c4e38ae51fc2180c6f88f1c9fc31b6c4e3803d1fc22ba47fc8eab01ea296a7f0c6db138e2b9405a89f31552041401e86770cea052c7f0860305e62bb403e86d50f521bac38487411be22b8c0458227157606242d28fc503aa0eec003831706320ad4157868f0b92)) (q (ReplayFast.packedGroup 6 0x1a0c206813705662b045428aa3145229541ef812304ee1fd2496c62d0c4210f415086030562059c4968a431fc62baa521c60302e609447ea492d8d0a1a0c521840d056619dc5608aa314523f641ef8277125910f61588675010a180c03f815502c629147ab810903c6003c0228007140627dc50a8a1113fe147c500822108360f7c21e4a7b856619dc7ec82d71281291615881630c061a1403f8683146239c420682b30cee2b045148fd9150128c600382b3140910f60138ec085630ac40038a3113f90ac615880071462282a158ca45087a19d411381df03ca04247ab8149149628c400382b1141d292e05a81ee946310f433a82270d23292c0f142b1800e286420e8a30855b0ac415686911b65299616687f094c302d452dc4250115292e0568a409493001c50c8a478d262852522c43d0862089c8034a438d061a1420686771fbe297c50f83df05ae24b2520c00f008928c60038a03142228044fb8221004e0f7c04a8a239efe016221ec677087a3f2c51882b315c62bb42d28a230a5a3f6c5164a23885e288a51ec4d91fbe09dc5574a31887a2aec5648a9f1f2d1a8e01680488d1f0ac415684db09ae1a442d1859d1b6510f6003822d0d461a3c21e4a2f9fb62bb42d28a2d8cee19d44ee4a23944628b47918ae8945b19dc33a84d905663fdc5764a2395062b8a4c3c0070566282a353c6a701c91bae75c81808d4f00340c046a393fa02b4127468f886208b400382b31416178e056808a8af32bc404f8a8c8a3f001c4ff809f1421013e018804e887b001c50280ad07eb08b4127c431011501de0168ef2807b136456e4007849e1a8c33a86771be2093c01e86770cea001c08e80131d4e001c01e8e690a3e093c794807703a2261c1fa8e751d16147421e85a503d228ba1fac68f1e523c242d28f0c80ef093c73482391db215e4734868f00ee03d40a78a9280ef293c0a28a62800f147c347807300ee093c003803d0cea29ac53785e31cce08c40f181e505ca0ba40c183f48bc7001c347807300ee093c01e8a310bc629b2347cee30d1e093c351c03d046a0ba41418a43049e00f411a82e90506001c796468f849e18b4310868f0d4639a435386db9ede3e3c17d829e8d47026404b824f000e3d34533468f849e00f433b862d0c4219d4351821105ca0ba436d8e69023a3b6414f801305f6078c3478f168db7093c01e821105ca001c53582151e4229ba351c6a3049e3ca436d85e503a11b6e35184130db600f473e824f0a3e08e452346a39e52147c12786db0dd608c411c898703a210f42d286a315551bae01e8e69049e3b6475646db8a3e001c5378a7714d61b6c209841b1e2a29f236dc007049e00f403e8f070dae28c4536879704721bfc76982e88a3f093c003803d0c5a188411582e505d20bec795829e849f001c1278f2f01e22912127c6750cee37c428f824f1eba28c47348a230a3e093c7ae8a311cd23ca47ae82e300761b6c2d28f02849f147c12780070cee1a0434182f3145a39a4375814d0286041474f8a4e8dd7093c28f82f3145a39a4511851f05e6093c5168f290dd628f451b841b083a0ed420a8aad15f928f678c86a71cd23c4452b80f114811bae7348a4b0dd528b6003803d14fe28c45378a7714d61074516814d020a3aac5264a2d8132001c33a807d0dae1e5c37f8a2d149a09dc7c381b6945b001c01e8eab1e490b8e1718a64930f2b3455a85a515a5147e2188fad086228b42188677007a14b428f46ab859a211a28fc24f0862147c73486ab14a603c451e46ab849e10c428f8e69007a39f43538677023a296c11980150aee1aac52489871445292631086810d0618ac1bd838109520e7c30949878312261c20d8a6301e2292252dc03d148f1a04341808b0c261a14523451f8aee001c01e867714d6147c29884a5092a293407c8a7a8a3f001c01e851f14da29bc04c810514fa23fc78f4a47816602a409d4a2d800e00f433b852d02091a9e01e809701323a94573443d9cd21aaa157c2eb02fd093e79486770cea0abc21e8aed049e16947d7424f887a093c1138aba887b19dc33a8df1055e1a9c794803d148e39a421e82270dd628b455f8a4b9cd23ca42d286aa948f001c01e8a7f153e3c9221ec685087928c60038fca8d4f001c3538089055e00f433b86751462108c53c46a7855e001c2178105148e3d747d986a71cd23d747948fd30dd616943498f9a948f001c2178105055e0bcc044803d0cee19d43538a319cd2047400981e31be23ca435586eb145b1694511ca5d01e2291a375ca650db703c452546ab80763c0a353c09b082602240038f290cee19d453f8df11b9229dc7ab810903be29a451081e500fa00841ef8ebf00b10b8e2d28a54855f001c01e8685045a0b8c301822d000e00f434284310d5610c401e8fad1fde19d411684310bf215c415786030d4e001c01e862d0c422a7c8038e07020a2bac1508e6914d61ac61108e4c855f08b4003803d0d0a0abc171ca731cfa10c417142af8c0608b4003803d0d0a10c415786ab94f210f673e82e385c6022a157c6750cee180c3538df1055e0874003803d153e0414558807d0da61e9c3a5843d15ee0e547bd443d8c061a9c79483b308791a9e003803d012e023c04d8a8f146239d453c42af8c06001c01e8685055e3d745368e7d08623fa4171c0a7016204ea127c007007a) (q (ReplayFast.packedGroup 6 0x1e9c38a824503ca079c7ce43db846617e213cc02f0091049e545813f000e282c33a8ae90836049c05782790466078c1d08047801e011a13cc007141602bc565809d042a09e4178c02f1d89049e545813f1596027410a8ae9083601f436c87890eda1b4c3d3876709b2177c340830f000e282c4f986770cea2b9451689690a420bc432486970f721ef43dd87af0f561e4c0938abb0466078c3fe83b1801e3bca093c5a10b4e0ad433f861f024e0f6c22a850885e702ac0bf42ad85620bcc15683b10d021a0c33b8e9e87630bcc54184d7055a0bcc003859d07621a4c50a84db815619d435884db00891676003862d0c42286458080ab09b22bac150852982aa05fa26bc2b1055a0bcc1d8852909ae1a0c33a87fd01021674358820f148207822cec007148d14a629482eb0aee05240038a1916021ac47cf859d00ee28d22cecaa10a63024c0f68e568a53001c33a8a0701561ac43fc84db801e00b47b181e089af239452443b185e60acc7f242ad85e60ac42bb81490c5a18843408675061e0ec404282ad159a2be454682ef013a3c9c57a81630542247c15985e5130e2afa156c3b100fe021434082b1061e0bcc31686210cea14a40b182a10a62077c0f184d713de0ab454a44d783ca18b431082a115d615dc0a488c905de027448f83b51cad0ab657584d709b60ab448f45318c5a18841508681061e15dc7bb870115d6135c26d809d123e0ed41718f830b4a168c2ce89f1154609cc3248fb88a530ac4179868f1d8d0ec615882f30aee052433b8529159a2a34177809d07623c9c57a852d082627d2294c2b105e614a429886eb0d1d0ab62d1859d05591bae33b852d0d021a0c37549f58cea02244c3c1df03ca395a347c2b105e61a3c03b8a488d1f1a041878685026e1a3c54a869315251a3e33b867505de261c34989f51466048c401868f1011261e33b8b01146a136409188028a6315dc5528a87146e2b4c3498ad1145219dc51580910ffa0224298848704e63aac52b47fd8d0619d474781de8dd710943074529953e1ff2179c6eb0d060ac433a82f30466078c2948183002e003c2bb862d0c421a04315808702aa05642fc82a10ae2261c3098dd9095236f24c3c15902aa001c5018a1513f606e405f82771ca51bae34182b10cea0bcc11981df03c606441078529014a093a294c2f3046619d40f1818303be0794158857702921bac5558acd151a0bbc04e8e571f4e14a2375c68105621a0c33a82f30466078c0c1800f0dd601fc4648a3d000e280c4ff8ee105de3e9a464c00f0ff3001c3408683147a281a375c6830cea08cc0ef81e30322083c00781e50aee052400385290dd610cc04580a30ff2281a375c681061e15dc0a486eb1de61fe600389ff1dc20bbc72b46eb8cee2b4426c82cd12d10bce1d8867505e6021c04285f900fe0ac431686210d021a0c375815502b20a843fc88c91486261a464c15902aa15c42bb8aa3158a295405f82771ca606ea3fcc2b105661a0c105862d0c420a840038677140a2ad45518ac514aa136413b87f91191290e0168a3d9d8a184a375c2b105e61ff40b182b30aee2ad45518a8514aa0bbc04e82771d350bce17983b185662afa179c3b105e60acc0038a0501661bac0bc4a29800e01dc50343a7874e103a512c6d900f91ff634082b1061e28c403b8685026e0acc33b8ab514522a14562812305de136440143b1856228c417983b10ff924b620a8eea8ffb1ff4472c02d03011ff63428683081a0acc341820b0cee2ad45148ac5158213641ef88e50ff32894358c02f03010bce15886770d020c3c51f82b30cee2ad45428ac505de3ef2158c6750562021409e82f314e629dc53582210d623f2c53f8f570212077c0f1841d14d228840f2800f004e1fe451180910d263f223fcc00713fa0f8c1ef8a75074e29e2358ca6b044229dc09e8087010a19d430185f914f215c420a86b10212078c51081830ff11ac653b860314f2105404280870cea17e42b88a6b000e27f409e86b1012a10f451047f9812a1b8a179c2b105e6001c505807f0d4718b479e80448af300bc6f9443d805a37ca179c2b1010a18b431082f3155615e449642f3887a0bcc15880850d0a18b431486210cea15e41508a4302b21a8c7ab810903c604dc00b8a45147a001c33b8675140627ec50c89ff140227dc13b841d004e048c04887fd1d820ecc3fc4a45887a3fb2351c2b1148605642bc843d00fe28c47f683a10d4618b431082a10d0a04dc15986770cea2b244f88aa314522954542827702461fe434787fc9487188421e82b1010a18a433a869103c6005c7f68a49147b162c6e0469185663f4a2bcc2b102c610f40428675149215e43488a7a8af3021c03f80e30c52188402280110b160e0221ec2b1010a18b43108603087a2aac57b82210af224b61508a5d04ee0acc33a8abf03be094442cc2cd10b115e6578813d010e05540b18579156201f436987a70e9610fc1c1838707222bbc579831b0feb12741bc443d856219d4042807f000e1a143168621087a0a843fa810903be078c128800f15d624b40ac8137147a290c0228a02948709dc5278a1f02460b2c3e44a3d95d6041c532492d89b2021404386750bf215c4301813d146628f47ca8aaf15f6088404a871a8feb18b4310843d05420ac4301892d02b21fd4159807f000e39c450247f58d0a) (ReplayFast.packedGroup 6 0x168c65046eb82a2129465545a382aa168c0988b39003e02640c480a5042e01f40ea81e503ce01b464c86d582fe1afe183868d0bb206ca03ec70b0e121e5c3d486bf0dfe1b540208eaf00fa0e0c2b8841306f5168e0528178848f091c1d8450982aa0392123c2e3042e14241238c9d0b4632cc04e82ef00ee2f8c09186e98dd2006c0178cdf03da3a1a374cc3119661b6e77a80fd1a411b6620b83a11a3d1b5e26286510cd9091e10b81890b4601dc12346d383aa1c243d487170da517962f2812302422eba369c217013a0bbc12146ab83aa1c2438787a90ede1c5c367824300aa0bac71f46a783d2079c5eb45a382aa1a9a171c2e30b4634046978ca31a3608540c486ab198e027403b8bf303d2048c0ea870f0ede1b3c02a801b00521b266a886ad873a012a355c8e517e61a4610a818903d2075438487a90e2e024c12245a38b460ec61d88c9e8b47085c03b85090b4631b45f182770d1e337c01786b1196603dc77a8d208d1f024c0c281ed1bde06da2d1c5a305663162123c2b3178e325404981e905de075438487a90e2e091a2f2cbd10252307a2d1c2770312085c159859d978e07a476545778bba101a171c2e316de31ec0788c4285c70b8c28fcb3918b203c4609450999f6136e1598c9a89af0f945ab43e7953a07521d8c2b31a210b8e1d882b305c60f960788c3087630acc5ab43a78ba2082a18cc2b319f50c5e38686ec85c70acc63641058d120c2a01ec0090c5a188401e8e690db500f6004810505c23e947948009020a3cd42d3803d005a392c02482e3005a00241708e4b0d0a1a0c301839d04a21672171cfe103a100f600481051e6a29c4082868500123a0c09b803d1e6a0b8433b8ab704a228e40e787e4807b002411582e902ca3cd401e4105820a3a62156c7310e8904262248406820b09c47948105001208ac17d82e502ca01fc7418f8b1dba0ab47ab81091cce17940f2800f008a001c4fe89ff106a28044fb80bf004e048c048805502161b1c15ac7a70dd10ab6004822b05f60b9403f8e831f163b7415682571ce21a0c2bc820c855b001c5018a05043616941568a18820b002411582fb05ca0594043807f1d063e2c76e823d059219dc33a8a53149a293c4f686ad14c63f7c20d825703ca041452a82e3043625ac0ea82bd0e161c3c15a82f50f2e1dbc39a86ff0e861ebc0de83bd0f26191c18b83190c3d041600380091f1627ec11582fb05ca05945268fdf13da3a0c527823d05921a1433b81090bca04dc50f800f024604144018819057a0f9c1f28dba85c719d452a82e30436180c2fc8a5f0ae2027c73581bc820b1a1434183a7081900260048105000e19dc1d88153023a00340c08a0f1416054c73e811f1cea39a40038677140e27ec78089f713f2085c0a6802509ae015436487a90daa24b403e8a110836370c50a44d7800e07940f48f1914090ec608283b10b421a140228ef300fe15da1d8ce69000e27ec4ff80ef13f1002626b81050cee00240a9811d00263dac7a04009820a142426b8f5d020a39a431686210d021a0c004830d053a3da47948f371e8208341d884da8013135c08280091e523d0400780131c7201fc02284db89ae3d740038a0f140a049c2d28a188013002405684db0209087600a83628013135c1148105000e283c0938a190012291c0af8a608013001c7ae8a050b4a107410e89ff028608a4508851f00fa1b543d487090e820a8c7b481e503aa00240c383b914020f7c7a889f689af041433b84d702a6047400985a30bcb19d47af45a38cee041426b8153023a00340588e690c5a188415080070b46011450545a38cee054c08e800d1cea3ca4734862d0b4609aa2d3c0071411168e0588303008a2bac00386850d06280c50789fb140a09dc1d985a50a622864301840c89af041426b8509800e142450545a18d0a19dc79d459d880e01b22bbc13b1cf9135e26b81048a630b3448844d789ae142605684db8d0a19dc0228e71001a3ce226bcf291cd2001c33a8a03141e27fc4fd8221028609dc1568a190b4a281411381e3002638e40af8a46855b001c33a822d0c06284428f841500fa1b5c3cb86ff055a06f40c1818903c62812156c22d0cea2b7a082c1051eba0ab40938fca876b055404542ad820a0ab40938eda8563063c0d942ad800e0ac41da82ad14150ed608282b1076a0ab61568425015a1a1434183a1009200b4018840f08a10ab61568fec876b3d7451842b1820a3d741588ae31576049c51742b1820a0ab47ae8690855b0414093c4311f59041609382ad020a0ac47e5800709b627f2158c6770a1104161568127056229cc2bb810514de001c4fe86830d62136c5348a6d0412079c355410594e604145378a7d11fe001c4fe82eb0d6229a4298807714410ab60938a77056229cc2bb8a6f0d020c3c5338143013a135c1da8a7f083a0ab21dac09d14e60bbc5358f290c5a18842ce83b515c209c41508e9b1d55167604e81430559135e158812714e615dc5378a67013a050c53e88ff055b01f436987a70e2a3ec2093c2b10cee1a0434182ad15c6049c2ce8e9f09ad167633b84d70a13056451f44d795d213640038a0b0d62136c5658a9b0cee1a0c55d820903ce213a093c2ad05622b8c76d8acb151602745548215000e282c33a812708662b5c05783a104f22a6c0c28e73010a17e42b881b90df6))))) (q (q (q (ReplayFast.packedGroup 6 0x27409f818904261c2c7648f8d1e0a3a140db827100ee2c7c07780fd165a2e140b080eb09321ebc5c3841f17151c1e03b8b4d00660c86374806885230c6c1c041f1848606240f8809905221e7c14881f1048601f419080810132062473c870717e11b7e0ab82e48d7b06dc13882de8d57026430f4321848606240f8807d02ae0c841488edf17e10c8604c821303d200743554291852201f40f88c1f01e203fc6308cbb19a60a140b083208b3b121c2b88380852307c403e86bd187a03c463b81570b3a0a44135452b886214aa2cec59d01c91a9e052817e83e3090c0c486df03e22f440f4809307cd07c63d980a101262c2c5fc8e3b17ee062410986b10d4e2f5c0ea802b03e11ece0c487b30e0e2c2a3d9c0ab1c9e062435383e68f5f08e4045841308663cc40a58b868f5b0a1417047a988460e023d3c5d104111e7e5e8870783d20f9a37ccbd10bca1be460f424f8472093a380c15702ed1be601280548dbf1b7c03b8b468ddb112430946e980da145409a46df80fa01dc35e8b648dab08e417246bd85fa0294352c15702fd187e0c483e784260f9a2cec0c504d515d61a485d91c06159a1d3c2390115090e1218cb1074e2d4428fc0fb1855135e054840100d90e9e1218cb100ee2f7409183a6886f009c0c38f54874f2f740f481330fb20e9c3e24243842601f41218bdd03d2024c21b8b5119fe0bf40ab8c2b09ae3be416f44d7850a03c46344437985604a401280550d8e1c1c0ea81870d62336a1d8c285064312740754319816605e2177c67f0e720bda121c07d048630ac67f828511ca31a40788b5085db0c8418f86348487090c67f42b584720b9a121ce5f00f907c6385818d8df2068a068c69d0ce501f61d8851f063201f42ce8d1b196603443a18b5681a32f8c65982ef193a048c04982150dd101f6004807d0632167464e851f17c6135c68d827104862d5c00e80930292085406886fd03a63b5c3618f310082104c1c1868f00ae0f5c21b8d1f031702cc22840d18292085413881b7037600140c6818b0d1e1b541768c31003a024c55e8215056a3a1475a8ed70dbe3a4477e805500ae042c02081f109fe03fc354875701a2115c1988470856b00740498abd0d4a1aec35e82b51dae1b7c085805500ae07c427f87ab01a2115c30f85751a491b566188093029208547cc801d0126085435286c30d5e0922352c0410daa1c02347c1291861090e12186b119bd090e0498215004e06140f681b70dfa3a5476b871500aa090c08f82eb1bad135e636827109ae0854358868f19bd167618c8189042a147c004807d04e216740c482150d4a1c2c78281b68d4b075415981e917e5147e28f83b1876234ba28fc077001201f428f8b570e8a1a9468b80a502aa0a8c0bf46d5882615c41c1849d06fd1a961f28c6c8a3f0c6403b800900fa147c3768b6f09b7136c663451f831208541388009014a147c5b78ca30132271c37e81d31e0a3b2436181d503ca079c6778c43006602f400f806d00d21a9402080f101fe145463d8d3b1aba05543cf8eb50296357c36a8f848f3f0e0c18984130fe9147e138851f02aa08544e38e950e2a0acc59c80990f3d1b5600986d48f3f029415782488a3f0acc28f431999360c646804797842a37b23c7c1471eb51e362558e308f17105c21f4789842e3ec2139c22104e5156e31c855a8abb18e42ae44738c7611ca330c6370cc1199631b866488e318ec238455f8c72157a2abc6390aad156631c85588ecb1e7c3b2475d8f3e1d723bbc79f0eed1dfe3d787ac8e8f1ebc3a346f38f5e1bca005c79700151dc63cb877e8df31e5c37c473b8f4e3a4a39cc73b0e711cbe39d872e8ebf1dc43af47598ee21d623bec78f0ef91d263c787488ef31e3c3bc461f8f76187a398c7310f191e0e39887828ea71cc43a9476f8ede1e2a3c0c76f0f011db63c4876c8d4b1ea4352473d8f521cf237bc7a90ded19fe3db867e8f631ed433f47ad8f5a19fa3d5c7ab0cfd1e463d9867e8d531ec433f461f8f22187a005c6a900151a96352800a91ff055c78545b78cea16da279c67709e516ee33a85ba89eb19dc27a44f78cee13da278c67709e116e633a85b88b6b19d42da44f98cee13e201ec3af0079001e0038efa9193193c715483586463772401c02f1b9d1ff60038a148ff3001c50947e5800e283a3dcc00714191e4e0038a068ecf001c5024717800e280a389c00714011c3e00389fe8e13001c4fd46ff800e27e2369c00713ed1b2600389fc85c7001c5054247800e285a03ec2e300fa34046978ca31a3608540c48247198e02743698bf303d2048c0ea870f0ede1b3c02a801b003a00a43648b6e8da7091c663807716de136e07d8c42848f346c0c48ca31a5e0854621824717e6024c0f4802502523d52123cc4311ca2dbc0aa80eb01fe12746ae407d85c6091c26d83b1042e01f437f8c9b178e327464a81e903121b4a37fc2b30e8a2d5a167c49d17f501f603e871316ad01f60aa82170566304c64d8b39178e007c0c4809903d2075438587090f2e1ea437f87171cba090c16780e5002a01f226dc3b1048e0b8c26d8b570e261d16659874381f630c23a0c54700311c4e0aa870d986203ac24e870181fe348237dc78f0e25136e12384db0ddb0acc59c86eb992a168e07d8c1289b7091c17184db02aa03940758013001a00541598c130dd6) (ReplayFast.packedGroup 6 0x32ec64a8a2d05663e2c663409181223284048830113e102461818437182603c42948c588017015401484db00162ce464a8091087a2f1a005c4db00aa147c01486eb043606241d3800b02e20eac3674171811a01240168a18801738ec2bc808d087a17945098133008a013450a80bd003608ac17d825703ca180c302844903aa16e42b7870b1082207c404800b065e05c466646eb89b601540148a1f0dd610f404f8b8289b7136c65084db00aa02343a180288603055418089fa8e8724b44fd44db80aa136c0468b3911ca28a226dc02906060154046852909b60154046802906061ed43a1817f02ae261c4b5c3ab00991ed659688e513e627da3a1c74305661ed44f98b8501e62c7a3dacc4301e635723a1c05111ca1ed44b544db80aa00a426d8169013e287c21e8b8289b7015401486eb00aa00a426d8b6500ee28ca26dc08d0606136c0428157130e15e4472874289b70c0c7b684da9467352404a8bf093f3122406d496b963e23945d746eb968e10f450f44db946602544b5898680ab01544fc84db0dd50a0624e839f01d20a043dd44db93f2015426d8028947f05942974a3d804201023a0c5490e8128d62be85830c69136e51a8a2d1f160acc26d4a39845a022a51acc3d01f632ea516ca2d18c203ec6034a2d81e203d460f49f980aa00a44fc8c13016203c451649f9805227e402a4a118a9618d24fcc9f913e2055474089fb13f302c421bc3030d4a0c0c058817f02aa10dc07889f7856631ea4f8cc7701e230f24f7c08502fd10de1598c4280ab00a421b8055074e2ce237cc5130d190e9e5a38b1f01de27e44c340558a3e086c0148055074e27ba367cc3d197603f46a543a7887a179409986030c0a16e441e40558052147c10d89ef0af2086c0c4805500ee179451e40558af202b421e80450bca006c1598a3504560bec4fb825713e207940ea8ec91f1a3a1436783a70df201540778bbc886f147c01480b1086e2ce449689868f6b03cc5c24437843615e43da8c991422047c21b88e5178d28465088ca08f6b15e410d87b5023e02c447289f314711ed650887b4947b2fc421b8cec8f6b02c43da89fa94730acc51acbf3086e33ba519cb83195202c447289f30566356a28fca3316a228d428f8cb085030a041468a37864e0c9431a4a35805228cc5a88c2b016203c467f8a0f18d128ce01480ad193630ac5198cb101de33fc63482b313ee3402519c029193602b447282b313e63402518c43d17c528be201813100d528b662c8a0f19410c06180817e86130c243464a2b88460dea514cbc7012a32a4510c3a10099287e50f8091013e2fe250fcbd1012a334250ccbf1012232ea50bc3050d1928561598bf30122331a509cc1f01222eba508c30302f5283e1818528941b39440db4a0b84ba09a2504c6a10619281e2178380940b05840454a038d8a1d4c21f4a0182c603924ffc5d50c021a324fec5cf0b7527ee1598d3a85bf0bec16f49f9965a3e2c5b241f18b9607c24fbce6d001a01124fac53b0acd27ce180822b0d621d0a4f8c13f028e318235ec21b03123ad478286bc93df325421e8bc713de04ac60949ef886e15e464c49ed845a095a4c3c2b316dd25ae47282b317e524b618086a4923f181c302868c9223087c75a48ff84ae022422847b78a221a323dac3010e011d0e12b85d704191c36318826a8db708ac0b28a608487059412146ad8982116c71a407d8bda022a014c07d005234b21eec16107b91a46073801506f100a603e80291a2d0f961768360864308542b985e8848708e46ea41f18a7616ea0c6c5cb0b7500a603e8ca10486062410a818d03d201f40f881230d220f9400d802916ca1ab46a1418d80fa328403e8bf103e201f403b818d16c90b3e2178378831b03ec61e407d80fa0c840c68d11059e32d436d87b716bd1b6e5f58cfd0436327c65a8123012210dc673802f186e03f402583a31a6510de0f58436859f0b3c3da8b5e87cb00740478f54859f0bf40ab82f2831b0c8403e8243031a0b3c10a8c9d178e0624609809d025600941f242cf859e1d0c10a81890db6007434846db81f62eba167c2cf16ae1c346368e6d1862003436d470d81de30c2167c2cf00361c3448888ff01fa2eba488c09d03d2187a167c189042a1a444888bbd050a05840758baf01fa0b3a488c21503121a440778bae91ff3bd45fd47f58a2211fa386cb0b004a2c7a348c09d02460f960f48f54831b090c190818d193a1a445e3418d84860c8403e81f117c632cc0ab818d16ae0f9463682850e19063604986b111fe337c08f818503da009c02a818d0d95090e64d824319f50c8603e807706422d7c3da87b719691eee21183788f6f03ec61b47b59cc231c40788c368f5f108c228432180ee01f41908b5718621ebc07d8cb28f67020403f82e48f5f39840788c6c8f5b0814346432180fa0c84040807f1de11e7e15182e88d570c6c1ae45a384e20ba224cc01706bd0ec66ef81b2864301dc3cf83210b462ce2190c79f093201f41d88321001a39b407d80f5180d0c860b483210d551e7e03b807d03e22ce464a82fd18261eb40788c588e0f08542b98def037112661218c9a876307c412183b100f90c860f28320874f104c62884170832314c62a8165074d0ec624c807f01462c7c07780fd165a0ec45c2449982d20624109849903aa07940f387068933)) (q (ReplayFast.packedGroup 6 0x39b268dc5cf0a8e0f142da4d178bae095a688c22903891bde37b86fc9a0300d40344cff896212dc4de4cfd809a012c0418cfb80220de22abc5c50aad2f0e320853517861982677c5c51b5933b6288848299cf13f422b847099cb1a546ce8e1299bf061460746b38d66199266dc75508e12f2609581211791334e312863305411e8e286840c8ebf190c245875f0f45334632c82a0999b159c3178482998f144422d8482996b36dc28a84829967174c5264cb18c86384a655c21b1d5d32a635c8f329947398c3b347e5807a1f92586cb8307c62c32239c4fd08e5328629b85bf0ab1327e29c8568993b0b941504c9b8a6a155a64cc5111425325622d8511103d324631f869498f70f1c2da4c7789da14b2638c5dd00ce104259ac2cd1c5d2c562898482960f142c3464b05960a2c5c581812316292c165828b0702522cd2582c12b02422c12636c5d50b960f3a634c5d30acd318632982a7165931663288c3698ab11542384c539f820912621c2c905412ca65b480f7165130f60778b28980730f407a80fb180530f660c80f118b930de1548a64986317542284c2d8e721f0a615c3fd0d19307e0fc82569827003c0e14c0f842a1b8a606c50f02752f360c28223037109d613a874e805b00b45e643a980620ea2603c011002e365c2404bfb88620dea5fcc087010605fa5fbc2351fe92fce04180810bf12fc61fd8beb863a0f32275c4eb02392fa671981c297c7051c05f80da97bb053c7984bd7865618d2308c21b0379183630686870c212f5606384a101d92f4e0a680da97a314341df83aa979b028c0244af583aa1c4439885e88eaf2bd42f447378eae1cda5e3c42d0b5a0cac1e74bc38f361dd42ab4bbf88b62eee32c86348f531ea41d64b8b898e38d25c3c5370aad2e160ab8a8287db0b1c1f64b6f878e103a526c5390acd1d262b48567006e29321f6c5c900a61e443a483ec96cb09841364b5f8bba019c1054b57867e0d4400c421d801a08725a8c03500e12b8628280cf15c12d362b4863104d12d1e5a38bbf07b22eea5a3c3df07c6320a59cc64f0cdd2cb634f866e963f14542064b018efe2bf63cd866495f73064606812317512be633f872f1d652bde345820a95eb1dbc7984af38c6e0b5c6d04af18d8e1aa2577c1eb03ce2fa2576c63304d92bae5ea81e919c92ba629b855895cf0ba41874ae58d521e744c3447388ae11ca571cae301f209dc6164ae3963a03e4622464d8c9a383a570c455096211ca3bcc7910ef2155a56fc27d15a6198256ececd0d2d2aee15f8aba959b18c41364acb95962b3256ac64515a92b2e5658c1b02522f32391c7230f7d2b365668c9095ab09f47098ad38d6e1e92568c46309ed2b3e15e864504b60b2c70c4a45948a11c2566cc0f02562f0a565c12102462eaa564c12917a52b1e117819703892b161c7855511092b0e1148e44958300d40364abf913a222c199887e957b170c2f0877f0f7a2ab255dc5c3039e1eac77482b6833b06740cf8634956f084c7984ab581620c0c12b4a63879e0f542868a629563106c39d4aaf8442054475a40938126027458341a3830a068a556c6470d2d2aae0588aa982ae022a553c0b102b2022a552c43106fd2a861138aa0954707947da4aa183f22a7e0c881da953b19542a1858a953736ac3304a9585860bda549c3df07b22eb2547cbb301f22e6a3b1c76309b92a3605980a5176100a62d2802895170e4c1c48c849513161c0e54a878456095a542c22b05cd2a0e118808a950337c46e585cf0b6d29fe11a81c294fb02ec05f8b9c94f7032408e4a79806e006253bc54314eb195c31a40478112020c02381c494e7056c06180ec94af10a452b42038406029c0364205840a09b2538c2d71b32367434c4a6f8a2a019c09d4a6d84560ba2535c5350ab129a634f868c94cf194c532c69d0cdd298e23184f294c309441884a5f88ba38d2516c2bd145929762e5868c94af0c8c1bd47878bae1a323bbc7770f0d0d962e9861286b70d6c008836494ab1a743464a53815201b2527c03507f6293618e835c949319b43118568948f18c42b64a458eb21ec2521c5d30ace188c3364a418a16117423f4a398eaa1dd42ab861b08e128ce2e9868c946311742414a2d859a0aea514c1ad04d9287e32c829c9433116c2404a158c5e15a42b38037063e0d72509c45b08fd283e29d85b493f714341e384f093ef14f42b349f38a7e00624f8c7590f471e8c70949878c7e384a496c23105c92396350868c903f0d4c24147b58a7e14f400c474588ba13c23a1c24b20091c2e7a582f68dd713ec34646d984a2184a367c4c71c551b1e3ce8e128d1f107439d45fd814a022a2f2c50d09ed14a618d839b06f1147e01a806a89b705640598a5a887b008c04c838f008110de2a085b487cf00b403543ab8a46118c27843a782b6030c08a432f8bba103a180c0c902290b3e0ad80e4830f06cc12f826a81230c6c25282ce80ab045408c80cb09e100a60f3818707cd002e014800b19f601545ab87450122345a0b8c5fd0d19024602a8b57186203c463680b1141d015602a8cb3015a30c402680fd0746348202ac0911a3e015404a8a30812302b45104055993a347c05688e503022f8c4f9801b00621a3c0268d1b1a3a08840a483e900ae1b1c39d84130db210646918d2702b228e2005c02900aa023400580970122) (ReplayFast.packedGroup 6 0x24543b189169f9718fc7e54fed84ca0a6a197c515065d3fae08e81329fcf143c2784e9389fe3a4a7f2c46b09e5383e7078c9092c73f944b1495b897a12dc4ad4fe58962259a7f1c4bd097e236a72ece5d097e2602477c4bd096e23ba7f0c3f30d193f7e32a858a8b5707342d54fdd8c4a11f22d5c3af0b553f6e040807f05cd3f6618d837c8b5314dc2d44fd7885a022a246c64909193f5632b858a9fa70cb45e147618ec21eaa7e8c2ab04d13f2e324864b127d3f26154830c985b30b434b47638c92146c22c87630d29272e25b89ca9f8f0dbc2694fc38d42381c1884fc189fe269a26fc4ff09bd3efe32a86351a47150c69141098baa0d1c0844c439e2e0062246c75b1b36116428d848d0d32034c6214fbd8682120a7dcc45b1426120c2608fb7806e0d7c7dac01703651f063e0848c9a4b19546924e398c7e38e27d9c4c114251b4636884389f63163445a4ae98eea3d1c5744faf855609aa7d6c2d105e93ea644884ff11553e9e32884c51c553e8e28a8fa29f4b0cb42ae4fa38baa29527d0c0ab0275112e2168bd707a9110e221844a91d70bb41af48e991d223aa7cfca3b09513e7628c8ca89f3712ec25889829f33020c2974d9f9b3e384a7cbc08708a13e562328db89f27031c0744f9188ca18d27c7c2a51c591d863b084dc9f1b06c41364f8b8cde19cc32884ca9f133e1401a813884832d5c2b3423f848208fc5124f8788560f3a2b5c5390ad53e062e98c9e933f174c2b74997933e3e0247bc3311d99238e47185c90b8223da471c9970b86238a7c2c135027202940364f83801e005c1ae4f81932613fc4da4a758a7229d27bfcf790b823dee2e188e69ef3269c2e489049eef227c2c8887e926b191432089349eeb12ec4c74f7189fa277a7b5cf510c193da627e89689ec710941df8406895b3da47b184ac9ed326bc4de84b312fd3d8e25784b9130512b64c784ad13a12bc631b8af09ebf134423e4f5b82ae04d27abc5130ba633327aac4b7097e260a353c1350d4e04e27a6c22703b93cf632186451275137e3d5876109bd3cee1a98f39863a0f3a797c6870cd93cb628d8c909e57162c793c43106f134e62ec8d389e4b0cac2b3490d97862432791c31d07a53c8625584809e3f177c30548419082171c3f64f1993be13fc4d44f178cae151431a4f158a362742788c51100c60d542084f0f92ae13fc4b4486b8b2621aa786c51b13953c2e19684829e1336ac32f4ae58c6e2b92783c6550c693c0e2df85c30fd1234e2df88d29e0320fc28389a89dff10b43064efb813a337a712ce2505ed3be64ab850710093bde28387d29deb268c28388389de7195c6924ef18a161174776c03709053bae1688dba9357174c4d54dff8bae37fa770c9b50a02209276ec6091a2f345c3064a9b8b7e2a6c5c34edb8b8e1dfa769c5051da53b5e2e2833714893b4e27e88329d9b115c5224a39866e28e2765c44918e1267e27e8503133d234e2e188d29d3b3b0474e4ec9885a1822763c2570c193b1629a86411e1d27ce2b7856906ae27ca761c5df1d613b067bc86129d7f3e243094ebd8ca238aa522c63b14893aee25c8d989d7311243044ea38c823a8a758c23d0c192f5e1948bd693571a7430448e98b7e23a2484c0b504ad23ae48485c70b8a23aa484c9090b9226aa474c5c30b8223a20facda703e9206e40d88250a0e264a40dc5030a0a206a757c03300d52666416850713313ab616882f69d5708f41044afd94722bf2754c421085a183a752c421079d3a8e2c686609d3f0c8c21483ce9d3b10b42fc4e9b9bc2156274bc59111753a4e324851b1da13a1e04382e69d0b14441aa84829c330b4470c4e81802600540f1808907a9398e04280871cc539f60ae82e49cf302bc0244e7580260472225c44b011539ce32582d10d2d39c619583d49cd70cac18e85669cd3067c0c885689cc7078c00b83d49c1f383c3df4e5d8972263269cc349149934d669a8d390d2634c272bc4670c69394e28d89cc9ca3164c6544e4d8b7e25ba71fc0cf0cc5347e222842d1a3d38e635c8e129c6b00dc2084e318696104270cc70b1b31383e3ce8f329c07054c0454dff84a2347a6f7c77f0f363cca6f6c79b0cbd3776119860c9bb308cc3054dd79eb21a5a1f6c50707d929c63258a7094c710b45314bc38b1a2f0a577c0ab00992bae5778aea9bab0284124479781321e5a3c6c0d30f192f263218bc896df14345b749f9829e27e20d1c02103452aae1158aaa9b9f056429746ed8baa1bb26e4c09f0f151e2604e878898ef057c63b4c718a2a31c2530c6a114c12fde0b08bf6812702640494a89846e2a226e1c2d11c3d0b3e06182ce945f02945174db38cee046c00a86750232021c1ea815d0011283e2e68a0e87cf057c1f34daf845e36ba6d6c3d1079e117418e84829b4310cc6adc2330115354621784950a51352e260847c9a9308a40e44d4399320d7a69dc08f00ae3dc40204d338a7617342b44c9788660594296461183121842400c2bd0582200240cc4fd10312f262578455091d2066282850310312b265e48ac9192d34be32c865706f921f632c84a5053d13ae19b833510f90f9e06584ea8147028c1f34d2d832206ca693c45d09e5349631a82ed1a47151400c4d2186361eea68fc6a10c1d298e2d88a628673065c6ff402b80560e1c2aa833898ef10ac63b4d1d8186))) (q (q (ReplayFast.packedGroup 6 0x2a1c5f94f439eee14542898f429eef23fc28a86890ba6327c6998bf29ea7134c1558d3c9d0701fc7cb4bf38c7a2fcc3054e6782b6039a527cf770972220a47fc5150a261a2440f8a4f036223fc543c6ab196523fe54388ff0ba6399a73dc2611fd5399e4f686089b53021473d4a4f903e144c28a8a870d1201742e98c9f13da293a543cf431a6529663d98a8691ff02d447f49ed97e627b248bc5d30ad1238e0418256903f1a8402e85d311c6144c34686750cee207c1288e8b16d1207e35085d30a261a3433b86750c5604ec0ba8173009a1b4c52c87930a3a002440f89168a3b399c28e81e90ecd296635085d3049a3a0c0048fd714b21822471c6a100ba174c60488e30d1a06b433a813b09a636a435887f90f261b4c7f181e90ece3c6e0c881e09b5319dc33a8e8316d337c400448e38a2a36a40ba88e30ba61a84128863c91c736a40ba851511c6174c350863c91c736a42698c090d6205cc28a84fb0606238c1358e2d04c22da2471cfe31eea12f44714b6981ca2da461f80f118f136a660481ad0a2a13ec60486a100ba174c78d8f751fc612f44718311061e0a8c099815d05d2020404482391ea5238e15f8637034208f47a18e5d11c6073c6d44f1b98121a8402e81b100963f0c1868311049a3c6a821c1b10d553c6e0998e2d1e353f0e151813309a60b3c2b64f5388a2183a7a1c5d30a761d248034db782ba0472631c31d003130262e99026949f145428785d30ade18243058df7016a11440438fea8adb318c6108b2101ea3022053c251041d017602e86a10ada029a3cfc23905d115b62e985130d1a18ac31684831f1a09b41a981ad00da294c7a940a780ba1a8401685d30ada00cc0d680a702ea05cc09884d300da1a343fc8db70cea188431686771e8612b41358f9f05fa0c0c2848009002a3aa41ea40a7835206b401986a10ba6029c346867503c21d9c26987f91eea3f8c0e78e5c814f1a8428a806d010201fc04180a71f861e7c187456d80ba293c2e9851504da18c42b680350d55318e8208b3101f6318a820c0ef01e22d2281ecccf16fa03ec6274e658d4209441048ea7061d293e2e986a1005a1a3431485a70e2615b4527800905f60bf43c9903d0269328e33a8e65194540f652780090cea39dc8088df700ce07846515011802e004c33b811d1cee021c7cacff1001127de19483cc91ef116c268444b920e0b0c22541938326375a225c9971352263c4de89df0b9223da0c9d02b1f290176808844b13ee064c2e9856f0a1e00cc0d48db9204a259c088846b1ce204d402e817e9d8f08e42fc4d25885e0dea225c9f71a4a064c65985d3202240f428a805d0ace18c4515844a9ce3043409a81550199112e3118629080e39c422580891d8d40f681e8033202234940c98cb314a601b4053903f97e6183281ec193133d40c60b180cca03f02241724b018c6e2c02808c19313eb174c4fa5009857a0b3417b50078a76174c50785bb032240a24fbc1930ba627da78cc2bd1d65375e12e8bba9a4b064c5f8c5d3035a15ba4ffca2b17f618324b3c50f08d604444b3896d9f0e13da4b3c50f09e6044400c4953821e13ca48bcea907a118f6309901f0c15064e5f885d3193e00d40c989fe89af14e42e98c9f0caa36e481284670c6a1a048088612832734940f284d717e214e42e98c9f006a12ac269851306a60d1423b8ac100fe020c053860d0c26177c2f586811e763e14081819300324094088863514ea18f432a89171e32254c4b3876312d9254e15f90071bae1ef40e7872912a5245e70987991b36401c7879009122d34965f885d3193e00d469289ff93fe06a4802501ba04a09aa4ffca4f17e214e42e98c9f006a0c6c1ae901b0a2a40447a889ff011208a4810501ba036174c5f88c9f09ae14e418d8db9006a4094135860d0c2617c434082ab20560de2810cfdf06f134965f885390ba600d425584d306a60d1423b901b09ae2b04053860d0c26177c34090250c6a18f44838e130f32366c80388d08327004c0c9811d1a4a4084818503b8cae407431a50398ba606b464f4921859a248281bc25d205636e24a9ceb312a540d618d902490b30b5c42c50338ba607848148a0ea06311747f3502f853e40b6063863497e300d480d8bf1014e01b412b834301120dea815c6591cad2fc680d84d7006a174c30686130d1240ac18e83fb085a2f1c5f885691b7204447c2502b8ba6406c26b860d006a409c0d4856320522fcc036834317f540a62dd85ef03b5409e5668568a04b097c1308018a0470d14807501d84c6407226bc03509ad3f8e7f18f74a043149c22e869a9b1f363c6b386931b19407e2138450a03b099400c501b835a3ff280cc2370389367e25e897e9a5718fc6cf49799a56359c1598cae8d37149c28784f7021e14bc21984250c191a5634a869b0c8e0b344bc4ce58c7e339280bc61908e1248616b8920a02b14f42b44f759eea26f2809c11109ed40460048e831ede04d2807cb6504da097c00c49639cd2078a4adc95b12c540360868132a017196423382650c69402616b8696a00f0b3434b50058a26400e6cb847e9fff14647074cd1992e14b4293816319a13ff6137826d04ba0aaa7fdc1ad041d3fe60338b1e9baf0b3415e8dd705753fde4ba8ff592ba12e44aa4d93859a364a4dac9af0a3626d27f7c1310d19244e16b8912922f) (ReplayFast.packedGroup 6 0x182a755c2bd0596365417a81cd1d55422615e8dbaa10f125441a4499801e1262842c5db0ad1420e288835308f939a673480189e2b10cc78a50818b8a164c57e4b0788c627da3e0c677160d1a6632487c10d31294e0198a5297833e5418e8008969f0b5c12d82b692b315044ac412b82562d3c5e0507f8bb215ba6a5c45b1a9527562f58436825704ac5e049c393aa12c44e14e27844206ea48ec2d71239023e0478040992708cc0f14c2188460dfa60ecd950596389a5e7c51109092f1631d85050efd04a65e2812902422f3a5e2cbc50256324a60ac0110091048e5d98c1502463082608cc11024630725e0cbcb02422f025a7c129191d2ca6594810101ea31e2013c01d004e2d3a83ec19d03b53ce62158bea9a430e646904e5588423ce26eac00d20f90ae612d82b89803057c08a4b1982c603aa4ebcc0113ae2c624cec2191caa3752498c99d01b224c283ec01506bd41ee0778ba8a0f3084c124496b815e25aa83bc197045e070a83ac6a702aa04d2733c0c31ccd41ce2148323070141c62b98bcd0e0a1e0c2ca50498b9a4122837c5d7041141b61e385e4a0d708dc0e4506982c203aa35ac6b51961419e20a843aa0cb18bc27984f706563e1a756c2c51d593a46319862709511da6290810b1d221da2831c2d7128941862888410a0bf15042c5505d9d5217b42da43cb879613c282dc23105d141661518e2ca0af0b043bf50558c6e0b042838deea0a70a8c505505184a23846350830e98c719dc708472d806e318a26ec72d09b9408e2579023130d1c8e32587231c3d41360a98114a097028421d4e7f82ae39fa015c3d90055296e057816514b502461cc8090833f077c0ed819f0b69300607d80f51801412629d85b69a4f142c693504781320102822c2a1059238e26f0c34d18d1155e6f08556a08703c45a5c0ef169537e612d8df8a06f175c35082510c15408e3cd875518a940562e9834d1499400e0ce81e29fd7161c80c4dd584323752770c50f1fd525662e58958865f019c19745a98b7e16a2084c51102113b4e7698ee09faf1a743764b878b7e2e1a5b7c5cf16dd2b8e2878fd6834f176c0d341d18cee19d40e88b68881703c4571440988161a2c2044e29805e38a276dc6391db53f9e08181349fc713fc3544f9184c209aa79dc1a10abd1c2e38586609e2b08b45534ebf9d7e182235cc6b90cc93bfe01a81329d9b34942544e7581c20a7a734d01d2055395e31286270199343e29e83450acd0eae28783aa964f13f476649d781f603bc59345858b0a18d21d5cfe709ee0eac0af808a889725fc281897a80bb017422581ad13ad33de1ac902299bb33c48268cf68a7f24b40ab815d026d069e29f81a70ad133367a2858b187b17ac2f981e293df02044f74c0382a604724efcf1513bd28b60ab813293af174c10685691cd214ec7b048ff8cb23e4240fcabb13ad1cce0d8901a889723fc2e9844b095628b46598c9f006e1ccc0d490028e67112c7ba85d3145a327c02e881f11fe112c6598539035200dc2568ff70c7e300c1a18d0f19ba078420682cd089a38ec09d816920121ccc6cd86970bbe3f7c25681a91fc639740bf81cf010a070c3b390369807174c64f8cb3006e2c6e1ba835c949f097453b4a2d9cae112c7ba844b11fe207c02e8ff7149e3ccc3cd87a50e521ce45168f330f4a1ce43cd87290ba614ec16690091e3a05a42ef81370b6e040c8284a2d945a05a48044a2d826e040c7f18e5d0da7073c516451d98062d0c61e8b1a89af1e4c28e86d28897112c40f88ff00ba174c09c813b02a6344c66683592046395c0d4900509a23b9c5fc8d0f1e76135a72bc8ff1a26017409d881f17f20dea6bcc4611b71344e1a28ce188be120a4acc5eb0b6d1a6e2e485c312b1148e32a8e568897338447f805d0ba61a6c225840f08221084822444b8d36148c47f881f00ba174c2b3856f0a7a14fc0d88d1308951a6e670881f11fe01742e98d7906ae409c0d4869b19bb174c66e88e3208935e62e990431af1112e22589749af340548234ce199c2343e29d85d3193e17ac80385b71b5e3f92674c1570f6605fa4d4c9bd0a0626a25f0cd791aa9285673a81da8a47017447f904919d230240d881a9103e33742e985230d37103422681390276054c0bf45238ba6285402e88ff209233a460481b10352207c66e81390276054c2918df719662fe40bf818b207d148e0a9811d17c2146434d8ce50a46177c0c5860c99bb174c66e8bed208933763a4853d1dfd2f8608e8db908d23f9a575caeb1a1e2f840f68cdc9dff0f4c689cfeb003133a682485d30a76338465985eb0c1a283c1f7874899c314ec2e9856914ae401a5f6c4451dfd2f9633b904a97b32f646898bed03d633a25eccbd903ce07b45f24bd997b207a46705051839a28b26aecd5d1afd413e16682b8a09b1a4c67a504ba03a2eea651cca30e25360e56884f5084b10942974d5d9b061a4c6ae504991fe207c02e8da91e9204ea823c5690ade18c47c6835ca08b411429e83430acd41161ea8feb1b7227ca7f5c111027135e66ba86931af13f967ef88349faf04447f24bbb88c62eea471c08911c53f0e113822d0b6d3e5e55085b69e87089c0ed48ff91fe145434485d31e8618f405986129eef174c5f94f4391fe207c0588da902fd2a1e018804a91ff174c47f85151e863ddc0d885130d12)) (q (ReplayFast.packedGroup 6 0x27e40558be3176a0564217808b046e3fa402683a10c192f8e7778be29b830e8460a8dc09ddf27e40cc8fea97c72ee44fc8be31bcb1a4c5d549f9974627e45dc8bb7015601343588383073a304e5d090ad20e127e65d18bb70156304c4fc804d0d620e748568d9f933e3bba609cba3045a10c44fc8aab0bc62e945d581531b3d2f8e5d482350506304c0c04b8587060e3c1bd831b175929f624a8dce93f310c40558b8504662eac04583b5044205640a98b9b176a2e7413b8a7d13f21b940e990ff030a06da4fccbe313f2121c5d983a31bca440e0088f26849f15cc1278bb8a1ff1ac45d04d9f85662e72050cbb9083202842b882110112121c1b78d9f173605348808ba3045e16045d28ab70ede17a42d28693175e2ed4540849521fd44060a682771d6a3a8478280050379367e1ba8d9ea1ff29045d988c9039143f60de8e6f17c540b6062902ca1f714bc5da50f9960643de05890f581ea2e7a7edc27105d63f6a879c0f521e303945cd4d1d847a023421a838302d202dc8768b9b17520a1468e907701d62e745d1813f042a3df4877c4a5176943b605590eb973e0e8c874c0f71765439e2b98bb69e2b01d403c8415082e10645d78bb5177241cc78a902b174d43961918dbc94f30bb453c50e388322ee20ccc18f033209b2777cba517422e9c10381e710a539760cb81a1015a2e9c1038197174a079c4284e5581360102717c0a1087d2bd62d885f8952b079c1224a7385122ea252dc3831069286e10f8af48e0f0a0c5d44597862a2eb41ce804e89c70fbc72a44e1813a051486643e787ce2e9465587050e6217a42cd85a5175e13b46f843e7885e059450e8231150602ac1f38b9f02822e6c2528e59074e29cc2718299051e41f2039c0730ae632ac38287310b2e166c2d28baf09c237c22cbc2c90ae608541908419083e10745d88bb5175e05942cb800103122e9411884db14b62e7c58190e3008206ec36182710d5e3bbc173459786462ed42b985df042a06d450d870703721c1478287830e32165c2ca82490c7e171c1618ed109f62a5458183a11b7a3704843849f1fbe2ecc23f85411cb92a5638287830b2e38bc3e187391e0a1c641248a9521c71c143c18597020238e2866c5730dc708543718ed5030606240f28e011749412e2b990cc89c304f403c8147086a0bc45468b9f027e051482542f1885215cc10a8a83174a062465587070e0a3a540f387310d762e842f4859b1d3e0fbc5d6843d05e22c0a0a3c079176213848708147175543860a8814920972ed42768b9c89c30c8c2148dcb07aa0f5c2cd843b06421dbc3a8414797620c8c2b98079027a085450e90e1173a051c0a58b9b176a129427484e120e6039c075800d04e240ec0dd85410e0a41943a983d7209543862768bb5029e2e6c858cd1d17512f565d88571042a00ec11e8a1d1f56106420b8bb9176a40ac5cf80b704862eac07a8b9b02c612945ea8834a05715c40ac842f0b0e2e8c5db82150be6136c0458bb101562c0c1ca8e27175e42c48154e27882a3eaa5eac36906de15f42b88bd504e2389c74a86bb0082006c07380c7207542c61b7842f1b9d40ae21781590be6022c0558b03210e20d47bac4a5151d2f560768bd5018a28d272fcf75173e14240618b9d0292397c5d54f75827e0b3c5ce4d9f86f22c1e25282978d262ed2147c05b027507267ba819b897e367a093c587046e10c4093838120e6066a093c1270b0e08dc2188a5706f6066e193818d0bf1049e0e4836720560a0c0938467160e00640c78a0a824f40ac0e4828f052e049c0cd8634a11f116c8474afb897a26da095c12b15f507262c390b114ae41cc7d381c90d42161c11b8e451ff9246e16682d712352476166891ca1bf126c2498634a0d70b3416b88c4a057161c8354bff997e2d0c07c8c5c83930724583c00f1fd5072611b8587216241cc21885f90b9616b40938b07039103fe07c80ff02022ffa583c323204a038c6eb8be5143e40ac24f8b07054636d40bd811b02cd43761fb8a16a1b7038c86cc6590951254e287895298a314542034c4d952631321f1d0d918a20f8c5d850d987d20f645d750b18b0e08dc21890b121b1066e0cd8fea84eb026c13a90cea1b308dc2c384311fd6066c2dd85f8a1af10c47f58587002e0e0286ac01106f50d8e01b8362a1a70f6486785a521a31d3455983b8a19f0f6483350cd84463eaa865c64f20bf17ac82f50c99a9241dc4ac50c782be138c08c419f833e16e2862c18b15cd430e43a816d0fa543060e282a0a17f172c7e185ef0c1542f615e8954a177171446c50b9815a013285bc74906b53ce61fb84e11e71137e2e084de9e0f116c78350b58c6e36ea564cd991c163652091cac902453ae633f87392011309e2ea8eb88ebb07ac0f48c2689231d7424850b38bba36d2858c5cb0bf142be0788c3aa15b2e842aa8baca157118c27c49f38bb227ca854c62704d13e96229861b1f4a2c52853c5d90acd42962eb8a54a1471704283877e9803005423485e5180213c27e0c8050a0225a24eecfc113b9428641e850113b930b61668c2d201136ae6d5855aa13f14644fd44018802147a84ec4a520e5426e29a8778a13302c4107470b8c8a1c2a84bc4b9136d42562278612a12717cc305499d81422672848c6570541423e25484c117f5423632582d705822b72845d06b1a92) (q (ReplayFast.packedGroup 6 0x168e0618b9d027e1d2c5d182991772439c3a58ba3044a01ec18a808b011a0a5c2d18baa877b01ec14b8bab077a038417443bd85322ee420e807b062a022c046829717561d2c5d180c3173a089400a83810ae21cfc87d429980f60a5c5d580c7018a005450e88b1053218d417480e107790a6603d829705322eaa458c315052e2eac06380c5143a28d4763473f8296168e2d1871a877b1504882429985320ba218ac73f077a2e9414b8bab01862e74063842f085210c45da84f9175e2ee40a584d90b4a0c54458473f87de129e2118bb0877b0a5c5d583bd17520a1472f43bd8852030c5ce8431052e2eac00981e3062b2ebc20982250dba0ab42cd8a0f062a13642178bb4862b104c00a800d077a0eec18a83d7175a0d7c1ce839b0e7e2c0a14bc297018e031450e8a35052e030c5ce8015018a031c0098a1d05662e940f185af0c6a129c882477187aa0f3c28684f28edb1294882429797721db45838297002a281a3b7c0c50186107c20e8bb5175e37d4839476d80f61db432a865701d51db60618b9d018e03140098a1d0c6a15040f1910e8e9729cc3a545898b02162431a474b8026070a112c74b0422004c0e1874b0eda2ee4112910a8edb1d2c10880130e9b161c0e245858afe16123a5cba304362e9410a8ba704422eac1118bb90422004c03d8a1d05d239fc17281e304ca2e7c17d85af205e0a6483d8b9a8e7f2ecc5478101175239845cf473d829e052c0a88b9b173a42c45d5470580f6039a2f4c419086a2ebc1f187310b4a0c54868443b8ae6088c0dc87050ea6441a0dec01300f643c420c83ef0a8a15c42ef8017143a1cf40de8ba30452065c2c48be9174a087c798873b0ede1d2c2f4859b0b4a2ebc2148a81079e118c1eb8a5b087506f639e822308320fbc0c1807b1d6a3c140de827717522eac11582de8e7b053c0a0814d176a2e7c5d5842f15551c0e20c841d17623f3c5d74441870611046e48bb488830c8c1c184ab07de10d450e83ad1c5e110420c83d717722f1c6e5870309d22e84017873d220a409451a473d943a128c71482610c691cc61f78435175e0f8c83347038e062edc0d08383047a01ec1ce8bad215a1cc45d582431a3a367a398c3ef086a1e2438c871d0ee21d4c2ca80f7088215c45cd909d07c51c0e0808b02887310c403d822d0bc500ae10a809d030a06e437e81d30e7a00ac5da841717b900ae2188495210e35441bc8baf175a0c4c0158bb685e302bc026412780f6084410c85e3174d01ee03d8b03024e0e0c178407b824e01ec5d883b9872a2eda093c07b1762049c20b8bb50772445458143b980f62ec40938415175e105c5da83b917660e8c84343b980f62ec40938417176a058c5cd8159027b03dc5cf412780f62ec41f783b908722e7c3818b030e622eac0b08b9b00f62ec41f78127174604f403f80f717660e8c13c90b91742337c5d3473180f62ec41f783b90e062c0c21c8b9f024e2e8c09e82210e622e6c0b18f7d17691cc60938ba300f62ec41f782212202121c60790e88e0701ec5d883ef0772049c5d1813d0e063eaa21cc07b17620fbc1dc8127174604f44fc815716062eac1108faa87df026c04f90fe877315c40938ba307de2c0c398839d176e2eb42b98bb900f62ec409e83b920e6121c39f8a250e761db43a5843907ae372c26a85250a422ed239fc323024e2e8c110821b17562e940ae816514c50ee603d8bb1024e2e8c09e8085175e0f8c18a84390e9e1d343a5873f15661cec01583b9043608545d0859b174a2e9c0c881f903b91cc6043807f182a0dea1f7c57100f62ec409e80870e620fbc1bd8a5706362ebc5498e888e63049c5d187038442445c5d543ef8e6204f41cd8bad00461bba03dc07b16060e8403d8b0305e301fc026407b976e01ec04c8ba705e2180c5dc407b824e2e8c88a8bb500f604f450e83ef05e21cc45dc911717562abc782870317361274793801505022ea2381c22104ee1c6c0db8571000a1c0c5524c1d857a30721f7c39f0e6106ee2a085b10b1501ee88a8bb508362ebc03d8383071e0fba03dc1bb177201d488a8bb500f61aec20d8baf00821cc4011839f07df2eb41f78e828377107c1908bb502c62a3a03dce9500f6049c5d191110ae232ac0dc81bb174a060c88c8b9b04ee2eac0ab90f4a23302140b18bb508362ebc2d881e2a223445c5d59111176a44560b181592229445e0ab8161222b2e7c889c0f51735444628c841b175e295c1919073073e2a3c0ad8b9d14c6443e1598ba4a21b1a2c3095109813a026487fcb9f17c62c0a127c219049106666e28bac824f049c539824e824f44241278127010a06640e290ff0cae16045d38ba9177208645f18b9f013a04f450e828304fe2eac31a87890e2a1a3c5d78693176a127c2748526a2171c1c5d55109824e2ee41788b0299f70e5c5db4127824e3faa607c08700fe0e8c67d8048824f065c093473197662a3c0808155173d0bc617880f5173605845d58163052d0c8620f8419083a2ed45d88baf073e421a178cb9f02ae2eac0ac8296849f02140cc81c280e7022c5418211046a08ac5d28ba3174e062412781b90132303c38280730e620e541908bb10b4a0bc45d751078826108c5d88395013610fa882c431070143fe5cd8be3015a43ac02643b581620ed2838c2930c6a0bb40638d9708d93bbe14b8bb897c7) (ReplayFast.packedGroup 6 0x2ec43c487190e2a3c1439d89c7082a105c13b8baf176a2e6c191876c808f2edc000804f0ae215cc5d18ac7174a049c5d883ef0832087c5d0802f031e391400c808106260c6c1918047175a2ebc1c190d2843f2edc0278573174615c410f80811cba071210fcbb7009e15c40938bb108320fbc2b98ba3158e2e9410f807b008e0e0c1ce8bad087e17a43a884290d5e3fa454a8ba6808f012402390d4824f02bc6e0404f824e0ed45d388b508522ebc2118bb101062edc1b68803009e42b42048a930ad6224a1dac12708463b0a093c07b024e2e8c1da8ba7015a3fa21dacec3015e2882093c127176a379420f8bb717c62e7c03d84e1174e08ac2f14127824e2f8c5cf83b500f2050c09f8bab07ce2e721dacbb7024e2f8c5cf83b5174e4424220878905be2eac5cd90cd064203160628bb28883000438c87151e0a1a3c0dc8bcd175e060c5d08323005e00621dac07b015a37342f18ba504562eac65586fd156602b4000807b05662e7408e84d509da2ebc20e85971f890b7e5f18b9f00021e245d58e6d17510ad6000870480532e9c884843108522ee45d781c5031e065c5d080291749074e0e98bb5082e0fbc5618ba100422edc1ca8225940601020e9c1d3085e08947ba8380844b074c5d9839307de005c189831b06462eb45d78415158e40645d290d31771074e6a883b9092a2eb4839802304ea2eba0e5c07b1fd235240e3c0b1173e2ea4144911282930854000807b1dfa3c143488a8f04e2039209ed109087d02e621a8215221215c47138bd5175d02460488b02812f000403d8b0701cd024604b8b9f22122e9c1f78bb100f62ea41818ee680eb03240658588800300040488b9b01ae02445cd8001027a2e8c5d48277175602e403a857104e2089403d8149038e0b7c5d341c7a21202e403a857101222e6c00082770dc62eaa0a4c22b04622e9c5d29109144d04f605c800104e202445cd80131e8241dc0e18ba7174a08d48848bab029a2adc16586af20f102e60488b9b001a02e458183b5009502e6000827101222e6c009807b151e03d41908ba9173e2ee45448ba304ee05245d540758122005405c837b00ea16745d84075802a02e41c0809100ea2ed424a8595002a02e41bd8091076a2e6a03ac3ef002a02e41bd80911736053c20b8075076a2c0a03ac01501720dec000827101222e6c03d80f517522e7c09e8ba304ee01d45d58bb902930bf415a413d8026071a05cc00104e202445cd800d002602240418413085e108c21881cb176a2ec45dc8ba3029e0fbc13b8bab175201d40248edf062901d65cd8383076a0914581400181222e6c11280b9002a0004209842f0852108c5da8baf1762053c1f786dd1d421d4c2438489176601d41be83830736433c5d64075800210bc5da80911736104c0a7842317620fbc11286dd0ea6020c006836d00922c0c37a8bb6800300340008075176204f473c8b02827b01d45d8800101222e6c03d8a1d01ea2ea45cf8a8d1dce11440bc83071c1901d600a800106f202445cd8075176a12545d980c50e062c0a062cbe3027901d61f7801500020de424380911736089405c814f082e3a82000c0910b46378c3608441160600045d18075174e2a3c1cd80c381862eb203ac01300f6031411481488003110458185a31bc61b0437281d3070608943488001174e01d406244418b461b9c3a9838317c60e841ce83a3173e2ec45d68bb30e6211045d380c50872438a000c383044a00040204691a08e000600081b68b4702445cd85a3029e05045da8b9f17c62c0c3818690852f0a5c5dc470381221b0e24a8a8e8d2301ec29745a38d222eac0488b9b044a02e400a80db090e0ed41c08b030ae22a3c07a839f173e2ec455583ef1e2a168a348c0911736089405c8015029a2f4c24383810ae20ed45818a8f01ea0e7c5cf8bb11e2a0fbc06285a38e362e8c1dec5870c190ed65f190ea818b02445cd8225017200541da82290456089c5d18bab174a05340628eb507de2ec41de859d873e0e842caca8f16050ef61bc837b090e15c45e98e6f0c210ed60488b9b00f6022c2f190f8862b43d458141498e061d345dc4147885e10c477740c58dc23c1406d859d0c21030e21e8bb68123030c5ce814701222ee411c8233221e2eaa048c0c3173a051c0488ba704562eac113910e8123051c04480c7018a00540098a1d01222e8c2c4838101c2071a048d1090292051c1128091176a107c18a8b0321ce2f8c5cf91091e621abc5138ba504621e245d543158292051c044807b048a0e0c3488bb7093a0e5c5d94245a0962eda048d109044a00540068013062a106420e876f17622ebc2b884a50f7602448728383175a2c0c5db843d18261b0c3578781048a2a8c2ca4315a21205241128f310d5e0c545d583b516062f8c3c48b9e876b0524112814701120054252838106f215c41c18faa862b44248668bb68293051c044808101862e7403c814b027e05245da8b9f1756090c5f18bb905332c0c03d829780e62eda0a3c0c3173a005403d874b17460c54045808d05322ee41de8baf0b462e7c05983b5174e0a5c0a58bb5094a0de41c18147176d0a5e03d83150116168c5cf8a8d05322ee41da8ba70832023414b8bab0e962e8c39f86e28b470a645dc807b062a022c00a85a3083e10645da8bb1094a113c3dd473f85322ee43a590e71745)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa400d802b160602dc3618f14800300040158b0300522e6c5d480f5173e0bf400d808100f60b92000c01b011a00a45cd8bab029a3ad478286e10e761aec0118083008e2eb40008ba304ee1c6c0278571000a2f4c24382908003008c0158b03000200845d0818f003602040e14001804600a45cd8bab029a00ac581801b011a1cec35d800100f643cc5cf80731519013e13b81b6808f006c0158b03000201ec03c8a8d009d008e5d58023008e2e8a039c02b1606006c04683b90081011e0148b9b029a006c046802b16061cec35d80a1008e01cc0618ba6814300a45cd801b00562c0c54690f480e700a45cd814d00562c0c00d808d000228745d4827f051601cc5d0802107721bba039c18f14f1011e00d802b038e2c0a011c02917362eac0a6801b011a020c0158b03151e03d45cf8a8d008e008c2948bac808f00a40da865904ba0a82014c01b00562c0c15a802901622e7c080849d176500a615a849d176600ac5818cfb056a12945da849d00562c0c5d380291746006c04681490e9e011c3c58bb0808f0ad424e8bb300562c0c00d80b302022e7a014c00100f629cc072401b8142006c217873d1769006e05080291746011c0158b0300f6006c5cd814d02822eac5cf8a83174a035c157879680370ad405c8bab0142006c0158b0300f601cc5cd814f176a090c14b407380e62ec400d80291746011c0158b03093a2ecc1c981490e9e04f205cc0a1029a054410f40a180e62ec400d804700522e8c10a802b160644240508bad0047008c1c486ee8143006c023802917460854884831b1d6a03b45d280731762011c03d80b9028e0dec541808b06f22eac11980a0828f011c8848029174608542148baf085e2ed4558871504920bac0768ba500f6051c4968baa81db01cc5d8801b008e00a45d1821500562c0c884807b144e3ad42b88efd00f22eb418d80b917f60dec5dc8089133a0bac16686bd175502e60158b03008e00a45d1807317623bf403c8bad07060e6c0a4407980460e2472a40738036011c0148ba3042a00ac581910900f6108c0398bb7011608cc5d280791d6a289c77e8571087a066203cc073084601ec0458239017101ce5db8079175e2ee4211801b008e00a45d1821500562c0c884807b0ae601cc5d580b90d1e1c6c1688715049d02e65d5842300f605340a88b9b176a129429740799772006c0238029174600ac581910900f22eac05c907314ae0e0c1cf8bb7151e412c2528151176902e6014807b1532011c11e8bb900f208ec5d5801b174600ac5819109000215c405c8383073e0dbc54780ed048a195c87081bb1be102e60148047177201e45d5801b174608540158b03221220d42439101173612742528bb3176a05445db8397209501e6211801b00560a6200dc02b1606006c547807b06422ee403c8bb5082e106c5d88baf073e2a642f98a5680f30c845dc801b173601e402391090056354424a8bad01722ec41cf831520562a9205cc02b160601e40238029174610541c48baf017241ca00dc02b1606011c0148ba3000201ec50e80e501ce09c4250849d094a2ecc5da8417083e106c5d88bb9175e2edc1918a99072e08cc5d289c71d2a1aec823843d00362eb480e8ef31b89035e138800100f6035c8784029805208dc0238eb10052011c10882351756442403d81d303de1c543c48249173e0bac77341efa2120b6439d41d3846e2ee41178ba5046a2eac20e841f175e2ed41598c771739072e18d8018837b099c53c402980522ec403d81ee8053011c11e807b011600a40238435047a0ef2023cba7008e2eda062c023071209d204bc227183d024683b8f370419013e8798b9e808f00ac58180470ae2013c5d181cb00562c0c0e984a6809f011c03d857307ea2ee2023c047177200ac581807b018a2e8c111804f011602441158bab012e2e6c547814d04ee0c8438d40c5818a011c5dc807b1fd2104c114800100f6292c1b98bb1044a006c00c81bf037908960158b03045201ec5258bb1072a0fbc11240c580562c0c03d80c5174608a452581d31761049e71981c4818b011c5dc802b00f6013c6e6808b174a02441158cab17563a5435d802b16062e140158b030082008c04b8bad151e0c6c1cd837a809f00ac581843b03122e9455081851741011e03d83f48057011c5dc804f0056049c5d080c51746397480c40c5808e2ee421c8ba7009e049c5d08be3173e03143a886af0f122eac3a78f05221208540c282491fb606da093c047177210e45d3804f005e03143a886af05be049c5cd40c580562edc0238bb908722e9c02780af176244242188be3173e03141bd9105070643b46e4821fa1de2e6a015cbb7008e2ee421c8ba7009e02bc5d89109000215c42c38ba3042a00ac38c871d1e0a1d4c0dc8183030a2e840178019018b0c6c1918bad175e0e1c867402b843e2e940238bb908722e9c2c38ba30b0615c402780af17622f8c5cf800100f628743c482df17562e6c68e8ba906262e8401580c4862700bc0c8801904ce28da10fc047177210e45d38587174608542b8804f221232ac7828719152a0b7c5d08b9b005e049e876804a809f011c5dc8439174e10c45f18b9f00f6022c1088237046608e45d18ba517560624027857103723c1438c8788809f2f8c5cf8047177208e45d5814304662e9421c8ba7046e2e8c1089109024e) (ReplayFast.packedGroup 6 0x2ef632e82b69777365c24148ff91fe39a25dcc3f11fc12d1e27c8516949f19dc31a846988d611a400c43298652293a03ac36900ea0062554c62f155116765a3859d17722ef25dbc02f008a02047228587176d2ee61f48c86976f00bc02280af0af218325dac6af0efd2ece16882c505dd2d860f1820a83ab062410d81d4808317442a481d90b6d007e8578b60803b010400e801f00012ec631b8f3e975f11ac0664bad9ba63f7a5d5c15d060110f604c8c5308792ea61ca8e26974f36646ce8e72974b118c25441e9800230cc0f48c3893332664282850310411d763ae8000941305840aa8a091b51056e0ad8132974704cc09d850f1b6d2e8671682e0973f298c28683c32049056e606815a973b3d544c741af82da30b20d3c5db035e069c5ab49ad8c4e18c42c5490b881a340420348ed91da26b42e4890a91db171c2e288ec9737171c5cbc5c511cd1bbe37782f68577073415d4b8b82be0462393c2cb0e4d2e162f58c269653204428089849627407400c8549177d2c1e1668ab6882b025420a4b03885a0f32561c4bd097e203255fc0f716252ade17b8f4b1e6506be0d785669567075c2dc4ab181c20332557c1cd12b121ae4358876955b17dc21b41af8f6a06bc2b74241834e090226ec4dd05712aae1688e2494470b3416b87f0882b0f7c20a8a22955303346914aa39b362ab254ccc232086319254ac95d0a0a2012549c4bd1325257e4af85e112c11c6638c8986951f39344b94a8d987632dc0778c74951325cc0b6883c95070b3471c4a818c4e18b4319900294fb18c4313862d0c6606746664a738d1e13da531c0c90235122e22c851b0915297628887948e7f171439f473b81661cea1e1c3c31801296e2e5905c92cf004c4b344558d421152523c5dd18c528e60fe8e2293ab10bc53e478d8a223ef226bce8b09ad023e128906e803b007404740a78bae029a3a2c50b0e8916962e589d482b7056c72c4401815210020e8c6290c421a0c34086090742162c7b386750cee309c1e8800917ee0dbc29387fd000e07447ae87670b4a0e7c3fc878d0e1128b62eb8e648d2b324434a4a278b9640a2219c5d71ec1102e2198cd0807700ec2054967801a259a512c0f32081288615e904e943b19dc5dd4a078a1a3d8a131c2631e2d280e2c98e9693f3175468f49c7863633824dec423031526be2da85bb0862356a4cec0a50a3d254e1cc87ae922b057454146718d3e19c2458cf470abd203e2eb86f88fbf0b2c326479797161894367478b86a63d5a3c4c62f16291e063d58ee905711dbe1fe8a168edb1a8412a87618ba642523a9c5131a950a4614883ac8ea31a843e0474f869e1202326c25b0c991d3628081070ec11d2e0b690088e7f140c51c473d8c6e37ba39dc427008d1cc639b90088e3b0b1c35447199e96402238ac67708ba3bc41d842b58d420ad21d5c5bf0b8e235a0a1c14502861ae20fbc3ab0792022c292895280a70b1c02985071b4e07da383c5410a8a078a382c34918d11c0e7cd897f096a26ba37ec29d053e08d409346f585c234f2173c15d05cd1bc61528a0a8ce30aa413486270ce1064e12e81928ddf385c13d46e984b63f32373c0b10c5e41b2372c04f0b151b8e0b1852e8dbb381c70846d984ba18d2366c6a106e505c630081708d8718c413282630d832d5c63446bd8d3e3f2235dc34920fd1abe15f82bd0fbd1a4616382c511a11a3e08a811b02be13c22f4cb7b07be2de22cecb4719010cc62ce83311125178e51b837882fb02040be45a38026005c7c189f306c10cc655f859d066222122cec4eb157d165e052806e8b2b104428683d5081115ae019813889c30974253ca4f188511562eb87c0888328dc1be443f8d1633dc523826c887711ac2348db88873409420ecf950c69104e166891487eb173c63d43ef802e076c0f082331a350f9e2a480b0877b004c00681b2877300bc02543b785822bc20ddcdf1037625621dac5cb1b9627521b9c67514b90c8635085d70db101f62f7807c862b173c2f58449184e0c4e344841085d7097429c81931f010b7e82987b285b3141440742b799fe0adc25e89ae83cf12f44dc402b80562fbc5ed81e717cd0ade67f89d0856b094418542af97262e5c3498b728533086c513429796522ffa145c45b210509d61ac900e849f098451441f5858e1724029850703e909261a38bce846f0d34240862f18d1053611b821f029909168318e38846f1954453422f8bbe40da112c3990c11087e16b825b01b212dc56a4213839e096c16b82bf056d07be2ef8eb105e907ae257814683a7189c3128b15038f09b41968f3a836f0afc76d4199859234aa0c7c5131ebd0546268847e829b195c43041498dd204ca0a3c455066e140c23841418b26157a09ec34709a103b61618eda81af38ec061c5790c2502e60068f8481630f1c4fe40a1835609b2046c0191b2e0d0458a407b9ee226f203cc0a900d101ce2ee8ff8809f18c4311829a808f08e45544003882e02541ef84d902161bc472082ad0d9a0edc0018056805700ac68a81eb19d500ae0f681e919c500a6344813a80470574516402184523cdc82c8256803710242ee8df10a1a1042002c5cf086d00060148b9b00562c0c87a801b01622e9c00082171756084c5d28219177208545d187071b2100060148b9b003600ac58190f70002028420b8bb5086a)) (q (ReplayFast.packedGroup 6 0x38b47fe828905060ddc2548ba51ba63e5423388ff006606ac621868b0d1214543bb4295881621ac32e8fdf0c5e134c14a8bad101605ec8618cd919aa1a4c65f82851991202e32e8ffd0066056c0b487188fc339f452c8aa9001a01845d1452191d214823c7c3771f29148631b879b0f3a148444588a11002428c7f188228a4320642908bb48ed7195c4d6849d053d1d965f082af158a3372205c4ab0eca1dac2f885f304ba1e3c2c38a4108151e3e22d90db06ea28d404587b31f291dae3b284ab0ed30dd412e876908b6350c240429586ea195c86c80e106ee348c14a858a8ed3116c050847f19321a2c344877688fb26b443e42958cae0a4c14a841d8b021072116c37708b63f7c691822d011611fc34586890e56094c2888776845b0204116860d0e5611f43d7476591061cd62c990968e571a2c344860a8e4f146425290448e43108c2f147118a362cd2377c5130c6640741a784828dd319d458946e58c5e162a247c65708a618cc15080d3091d08b632b822b045a1b92331c111175d17de33b845d04c62c541a78347067a006481d854112cd15462898fb28a9f177c69544e188d21382290c2c5178911962328fbe88af1a4c66443bb80c20d7a16cc00b131d0ab60d58018829b055c06ace4902f1002e06a8637029a1a84493800b055a0b044c483bb0cee11546cf82d919f61eaa1ddc98505821a8431b8af90b8a16fc4bd8f2914b90b662de8c6311b90ab606a88108017249c0a686a101aa002c2fb8989095a0ab44bf825b05ae12ac322863705b226141dd87210f361ef413e827b1d46387c34b80d3036a262c28c85df1ba60ddc54e9020877706dc82b8c910b8a25ea16cc2c10c6e115c0838af91d661cac3ce87650a9e3cca005c9270c8a053406a89870f361e64394871f05b20b5c12d8a71058234ac13d8eb3169e040c083898900160ab6666897e801706240e681b5083e19141db81b70b8a16fc0ea8a1b0e2215c415683bb14ae002a244c2c71db50b664c3879b10260b5c69585df206e20343948bd50fc23acc5a781cf1db6040c0e6881505b21b9c405444b88ae154215cc6750f0d053606a890f217a053449382b912aa2624408816d08950ae685e89870f361e643948d9f057220440838984829b07240a6444b84b6191417b8ab7155630b456787270dde1cd42c6841f09121e3c08387290a422d3c3b58f051955053648782e11ea5035606a814d089612ac49385131426198a225c6a10a260dcc493898904b6261c3cc871f0c7e0b5c13d81b51a56177c3cd87750c6e263429b85e10dd2262c2df8fa5034226b4136414d8392035449382d71a56177c12d8ad501a629c428c89870f36134c4c4844b0d16143c28a8a211ba6372c2da814c8897134c16b8d2b04b62b540698a710a32261c3cd86a108960dcc0a6c6450c6e263429b85e10dd2262c229814d0951112e51086770895198e10f898288971d5435087870d1a175422581b711b2236a06ac92701aa25543b486629443261428d89828ed312ac2898a131739198e12d85131b321c643cd81690e523f9c51040d5924e243c4aa897f023e072412d86451b3229c45d3871915aa1e6c20f814501de087c06a87290cc61da45104dc180ce145409b4da78cee38326cfc2d71b363ba470f85190572040c6934af9820e140457c4d9d91c211fa6c8d0771fc935ae16b825b0c7e2e9c6cc8e190f361e643d28a71028a1ca438f8739083e2d3c13d8f65013a0a622fbc4bd10190b6616c85f7101925f6325877f1da21c843de851904f609f434b81b501a6177c5d645f78a0a14044be45f58bea17dc045490f859a0b5c4874d5b98fa2dcc07a8cc89a9320d421b419d833a078268fc0371b2d33ee52e8cfa9a3b171c5784d1588b63efa67fc0cd1d0a006267dc8110a0e25ea675c48317de118422f81ab034a0062586cdd514f12c2e0aa80ea82ef020c0438176840704ec01a82028bd3144c520847f08c2310a1ecc5e9161a0f641f48b0a9887310c09c48f7890623dc5e74ce3834a365a670ccd10d4d337e733907499a305747ad48e18c663eba363c643095e1b1a46ec5c72175202e28285031015236647088d903d62372666c5051021329e142906880ab015427a4c91948e237a522ca450c322bc2534c5dd14d1321e12e85e28e7f1cfc6f642d989fa0b622a8c6e90aa2339a443c5dd00ce08323b2c25b0c8a1d922d4c58d110d0ece1d985a8990335ec6b584d9194d0f2e23483cb003131ee3a0863488fb0d5423e4c658b9e318a629c5cb0c1d310e601813a9873019c5ee824b04a6145453781391c06111403983c1077e10cc0098c02986706fc7ea4b09a05a039a2f4c5e91611308e0d685db1699307e3508364982b1a8452e4bef97de09b2609c26d0c662c52607c26d0c6611fa606c6a1146529b6536830c98030bfc3464bff8baa239213bcb3104ee2dca068c2a901a128c62858a3097ef13541e64bef8c66120a5eec0670bba083a35ac4af0d6a14145ee45578b8a14d42ab4be79b462c52574c5bf15d12f8e1fa862f13f52f762578c5491870afc16087ee9113222445f858f1185061e01b818697ab0afc16087e097a716d42dd823320f92f3e28984848eef18243058909010202242288ec08b532e1c3bb85a8979b20cc28d882e93ef0d841ae85d9193d13a6274842b13ed270631c863b1381) (ReplayFast.packedGroup 6 0x13c12e8125091e027c02184c1095606641da836d07a2002431a847508ee33ac116860d0bbe435c14a422d8cae013c12e848f076a23a41e880090c6a118431f823d1b522c24848829d03823fcc55a811d0266384c3d287390462102a092c04f013e010c260863f0956066412e865d0c5e14cc2a081251a4e142c2fb8e670906424419683470afe07ee3068ffd047a0684709879b0eea07ec70987a50e721e6c3ba822d0aba2bc415e896e845b3d9454741fb8cf2157477a4125809e027c02184c1095606642c0825d013e195c32e836d05420a7c31f8e130f32097430685df045a195c22b404383320974027809f0cae0dbc21e848f024a19d44ac85eb20be0ed43068c3303820d1c18a81fb0085049632b804f04ba066404f836f087a123c31f865d04920db41e880090c6a114c2368d97037e30cc15085df161201fc02283ad08f2399c069865d05a63ff483a88ab114e0b547d481a50ec60494357446d869e0eb40178ffc887b0974027809f0cae19742c086a706da0a843458689053e184a0ccc25d009e027c32b8449088e06642f585ff0bf610f4236848d091f19dc22e8634891b0f44004863508ea1a32236c04f013e10f4260863f095606642ef844904ba195c2bf8bc70e8a08b4709879908af1234455443d809e027c0cc863f0bbe0e645e783d5a1860b4a0ccc09f073e027c027865704fe07040cc81bf03a209741b483990b0208ac24280a11b521caa13fc58b0c5e09fa1d0c7e509ad0b5616a88ab1e5a146c24887be85ab18dc452882f139e266c08384de85a730b443a42938c5e1d3c554427f873e0e6424042319eca3c3a115cd9720750666223844f011501d61188706809f027c1b6804f0cba01d416a82b7099a0664297815904fe32fc1498c7901de30fa0ccc65d05aa0adc03a804f0a32149c33b858908a60b4a03ac04f05aa28fc12e86570dc60a82027c09f06da197416a84cd009e01d40e081bf0b02435c12e860d03322564550826c8333195c04f825d03a218341b480430bae182434482530cba02840228019149e0eb410e83d51ffa3d44206404384ae010c52840758cba0b5415b822b0bbe15f40cc82948087003c006804300ea0eb214ac09f06d2097431f86571f2a0a5431a422b8cae097402782d50cba162c306829f212208ac73e8a5901422aa214fc25d053e36a406e80a11a450a7e0738743077a3ff203aca7904d9013e04f865708920974027854112b217ac82f83b51866293c0508dae809f027c227844905aa013c14f81c10116435c12e8075050609aa03ac6571d3e027c1b4825d03a218d40df81c105aa01d46d2829d018e11b400c84f50142095c39540758cae097404f81d10c6a3a7c1b481bf03820b5431f865d056e0a2470987990f4a1d6c39c83a1014201d4527816702d24024438848b12d10e8647482570e560e8427a810f1036102e57883b70d5d0e8613683bd08d90a7e027825d013e197416a84cd056e195c2c585df07421fe431a865d05aa0adc0cc82d50c7e197415b82959c261e643ad848f045b0a54438404f8cae102c2c0825d009e08b414f440b8b0215f416a863f0cba0adc709809f0892113c2a18ea50c5218bc12e83a108160a1421e808502ae057438384f908ae148448f87e10a2d14862eb872b041608246688eae88af265c3cd863714b223a4395877f19a2107221ec65d056e13340bf856c883b1a44357440b813e0e641d082d50892113c2a18ea50c5e097432b82a101a6399c27c8997081602140aa80dd1a4602843cc875b0f3618dc47482570efe1cac09a852110022f24438440b8cba133415b80e70116084472181e504960b961578be1087a34d216ac36f013d0b4e541875f10e108b612e828504d5027e1168f550cba134404f82d30bbe3394520869285a708b47aa865d09a2027c12e865705a607040df82d51ece020c21185890c1a365c050825685ab195c67e87f9190d0b4e2c5840b0c5e1a2423f409f813e08b416986570be2321a169c6770a4e0b5204fc22d013e146420e8a8310d5027e435822d083a261c3d28739013e1cac11e8f64813f08b416a865d0992107404f81c108ae0b4c041808717f201341728765088a183453788e28ecb0d6c3b284231ed604ea16ac65d0992107433b869315fd0b4e1168657190d027e435865d045a132420e86570ae2162c41a8cfd0c5e18a42a184f1190e1eec3498bf91b0a38e46858d7f1726335404f82d505a62ea23b4c52f02be13da39ac62f0a4e14bc0b1815f19fe4192393c5130d4f18bc23f46939442161e2c988b2883b1cd444084af10fd102e4d6858b0c52150c2f187bb0112020c76e422d845a177c205886b052b0b34695422d852a0dd412e845b045a107414185810f1e375a20ec86b052a0dd43b4840b130e1e9439c825d08b63f7c24e854521220b2420e90c305ee0b143e9441d8a2609b42418cd1006e1a9c1af81b31ede24b45af422d852a0dd4116845b081610741bb858121be3e542d3847d8f66013220ecadb0b1108b622d8657135a11f43b5829f21b60384116429588160a542c38657093e097428c8e39059210722c3c25d0cae1c9a20ec37506ee107214ac40b052a161c2f885df04ba0dd469582c921223e542508a34852b102c32e82950d26115e32e84d302f6430c65f8cd919aa0a0c22b4693837e0dd412e865709a6))) (q (q (ReplayFast.packedGroup 6 0xddc1708bc10c6a119c53c44018cba002c02e86c719660cb4200863f13e215fa363c5050fa515fe5228c55109a170c45444018086200c43041f590b21a5a0cdc00b1f0232cc2e980430c6e1a8420081f50336248c2bf88db13023c6c12d82d7039e2aec3b386ea83eb40e4005419b8336010c00585d30d421004659865d00ba07d440585df0d8e203616b8d2a8d8f24a446385c30d8d202e69086088803002c81c840100163e0465980431e361a8431b857f10ba228442582d7039e096c3b38abb09f628ca2f2c5050ff5132623481130bc9100625c81f50d42002c7c08cb3006e19742e980430afe06a420086b10d4213243fc868d0d560ff42c1860888033cdc84981c283eb002c659865d00ba174c0fa8251206e0c842f9840112c6082a0fac00b0d423e040d08cb3065a197402e85d3008607d4401c00b0caa3e0465980370cba017429c81a90f52293c76988b70c8a1fcc57885c310a11fce16082bf0f8907d631b8867108a1f1c2e182bf039e2c9c0fa885f18c6216a005c00b11651f86429821311791c760e78ac88d8f18dc49188c7124a1fcc28286c70e39002e021865d0b26002a3e4c65d00151efe02188628f530dd481246e38ac61b8a3c5c8f109fa23f21a1c343214d1dde02f840c8e9f00cc09d46b18a720c6c795469b8f92041c43945db8d36239c2e088d6875b174c38283490a7a1d3a16ec353214d09e64d28503137109062ed8ffa8327176c12040cb8efe428c7bd40c387420022021c04304f2030c6f0834d0c5e120c82c899f035a13ec4fa848109562c5432e83ad0f15030e02180c31a6606b4065853b0cea064c6999073200d030e065804304f2197482c8453075a174c3bb81b1035a06a43b5801505ba13343df87330186399c146907501ba1a1458485630f5201dc35881328187174c3f08803018601dc03680830521200e5fc86b10521030e01480c30ad91f862e9876b002a111c1c046c383ba089c6ee42dd8086174c13c8777036206a43b580150cba032c82c83ad0d86196423380e1019a1efc4b3810d05ba0e7c7cf47bf808609e43bb81ad0cba416422983ad0f1f06643c5c41d0ec51dde60480428ed72d5c3da85668ecb17b45f541998332226a3b1cf7f15c90b7616e8089038a327216ec7630c1a1d0c16e4763a0321b541504707a20a1822229c4bd11350b7652c8d11054108960b28f9e819719740218279075a1b0c2e98a4d202a195c7c08539065a0d4419f839d207236e40d48a4f132e0b741b784cd056e1fe453a8453019602e434482250bbe1c1a112c5d3044a293216ec6570cba010c13c83ad0d8614e42e98a4d06a23e040d48a4f067e36e41ce90150a2e0b741b784cd056e05ec3fc8a75018e15b216ec36d0ba629343b688e504920b745e0475f8d021f941b24707930e33943cd8cdb13690eb6382853d0c5e0d244fa84490d7634e436185d31b7206c40d690590e9e01dc39a83ad0f1631446f88707022203323a7c4090b2a238c5f6473580d23d3c81f4707893a1332371c4770c6909e613c849111051b7e0ae86d48d5f3abc10546a788021832349c6a105920bec78f8d2a8bef408c3e745a99d3a18222c8c5951d9210222bfce3b1006307a2aeca610a9f40dc190873b05691486503852e89bf1134222808a8923164445a42798cba010c2e9865719663e0429c803704f213447aa84911a1e3cac0df8bb70ff208aa248c04319663e0424682790cba010c82c8cb31f0200dc29c865700ba0d4c1a184c9095a3cac80e81bf176e293c3fc907102f615b213cc65d008641646598f81006e14e42e9837704f22c6c687845b17ca0f3481d868117821ecc31e845100921f9430481bf1fd509e61bb905919663e041a984d3039212445e087f90f6609e2248c5390325123601b86aa88f312f425b89b088eb0afc46a446d9c0a402a22bc017002206ca21ec58d0b8a2252205c5071329010e02183d59f6222ca16acf0d13b10b4e28189b6853f3bdc44a410f82e6143c0878134853b079c2c68afa852b280c2d48a031109010e82c804284931a847039093011508b6703830e8333140c448412580fe3e6204fc5cb0bd61822027c1750269010e021825d009e027c0928657033218bc1cc81fa8333123c0cc412580860974027809f0cae0494247852708b613040dd41258086013c04f862f03f60d1c09241fb8902120c260850b0a4d049604f8043024a06661b78526824b0974027809f065a010c2a085430a8a14cc32e850b148217dc7d98735095618fc2f881fa8087027c092804304ba013c1cc8199014229641248485179e1cac2ef822c8493027c1cf81248333013c04f81250732066422f84610c5e006461985df073e2f3c1164199873e1202092c125013e013c0cc80428463028467141998cba1ecc0cc846d008a0eb20ccc2c9033212ac23a8ceb14b205862a7860c824b058404f804f04ba010c0928657069e0e6c0dd846108f2365c61985f30bbe36dc36f8135045b18fc1ea41bb8c6a1a1423f4161813e013c02182c90c5e06641b681608333120424184ab0d161a242a7860882c3010c12e804f013e0d3c3d981610c1a17cc5028e7d155105867b68f6f02c22aa2092c65708ba349c3a2850b091e120c0ae8541068e407c6d640438cae013c12e8125091e027c021851102120d1c6758df1037636bc4ac40438cae) (ReplayFast.packedGroup 6 0x18a429e8c0d080108b616989a2821f102c41340cb8bf23b1c042822c80a7043c029800b019612ac11b83d4875b21dc2c688788197043c029863f001613c46f0834d0c5e145c1d6848309f61074065451789e2002c0878de10c52014c31f86a10a2e303427d87f30195149615f82c10fd5145e2ea84490b5204221d6c449075907ce0f987eb0586201a0f9c2c5058e2352065cae503e6032c7bc41f38f9617043ec410f821e10740218053001607cc14e8517075a206c7bf885d10e9145e021810f00a6216420e863f001618dc224881b1efe1dfc3de8697116a178445b41f3821e1074029800b03e614941d6881b00a6010c57285db1032145a1d6c3ad06b21aea292c10f001611243c745178c6e1abc42c8867157a21120f9c10f083a010c31f85170dd607ca28bc10f083a002c224881b11d22b921acc0330e69043e22986a100a613c42e9810f0c1210c475f410f8016111c21a810f09e2174c02986a10086422c2f885a111ca145c3b6881b0c6e1a4c11686dd065a138c1d285251136408c1ac452588c6149427c83a71b8d08b6350817904591b764cf8c690362099c29e87b51d4a208a2d0c5d30c52245c634833f01ae16822f8c5d3169a06c40d48f910ed5168631486770ff231a41e983a50ebd13c602983d483df005c0088a50821f1a8400585d5089218242ef880d1005014e021800b00a6043c289865d03de12ac38e84f108fe21ac47044f1979e2b042f4446f8cba010c15543e185560ce65f382e584d608d61a7833d204907be31f81ef0016043c80a88e9049208d45784249857e214211ac8030c8a384c3cd87290f32367c5a789dd039e21420f7c10f0f7e002a087c10f1022002a0f4c92f0a0624ca087c2490016043c2248198821f092408782930cfa34ac4c3879b0f4a1ca439c81ef0086214448c821312e5043e005836d0cba010c00580530b42092443884cd10d6265c08784fb1c0e022c29782110be618342788339046a1b744cb84fb06d23a7c1cc8dbd1b0635745f082e5025e0f840f4846f111513c674f84f08b43010c029886b0d42092427d800b0cba175461386ed0be2381c0b988e506de13343fc80450b423ada124c2491082002c7bf885f0fc1092642080530016010c43586e50ba60db46598f8104920cfc5608173102740346dc46e590a20afc40944f189e21894372487186de002a437c6a104921a4c0b9830e90272104474881290d7020403f808302ea0ba436e43ab857a0afc46241f395e207cc1d5485d8c6e1eac6cd863f10b242d476186969083210442e885f857a0afc423485d801634e43f088510b86171c4f148418baa014c00580430d42309c37685f11b6a210479a83691f29210631682690af2169a2f2c7fb0a0e24ba2bfc5e51265014e029800b0afe20743dfc347021228c46f8457f80a6206c029857f001611243df84ab0dd51f3e2ef82931a551bae33e8a9510321baa3dfc7bf00151bae02185e50dd515fe00580530afe1f3c40ecef7112115fe029857f10351d8e2828503103915fe35085d518c63b4a029c841083a014c42080430afe002c69c9015177a1d8a420c0530016405469c8f8119660d4419f836d079e174c3b6824903520dbc812876b0cba011441184cd056e145c3fc88e4904710ec089903109f107ce40c81f315c920666cc87a50e722e9c7618fac83e707cc46585bf119907ce2e185c7129d014e02980430cba0aac0f947e190222b921d5c3ab11a625da37dc1cf108d0a4e021885883e7014c02180d585c205ec40182d7218632da029c7f300a6035408d81f30c8a2bc425586370f56096c16b8d9f1d9e25f45e641f380a6035408d87f30c8a2bc425e882482373c0c42040d580861f1a029c2c101aa014c00588190f9e23a440186450d42010c31b877f15e21ef425581f3077a099c52086fb061e37a428483d1001212ac520811b05263c1c3c8c4b7114d1bee16486970bbe1834395844f12a6121206ac0530d420c2c188815700860352029c00b10321f3c401805303e723a43f0800a80a708f40d088e90c6e1eac3c886fb00a6367c57c88fc80a718dc02981f3039e225a40cc2c110061a84005881311d2309c2ef88111019205612f826c9027200c322800b15e220461b78bbc9007010c43047e184da18cc1b4863f204a2bc41a78f208f9f1a842ea84490dda309c3db8511068e042412a85f11fe2104400880688f9b010c42d41058e560414309873b06211efe38e86c78d8e226a38ec10914be37c2375c04310b9002e005888289230b1c3eb400b80161242357c8c110ca215438e8878819718dc70980cb0f35082635782088d4f144c6898c0f1af211fa005c00b1105161e2ee87b68017002c81c85868d2302a410545f783fe1a9a1f6c0a91d5d0d6642687cf07da223216ec4d7061d002e2fb82dd0016174c68780430afe0de42f888e30846183216ec4bf0d4217dc0058cb306b2174c687853905ba3e040d490250f82365c791826b0d261a8465985d30a72002478386350b06202a2fbc4bf0b261efc6cc8e0b0fc11006155873283371764631400b801640e40cd800b0cba010c200857f09591006005819b0802197402e85710f9a1a44021886f1ad62172200c19b0016010c32e857f095a010c005819b0afe32cc196865d00ba100433e86910bed15fe7c081a9196600dc29c86550f52)) (q (ReplayFast.packedGroup 6 0x54043837890fb1bdc28e4583906a3c9c2c187e5146d21de43b8b5490f30ff41ad48779a0a0e246834823904632f210dc21b04462d72439c3f11d4921c67da8360882310441e8486f9aee2e541c48c211b0d217e1c487bb1b0d2176040808502f11bde71686f6909b00dc1374819903221341ca838716c521365b583891a8d21064e9851b13c10a2e1a0828a896b12d44e84839877209ba419c3b9150e09b43198480904f073c479482581123b92411c389197120666a68b67071e351227bc4ff0a0e20ca10fc45d043e0c7427b48138fa6140445548118786407209eca41027a28c2406c957066e2572403d073080d1e363fd850112811bae3c686ea900726ec28189a68d5319843ce86a888971d5422547cd860209aa392c45b0e490cbe29b8a9b065e32823c4c1fd081119064db84fd13b109d6689827517dd170628188e68287050c77d43db834a403a162c3431b721e22145c3db04d5087e22e896d1a4d01ae0358949043e01ac1458645001619843d2873915123ab441e428b80d625ca10fc21f097a01ac40189ba80d71f3410f840b101a087c25f87cd0956002c0358919100e0a2c3fd89270bca24bc16285c10c81201e25b893a80d7203410f84bf096e1f34005891900d625143fd8927100e16fc16284fb0c832ec432087f786de251a035c4bf096e12ac3fb892500d6141c280892b14be24e2035c2c500d616fc39e480d843e1f34401840a900f251449d89270b7e0dbc6a58fd3128d200e10f84ab0cba200a3f8c82f0a0227123e6c21f097a201c3e6895d097a2094162816d00160b4438547cd843e002c3f8821f097e12dc4038645001625944aa86ad1df2255c2e087cc900f201c00587f1043d201e32e821f0956200c4ad8ff5097a002c579836f12bd200e2898d9c8fe3191433087990e3e0af412d82cb04fa03dc385421f843e22da3f6c5c5134d1fae37d8186843f087c43047e98a723c1a3f0c0d910991f2e1dc8ffc8df72f9c1a285aa8d5f01340168fa0843f1974155821f001605ec8618cc2843f1f2c32e805d0cba0aac3e583390bb61f3c78d800b1a9e3464266836f0df6087c35747cf8ba619741558b4c830f09bc0c38be68f971f2c32e82ab00160b8448d8d408f9b1b945d847cb80161974322865f0f361dd465081a11ff91efe15f88ce8f1f2a04136417d82fa17f2197c1a1065a0cba127cc57172a03ec66b41a7849e069a3c6c2c505861f72324c83902da25ba1edc63307b50a5614a8888891719242454789868627ca3b5ccf71ead1d8e2a28c328ebf057408c474d8a26303a1e1c50d07851cd600a8966868714f41a147338c6e2702354c6390d5107de23181f68b47003c2d140038296000a23cc479138516ae399826e865f221c2d5832e8def3e4407446f5857e0b043f646eb8fe20b1c46246e58582201236ec2bd057e235a21ec2bd0582202210bcfc71ba506e6319843c834731f46338c7318d62cc410b818503461bdc0dc4619814223aa2f8c91b0b8e41aa2d4c2cd122511be609823504d9116633b84631f7d113e0d08f0b0abd10f63c683db9d0a40921eac2d70c990eb641e8507134d0db615f82c10fd10cf60d4881484ff12dc4c8421f8bc22e9a104c4590a361d320e8c6191265035606a87cb09fe1f4206ac5070a02223a065c2c115f101ae25b893c8017002c021865d00a6087c0358513067233ac1a7833d201e069480283a506420aaa035c05300d61b94005805300d6113c22380cb00d61b74029409189822862035c21f00a6002c021865d00d60c841f0805300d60c84021865d05560352035c21f00a6002c0358513073233aa035c0530016113c224821f0bae010c104824b0c06181c1b781d105260284035809104fe0e7c405862509010a4e319862717d226b2104c44f0892175c104907714fa0284035820f034a30f413f86550e5608dc311827e846f0e7c2c58d211fb9087e11b800b043e014c2248c7106960cec19080430cba11ba11bc05305260f5419085f1075a0af41b68199053a08da1eac29300a6002c223843d206e0f6c04781ad07a910f6149819900a617c414e83ad057a08dc1b6c43d1126170445e429380160db410f805305260c8437581ab008619742d4837508df0aac80d429380a6087c2eb800b089e0a4c128855d102221ba149c00b043e1bac149804305c2204402981ab0cba11bc80d8d3d06ea1332375c0530016010c32e8fd104be10cc1b4806120491866257893a843f002c10f844f00a6094c04180810c1a17e419088110f9d087e029800b043e186422386e586421b762f883d48c33002c1b6821e8be3010c32e85db8556308a2d4c0430cba0aac5de84cd0b51087e2ed8043114e087c43045db80a6010c32e85db2072308c06582aa8bb721c41ea40cb819640da2d4c04305261bd223ac2bd08e916861cd84a88b2b0c2c18681731c0d13c62e984490d760d2438286ed1e9e14f42ca410f8ec6043a11bc04315e218643228641126a1f3476b894c80a7002c02984f1046e145e6f0834d0f1108de27880530ba6010c005865d046e0b4c7c6902703521dac22980150e660aac3b6806d1006145c2ef880c8a2f1a842e982d31f1a409c0d4876b002a1ccc304860b088e093455a88131c0d102e25e89328803394c4ed42d38c62097c13086c0846f13c4029800b0086197428a86bb0e0a) (q (ReplayFast.packedGroup 6 0xabc187885d0a123a4426d8612855f134c7368e91192e1caa112c01506c100ae154826d0c66098412f822509a60904015830710ba37a4826818b04ea0cb44ce847b014e0dcc0ed821f014e0eca13ad10d090500ae154822509a60904350802a848310fc13a402b84da18b411282a909a6090423d830f04be0abc14a878716a200aa157c241061e02b4154822509a60a8c136825f11522eac23d82af006a18b4346832d0c621e1c1b98e01043e3f7c2fd83b38766002c45c424185520894269826d0c66120c1518241061d0abe3d4826c84831a2c309872b1d061e7a112c26d04be098415482a3015a08940e486710f2a21746f485091d2205642fe824103b60aba3cac2a904da098411281c90e83384417e870d9cda15b2338c1c906b619c4350830f0a120cc45be86f7989e03c4642467186b60bf4198903c844b0a8c056826d0c4e09843198a4108fe1a24112830f0a123a440ac8f9e844b189c3198e6d044a3a4225ac65506ea348c21c42af97b22142015ce01005621420d1c4bf117102b615781a300960134016800d02ea02b40148ba3061d0a2e1458be6885f32245458b3087d30d141ad84990e9a347c23f431990f20c641c3838917290c665c6838f1b0d0abe0d186a10632134415482af0df63e2a157c2af03460c6426884cb068a0aa4137828b04d63edc31690a4826b144c09a86a114ba0d0453790110366403a18cc0d106310d16289851506b50c6615786a103460c6402e83450e9a202c23f43458346017415786a1095a0d6c3fc879486330abc0d185130a2a01741ad42af855e068c26882a917ce132a157d059068a1a840d180d1055e2f9c25687f90d1a017416c88190baa0c62157c1a3068a034402e86a105460fa45e784ad0ff21e1c22b82d90fc21eec793837910f21d04217838f05f60aba1f4c2a303460d14068805d0d42304c25687f90d1a175416c826d07d212b444043e98baa30843d785fb01020a4a1a2c1a30a26132c0d1834501a201721a2c3450aba0fa434586a108ae1bda1a2c0d107d2068c28987030a2a143c342868b0d42099c1a286f711120c9451a43e98ce2414c0d185130e061454287885f111210c4435845111010d1614a886f09690c6643587ae8347068c18c82a9068a1344419434586320aa4268870d114a00dc35081a3068a11fc315845f14ba28cc1af4345863222940d1870d0d420aa4151868b0a220fa41a286f687d30fa46ea8fb701d240dc1908427031615b21d9c60d0056177c424884f10a60ecc42b48a583460c6415484d115da229423f48a9918221f2452c70d0d421a2c18d86f68e1b0c6435082a903461344603870d0909222634586a10e5618241268e831495217e29384d1144212d46ba8cf5158a2e4a422c5eb0b4a36444ac480b8c56117c01b8a5d06bd1fbe79180091d16392c75747e3858e1cf23f0cd7710be2e5218cc83906311f762e585eb1a911d06793860c863309bc0d186a10a9e13441f487f914ba157418c80371f6e0d1480d43198346153c26883188e1b1a2c37bc7bb0b073c9c304454f910a2cb21f4c3e9173912d65ce8a210a4e3632207c81905b10fa67aa84b48633368c24043018a22103a14bcb7d161e0fa45c641a3834607be35083b9009a414c040807f04aa02ac57341a383461a841b981ef06021caa0f7c1ef10fe068c69990530d42172c12882970c12027c5524297902a3d0425684cf0ded07be0d186a106e6172c0f7872b0c2617ac61041ef83461a84128824d052e0a8c15482671c8e07bc72385cb0c1212b42678a9f20921bda14bc1a3052e0c062f58aa4852f068c2e58aa10e1a16da0f1cd2d03c507be2c18aa483c71d042db41a383c6068c01680a7102a414c3508839009a0aa4136807f04aa02ac26784ad06020784187812317b20b243f787dd0fc6014c322865f15a619320d1c29703c621fc26784ad0ff21a8440581a30ba60d94444856e83471a840f1905310fe202c25684cf05b222940f1887f099e12b43fc86a103460d6c2ea8c2a83470a5c46282fd0d42078c829881510fe22a4460880b03c2133c25687f903de17ec552868d063215c42a7815517b2068c3f08844918b078c137480b83c6414c40a829711522304181880b0ba62d32460c85d038522a60478c93206d229630985d506b622061988878852f078c43f84cf095a0a5c3509053102a21f4516888110160c3c653856c9017078c43f90530d420954405488183c6174c7c08fd90add202e25684cf05b21bdc440835b06361754793880a910320d443c83310baa1024304910300d121e66bb8d6d072a2df237bc7f90c06247c43c81ef88460dfc4d681ee852f1bdc14b487f855242a4596487d9e8229fc187454f90fe0c620f1c3b910fa078c2a782670606220443e81e30996034425686a10ff2153c452826703df1eec211837f196607ba452c03710e22226519831907fa3a0a2a7c87d03c6153c2e9826b04be06cc00888888a9f153c0f186a10c1222947938aa5063632ca452c26b04be440c0d9454f90fa132c06886a1063202140ab830b0c0612b43fc826b04ba0a4c61041e390fa1a841288321034a06ac2a782a9099e12b43fc81e30f0d22266f4837883c728bc42e81e315ed2216313826a9103307c30681ef1e4d0ba675382e9041621fe2018e8290fb21f415484ad099e41642b680e901d6) (ReplayFast.packedGroup 6 0x1e1c1b98f8900a60c3c60184951d3e1d12029c2fd027621ac5604039805600e415480ad09a600ee22d8b14807300ac15482a3015a387401c81c906320b6201cc7af00560a8c435402b80560bec01c8ee3001100e60158305015a01bc01c803b00a60b142ec8357067a0984183405380de00ac18282a900a6046c2ee87b709a5046e015806f00720c1408d803714ba21c208dc05300de0aa426981b904d9014e015806f007200ec190803900de02b40298037193221c2029c03904da02b415186330c4e0aa416c825f0c6201bc64c802b023600ec17d83030392063474882cf0baa014a0c6c06f015a326415481c9007209b415186330c4e0c6c015811b031a0b6401d8d25135a09b412f86310c4e18cc17d830305520a8c2ea8171218e014a08dc3f921b900ee1ff876e807301bc015830500720d0c0cd89f520fe429c7a785391be228ac20440398056094401c806f00560c14154838c80730aa41518397015a00e450c8457077a00ac1518f4f00de0c0c15481a304ee0b3c50090ab0baa180c515843703923b4c091811b007509de01580ad06060aa450c8229839215b201cc06f00560bec15482a3015a286413688150c66098416c8f43055e108c1148039096a2e7c14a81c912f108a62028403142d068e1f983f1142d02f651481ad0c624212037c1a300de02f401582a90452159450b847b09a508a660480bc80df02f40d1802b060a02b40378267036206a413b849b21be28dc2b0820194562fec30440bd834600ac182822906b611ec34680bd04023eda05ec02b060a068c114835b04da189c056849d093218c4151830310fa11ec15481710b160a5407a4003817a000a07ac0f505fd08a6015825100560a8c0378f3704ce02b40d182b3077a115c24d8493093a125486f8ddf060a08a45fd854b0b961822114c2fb060a0c0c82f8377146a3a7c703860902ce1a2c347406f80560944037418d84522fa2037c2b3034600ac12a806f015a124c16e8a5705520c14269826d0072120c318825f1e864094345818d06e23afa16ec02b05f602b41bb8b65007212d2159c02b123e180c44441a380560c1405681a305660b741748267036206a42b2830784ee14ac30442e99812068a16ec2b3034600ac056891f0d16409c13381b1035209dc6e2403b8fb6002c01d42b3871602b40d1899f04ce06a40d8827700560c142e98c690c1214f45fd41a38056068c1d982511f6d068e01582fb06060aa415180ad04da18cc313863104be0b64183835b142629043458a631b960f740d1805384a23d0c5e982b305ba0e5402982e91ac10b7615982dd19ad0f7605a8952860f0b6418382ae87670e2c15182a9072f0abc16c438b80560c1e05a87ae85d30b5c434403b8fe60eca015c2a900561bfc123803b05fa04860048099875e001a01dc675001636cc364870f02421f6a015c03b00560aa405682e9013206c40d481ad192a1afc42e84d3183e137c1fe84db02aa374c85342738636379a04cc2e9060e0bf401d802b05520a8c05684870baa184c4728a5d10ba37a422683fd07e2134c0e48e4709b637447018dd305b2026414a884500160e5c1c786f681332e5469b8d671a1a36046c68c8d195e026420d827285d300ec0158267015a0ba42ec82c508ce0e2a1cbcb211146033c3ed438b8d420e2c18742e985d238421c9c4d917110e461fd820b0b663a0207ac0f515310bfe5998b4b164503d607d80f518150ba617f803b05520ba41c6ca5d09a50ba601582ff0076099c05682e908ce0ef42ee838b8c26182c226844504720f74789808a85d30aa401d80ad1932072438642b3967a2d6c1598b72855f0abc18c839707160e445bd42758a7617344d74071871a2c1201dc02b05520a8c1c9807104ea37a40c58c1f1bd2062c42e81c909a60c8401d4275855201c426981c9072609d42178295049d0b7607d8c5684eb0aa403884d303921fe40158267015a09d40d881a904ef14e421f4275855201c426981c90ff20e4c01582a30d4209d418781a5064240dc2eb87870be60ba213ac3bd0392134c3a0407180e237a40c58c1f04ea00ac0388de903160c1c1c980ad06423ee43458ebe84eb00ac0388de9031602b4133832108b637a417e83751f2a1fa40c583071f6e09d2038c02b015a099c13b81ad036201c416e87e9072610be3508f7685bb1a0416e4277872600ac0568277085e1a842eb8bf2885f3ee434582978d122fca13bc0ad072600ac13382a30caa09dc6ea8fb7093200dc53c84590fdd09de056845b0546120c3458689061e392c31e403b86b6391c17e83bd08ae165c28483cf05b210bc43b8277007603c41f1885a84ef0a5c13b885a87270aa41c981c909a600ac151852303621aac4fa452386b6119414a83311aed11962a08844887f148c2328018872702b40158267070a0e4c2e68d0f14ae2fec50743e387c6313462543b396021f6a1c9c2a3005602b413383850cea0e4c31183b30c3233ac34485d10e5618f430985af0d210ece2a38623077a3ee438a86890d161cac31e8613084e01fc072852d211d0e4e056802b05460e4c2e886a1217e296c31e861300fe43121c9cfb708ae3ee45188689217e296c1e68a9f03190e1633a85411e0d0abe18c82af071a0e145c842af97020e4c6b8402b8d420aa4015826d0372134c15182610c5a02b42ea88e518c6))))) (q (q (q (ReplayFast.packedGroup 6 0x51e8298ffc81a7097413640cb8196100c0a380230c6e1fcc0cd810f048a1eac0da858d03721fdc31b867f0d6e2b9431f82d71d9e034c56e41b9804618dc1b787d710ca2be46cf88ae836b18dc33f86b70f562b9431f88630faa2be416b908d115a3b3c6cf80d38a32034a0cdc0230cf213ec40d8ef51a960cb41b78bc3053d051e40e88590c7e107431b810f048a3b3c56e8ae50cfe1eac28c87390d6e1cbc0a3886101a712ac2ef825b04f609f40da857301a62eb40f3414790b218fc20e88611d66096c6cf827d0d3603dc804410f8c7e3ccc5d8879b046a3b6c5cb40cb821e066c120826d0c62096431988c30e6623b44cc87b10eb219fc39786b71f96032c10483ff05ae2d3c7598ed115ba09f418681cd020614642ef893109e60adc34581470b6e06e2120c19b021e23b446182410c722792120cf010f56032c6cf894a8337043c120826d07aa0b84155892105a6066a11ac8530b92224a087c4031ffa08d4087863f0766206c3f98bb1020f1a84083800a876723a41b6c6a1020d043e122810f103618fc3f98af11762163423c410f86da043c4e58ae4848b2e6c459423584da100c7fe80230c6608d431f8bef09021a2427d84ab048a10dc1b68e1307661e6a21bc4fb081f10dc57842458b7a1f045cd89cb17360b54122440384da1f3c1eac2d300450c7e5d8829d15c908264d983d5126d041e2a08959217e100a065c40f0196210c41b87ff1062208431c82d71d25032e7e580cb0c721eac38f8107127e08244a1410784b60b5c57c831f04f9032e065895113c2210430a82d7020e137226dc67518f512fe136841b0e2912f6289826d08360ace1de81118222310c01982b285db0bb408e44b5920a16fc48044ad8d1241921f8c3f1120d0d8e17683628937161480c447b94ae2fec2dc44378f2222e20a8d07302a110be44e8ce71159054688285b8823b377c50841118ad63e1205cc50f022202e2036c3db0031013e2898151085e310c036807f023a013a036c06d158210da1f7c89b097a0fba22cc9b90e7e2692222c9330e7e24ba21bc033182510be1de8b6482a3008c3b585130d4e13040a8441b8ed61bec3538f5704ce1b8a145c2ab05150d8e1b1826c8827191412d8ade88230b043e9440f881e20dc27f8820881f141c28089a0880b18c4554440383b62a7c40a43b3836e0eca1ffc93f15c21ffa1fcc3370aad0fce25b882e87bb06a41ee43f1896e23e21f7c8b31122226c7d8873e87c702d422843dd8f6a1b020f1c3bd03c50f662868bfe87a327d400543b7896e273a1d9c3b70fcd05460d481b11776365c1a68150872f137c306431f81b22722172c4c108b60b94240412982523044000422989a608a218bc9d7182e2d040788c5a84d31d7461241d58a7617342d58269063a0c7c3138bd2830f185c0c3413f9e320e2c6ca40bf827e02fc085831703a90e360b687e68717073408186e6833f067c41f43578b8a171c467433d8c72426a18cc5d508920c461a39060861f14642ef8be2861b254432689d281f303e408080f7165503e65a280f918bd0c2e1f183d901e21672101ca230b52080c35a8920860f295c29585b4860b31045b680fb19890bee5528c210c11095651082fa82f3295c0bc801704a90c0e08980cc85ff0cd448e8921123617c464d863f097e3c2217eccc5071e2d1217dcc47199603ec5ba419b899e066a174cd9f0f310b7616b85308567310c036807f023909fe0448e8684f309e42f0880284ef151c1f7814c84ab151c0b941ef8c7207ba126c2bd0f7d081e008801717ae293c33a83d083c316c40f0420385ae104a0f7c63b1572209c4df41b9903e23ea0d1c4f309f21a2c4398ec90ee1067e0b68974833712b469e418d9aaa2dcc1c78d66830f18e474d417986f62fec52b8089033d05d64118b4282e7172c51385b482cb12f413f414d878a27f209ac829058e23d208dc4b7133504163168039877209b2011c1ef004500ae103820f0ba2400a011d05900563a6401c802b00461a843c3825114c20ad40988af702e6416a056c26f0356406a011c039005602b4011811b00b9008e01c802b00461a84185831102ea2094023860b18621832011c02b04d600ac01c810508ae40940198023010e189c31983bd026a02b407283770236134c76640238d42381c0118594803f007c63a4135807200ac0c34105805609ba01cc02b0b4e00e2037c6850cee1a0c33a80091782104201cc02b015a046c01c802b0baa2ffc03786a10209032e42189e101962542037c039005609440378a5704de09ac7a78053081228ac1a1845680df094412686a1026a00ac056865506ee381c504826b00de18cc18684d3154e12a209acc15007300e401580ad023719445964039a0b200e2037c16509a63a4201cc02b007209ac318805318d200ac2074053909a40d201cc03904aa3a0c0bc80391d061a840158a6c80734164350802b06160534188402b80a600e401582a9015a01bc269862b162a0d0474286290c420aa402e813505fa0c0c00489f9087101be70e81c90ff1014e01c82a30cee19d46f88009104a392c22882fb15ad00e60158039007714545ff403980560aa402e8039060600ac01d83450406285a01dc0ad005600ec15484d300720a8c12a82d90f5e0aba01cc02b00720aa402e4039805600e41a2835b1baa02b41f482a30d42) (ReplayFast.packedGroup 6 0x34b44ac8d41123a17c45354203855602b20f3c51500c638d2083c51500c638c2047c54d05c2350417f85a8809f01542a6804f0b1a002c35083730a1e144c28a83b5053a227c44a8337053d013e350802300aa197408384ab011e144c2378a4102e611fc2f4804f0c561eb2047c1070406023c0d08a930b8a3b140f342038d42008c205836d15e5041e350802300aa041c19c851308de0dcc0d0863f0cbe1e6c3ba8ca102e61fb40d082670a26157c22781d3065a18ac22e8ceb097905ce35085d5068e32d2083c6a100aa080c04781a1020e0dcc28783b50c7e197c3cd8775046e05cc2e289930c72112c447423794d61162083c0550406023c0d0863f0cbe1e6c3ba87551942041c4dd42038a2a2ffc43586a3048d041e08389a683e7143c57183ca83cf197401182b706de079a0dac347179d05ce31f8444826b1a8463241319c7a0c3c35c405580aa197409a813100d63ec42a088450b9e15042f584490c1a3f0c4ac867508921834149816a80ab015415e827c80ab18fc33087a50e721e6438f879b0e5204c402a81e504fa05cc1688fad05ee18fc035859b036905ce31f86610f4a1ce442c82f702da1fea0b5caa11fa10156098841d0c7e19843d287390f321c7c3cd872900aa04c4035859b02e621841688fad05ee05ac0dac09d1b2a187c6fc41738c7e19843cd81311f823b6c468416b902603b202ac65d026201ac09a83c70b4a05cc22482e91bfa0cb41a5805518ca084c101816a80ab04d4098806b0b9e37f428683c7065a0ba431f86610f32366c485807f046e06dc09a813100d60ba454a8055178607cc0da4055826204d403583c70a1a153402a4237826201ac09a83c70a1a1534375857f00aa06d20b9c13100d604d41e385a502e6291c109823684fb04c443a4237826a0f0c1be4173826201ac09a817310c204c403581350c7e19843cc8d9b036e04c44234173878e16942e388b5078e14345e1832d1bfa2dbc03c800f001a05cc3178a7282d705ac654862f213d084e1e3850d0b9e118c5e88ad113f6057c109840d00be022c03e8ab28427173c2ff8ab309bd06de739830f1b8501562f88f9d00a904c60db800b026a008c33a858d0b26153435080cb04262e1452e8ed30c7e0a7418682371a3900162a085cf0a1a0d441e383c3155a001405881d9003204c42fa84430eed084e35082510dda1f220dbc1b7026a008c2248320836f09f4799879b0e5204d431c854d019606dc1099057091212d20dbc135019609f4799879b0e52084c0db87e68427428416482130f190db62ef8c2682d702c40b581d908d10d46032834b16dd09f6208827c85d30f1c2e7845d0d5a0d1c3a2906d02be1482164c8fd0a021f9a13ec6751e661e6c09a80cb17fe008c27d851108923b6c13e8dff0bbe2bcc20589331e661e6c3aa894108e6033c3fd427d826a032c33a8bff0a2223c447e863f1c7e1f9a0dcc45d02d70fd44fd85df1ffd04d62a688910b8a04d42c681b9082205aa0dcc1350372002c13e8fb0837304d42c6800b03720db411bc491061906e60118135103a171443086450cba103c1b78fb0826b04d411b81b9057a1b920dcc2190342171408784f70372179211bc1350b8a08640d0881b046d04d609a82c904a2175c10c81a50b8a068431f8ec519de14dc4f38321206e0fb42f98b60859309f42e2821903423b1482a883a84fb17ac81b4135826a08642e281a10c7e33bc29b83ad0dea1cf209ac6cd09f6172c350821903421714799873d1d8a1e6c3ba855f066e04d43e083b50a4904d61b68134846f043c31f86610f361dd42af83371001087e5358aa30ee508660cd88b301a6086415e808f0dca086644885c504321634047816b80d63bdc43a859b10c205ac3e9421982de206c28384ff0f8e1f440dcc64505d219820b7c5c50e7905ae31b8bb305a236ec0b5816f03723b3c10c841f0ead06d631b86a90c2e1de20c3c50b043d053600783da8263003426440cb8cee0f62053c547029902967ef8236811f032c0cd827d011e0294005802308de061c81b85eb053902962c6800b20a618dc40e90370bbe17ac3eb889510ca1714846408f84fa032c0529037011e08cc3c740a58196094435085d720a60294053860b0bbe2bcc49740a7a0a619d4350880f036a2bb422a8023014e1b3412885d71e661e843be879b0e8e18fc2e283510bbe17ac70784810982100429a857a814b094435085d70c16029c04781d70d9a177c2f685b11c1e3c7428c82c920a20294701826d0c6604c45a3435189f60144350860f086a0fac13683af0c6216d20c3c187001509f60cd88b2830f1a842eb80a70cea3fbc137869320a1043e0c38bb0820f140c19b90170e7d032e82980cb020e008c13e80cb076606640cd8023021e0afc1a843b38332066c42982bf021d0d46424884b0c7e1cfc1b788ee867f0cdc2af430d90a6163442a427d88de09f2065c30d0cba008c23780ca861b18fc0cd83ee853f261c3cd8755085e16344578ce7113d09f632e80ca84f719dc22e903a84b3196407084671f3d091607086fc848314ec2e685bb0eca412211ac0891c6d08260df82a083ab144c0068c42837318dc31f8adc836b1a8412880a7011e075c28f899d00fe2b9a0cdc65d04da09740cd82d30046176a0cdc99f01a6066c0118351067e403a0cdc65d1fa201ac155862d03a9)) (q (ReplayFast.packedGroup 6 0x58607481e71ac9029607b80e903ce029407481e1086a22e4255823d02c107ee07b80e9075202940f3c043117107860f0839d150d07860f380f701d207ec2bc80fd83c203f405280430aaa267c45f40fd9aaa03f462041fb83ce34c407e8c3483cf0e8c85c804d009630d403f800d01de400463741118d0e0c4a07bc07702d2044407b81e7059e2b2c3e94111822203a415583a3004504460b481fb151a0e8c026804b00fe003480040e9822203a40fdcd3d01fa30ea074c11102d22a3453380e8822304440fd83a301570ee405541fb854a044403b81e782d203dc167813283c333c407e8c28822305a435e90c281d303a4262804d009601fc00680e4820303f40808b1c81ef044407780f71889044660280fd18f902966b380fd1891025e2a6865d012e002c021859312b2029482f81970222023c1da411185b21174187900503e60e6c0fd40a58a9a025c00586250086164c58a80a50f920d1c1da40a58c4a386c58a86550b4a0f242944097812e070c32b80a5012e070c289854d0cba41647fe81e1077a1c5408841e18cba025c0e190591ffa068412e81a507b602846cb832d1c3612ac1d482470c6a14cc0f341c3809e01aa052c5d5012e1974052867708ba1d44742806b038640ec1b481e0814b02940e1c62f0a6618a43188e850e4e12ac676832d038630e40d081e79b5619920e1c54d02d70ec413640a58cba02940b5844903860784742903b011d07861a08375031d070e2248e85089a0124123416b814a3a142ea816b014a1b64047416b8d02091c6f98612814b175404b845b08be0294788808f1b2e06fc6f881091e55029622d86330c5611243904097812e09bc05286570a8205ac377848f076905ae0b585410cae19d436c416b88b61f72052c5a5078a15042f583f50cea0d443b1827d0455025e2a0804f12b217ac289865d108a41dc4d680a502d61832014c191012e00a42ea844903ce34b4382853b0d8502e6223807c805302e469680330322076c0e18081010a1a8401440b983c2025c0c88f1b13ea2d5c80380b91b7d07860c88aa103c21832014c17f0051025e78d820d012e145402e8d2d077a28e401b8b6f188508360c8820d0d862a7c2f782270c1908360e18689012e0174696874f0d420f2a0e1c19103b62a8478d85ef0b96182a04bc20d0386008c34e8191012e076c78d85ef18a508360e1869d0322076c78d80890cea172c6da84508387020454f403b8cee00ea07fc2e1001103a607480eb001a01fc02240fb8ada03fc07d8a2501fa2c9207dc0ff157e2c5a07cc0f91ab501e60eb820c8073008c01c82e1106a002201cc023055600e4327807901f6106c29c826103860c0207dc023055601e401c834504aa193c13382fd006e0ba40d982b1032a03ea17ecb150c5e098212ac26d18261d345b2825f0636354400c88350e8a00d40ea407980460aac01c864f00f219ac12a82610c5e14e42a1834505fa00dc1af858707610bf601182ab00f200e4335825504c20d142a1862f04ce193c241868b0e42160a130c2670c9e03ec72380890bc5095667e834500460aac03c80390c9e09b4319863104aa0c6c2948f2b01122fa212ac26101d2008c518825505c205ec861885905fa03d21a2c4cb00f1070e327899f0d62168c0e180890a51048639082ae81f718d41928f2a80f3008c15588c90073008c03c862d00720b84090407980460aac03c869d068a03ec7d1837d101e144c7db83bd146204421bec4cb068a008c15580fb1f4601e41ad83b907aa220a07dc34504ce008c15580fb0cd2110207dcfd901f6301c1be4255921e0b8412a40fb868a0ee4011870307aa05ec48782e119922dcc07d8c44868b008c15583450d3a0df417d868b138d0d1601182ab09960d1212ac17b0a4e09521a2c69d04da189c33642e984ce00dc0d282e90cd619a48598b0c85d30d141f482e92166199c1f2436d82760db409c43db8a2633aa055c077009a1abc136807f0156143c73d4225801a089206cc86101b2229a1ecc6890cd90f5661082ae80f33f6403c43cb97f2062a180cacd04da15a43138f2e80f301e47ab84cb079501e65f8802305560f2c33589f5133e06c413385d314aa31a4317853d0f6a0f5403c887309960c045188e8301d6046406643d5935627b41b243cb80460aac34e8a428787010c78e43b3808a2edc56c829a875f24b47b6820a875b407400c88ff1b660a2a122c659203a091400c436d82a63d22194c65906510a2e132828a86ab1a841a4857513ea0dac27841e19b6216bc0f0903280fb172c03e860886a3195c4ac8daf20bd0d3e44d84fd115502de02f80b683db0214073400180021d740f68c2e8653099473a430f869e2c52186c6390a060fe217fc0e10dd10ba6802835509090b263fa835f0901084e1098c64824b170447840b193f60fd4058906d024a057c6d0429f9ed2257214ec67709c10a4e0ec81f28517119c558427d80c20752137c6750652169211bc085010e17e2101c50312b9023e02a808f009e01ac33a865d046e42cc2ff8d1b040508de02a808f009e01ac32e8073078a080a047c54d0cba0154027806b046e11243e4859305560a2c232808e846f08dc027806b00aa14547d8854112b217ac30683f51b52089c7b98e09142a04da11bc04f0cba01540358f330f361dd42e7854d05c20aac13781a103ce) (q (ReplayFast.packedGroup 6 0xcdc458428d8cee396c5b4407b878e01ec4fd41c788de0ce45e78267038d09e625c8afc813f32cc1cd809e82fb054c0be40dd88d6037203cc5d100f109be33a88fe84d317741c842618cee12fa12bc1b107b909561688e5082f3172c0bc4253a012385c3ef425184ce437a120c0431e6508fe0fd805c845f1a742e585eb21964324305422d89863af2107cc21103105f6097817c827b0d1c28884c1098e11bc15883bd027a33b466f8cd31b6e3382104d059009d080e1a683d083f70d344fa41e99586205c25d882c83cf18a451941dd921218220e7c2c506c107360c881dd1e9a37620ccc00b048d04c61668130827f174c63483270e0d04d6526848d193d049616683c282170b3c58c8f9309e5037e0cd8fa7117103363d982a08183248465b40bf82be033400c407b8ed2149a02bc02302f5011604a86d100ad00ee03d804504e200ec05f806b117102fe0cc8045069e0f1c2e7867d05ae07ec2ef8be30b7214640e68e1f1eb22d3a022c861069e3e3c0f386c70332011426a803b023e19f445c8875059a3ccc583824107861e6c3d28519083e05142ef87290e722f8c7b288b7047e073c3698e411b260304085403b83321b1c01d834e80f70664363834f0cee3e8a022c04520b202fc022807b026a04fa03dc045024a02f406f807b009e190209fc12501be011433e813f009e252c32582d703d2040c759872f0f8608bc34b41e989f61b1c05f812500ce04e209fc0450d8e02fc09280bd01be13ec33e89e5128a002c31f8afb0cbe1e6c39486770bba2d3c75981cd02062d7c1848dc0824b0114350820881bf037c022869f0411037e05f80450d8e13ec534806701be002412882b51fae27e415380991fe1037e1288e8a817f011409284fb132e19dc85289a920b2013c074822c808b0114428813f01be02fc101899713521b1c0f48735059a3c742ef827904ba02843b1829c83d3080c09f82cd0ba2265c4d486c70cfa3ccc6548f1d0f4a14642ef873900820bd40f9823d00c206ac10740bf81be265c26a8203008a26a4428813f0d8e047c33e806b03d2166c32286610f361e64394871f0596104c6ca8f191bf202fc38540df808a214412a80df011e22e206fc04510a2094c12b89eb00f625d412a86c700ce04fc166825d1dc2028461c81a1034a037c14e89e884af01ec12a86c700ce04fc5b7832d04ae1dec39c86c712ea40240b48a6e84af01ec1e38679193616944f44253808a214412a86c700ce04fc33c8253053e18fc799879b0eea1e141978973078e2dbc2d2832d178625c2129c04510a219f4363813f1e662c1c166879b0f4a05a439487391b82094c17a42558d8e02f409f867d12de279457d8f33160e0b343cd81690d661ca46e08253847a040c15d8b5e827f04fc45c41b788d2404c00c413f8d8e13ec021800b0ba204fc14f8203017a019c1e3896f081a164c22482d8827f010c09f8997017a023c320413f8332002c02180bd011e25140db87bd0e5204fa120c0431951080e1018956843f05647a4420d8ba2083c3d380610525011634e82090d8e13ec8528677053e265c31682cd0142083417082e3015601141298fd6841b18b431082a50de20ecc2d342098d8e1e2c6d3812483f7192c33e82d70d2e1ef43948b4f07163aca0d6c6290359078600483a11522169a02dc6890d0e016c84c828e835b06b448b41a7834e008a0d1c02912b1064e22d82ff21b1061e490808f12350336317863101990006000826882933bfc0a441138f4637aa04cc01102260264004816180460b82089c02d0092020c0578e4b00dd03de570816d0e6103a60d6819a81bf17842df821e81930a9401c409f8c9e1a7401c866e810b18cc312820880fb174c0428e6b013e0f4c1e689f51a6602240418087085a090403e860d03f21a8412b409f81be03242e98e6b010a027c3068bc7085a0f3c2f585d30ad231a401b83650d3a1a2421d843909e6128c32d40df8ba6021404f860d178e15a463480371cd610b41e785eb17ca41ca064c085013e18342e98e6b085a0f3c2f58677178e15a463484ef0192189c06f8a1d20e5037e042809f0c1a174c73583650d3a2f1c63b8c1f01be2b8c08982ab0f99037e2e98db90ad1027e2e98e6b18122a8433b809f09ce05c482483cf0d1a1a840d688e2813f174c06f8569013e037e2e98e6b0c5e14ec7c384ad0345027e2e98e6b010a31a401b80e9085a18041e780df013e174c5f2870681bf174c73580850cee31a401b80e90c021f0421683cf02e2139404f874901ee381c6dc82d30872037c154826a81bf196c06f830281ef06b407486010ba639ac21687c10e9219dc0b884e518d200dc6d48db908720b4c72b826b051a0aac7d380ea81d3174c7358c691542021430480e920921a243508089010610ac0c384f30e9211ac0c9825681d30f3c29d8f9681bb03741814085810a174c07480f6810b174c07b89f5063a108433a853b1a662fac85b845d010a349c6f380c881fb008c15540c98c6a377c064872c81ef3a942718f24810b27d4699803708420c7429d8085084a13a407b8497087103de21089f517d6174c29d80e9148242da074c39913e902164fa8f390cea02142ff8a32810b0214699853b0ba616dc0d68a9e814b0b3443d402f814a00bc07b896b02c100be0fd80f701d207840578045005e03f20f0c0a501ee) (ReplayFast.packedGroup 6 0xf8201ac01f011e00d40298165111a32c43cd8755011e00ec31b82bd0efe154c62a888a80a7163402980418082226a029c8990b8a00ec0e18637066e0af433f8a450e5e07446ca8aaf1399010632181eb095e27c201ac01f0c7e198401d82bd006205bc04788e700aa013c0e181650f4a1ce416e8a830e323d9478e851902d208f42ef804100b20ed401b401f86de016c00f8053007617147d8803480b7154402a401f80a6171402780550062016c00f875306de0cb45e188d480b7226c02985c5009e0cdc5e1836f12e1014e027808f00a6255a02cc50f041a1d3c0f94053811e00c4473809100760dbc01bc08f125e0b4401889a50b1a3a8c6548f1d0f4a107c2f38739006e19ec17a8ab7013a051476a40378b1a00d615e873c8063082401a85c703ca19740188037008609043cd877500a6144c2a6825d03a63ff413081a1077a310c2af8063065a2f3c09e88f680a700dc120879b0eea010c01a80310a26171c0f2854d0cba09740e98ffd04c20aca01bc031006a079432e82ab0fd500c601887d2806b0afc32e820903ca00dc02a81c3006a17ac4ac81a320ee26b47e84037808600ec2e3873c806b013c01a863f0076171c2a6831e806b0b0c43a4031823e015401881a1023e010c163905321862c1c43a4031823e07942a6803100aa010c16385c7021e0864799879b0eea32842ac85330076010c40981b9116d00c616385c700aa010c0878ec508ae3ccc2e3879b0eea1564299803b102622d4778827a804b3b647ca4003816e007c01a80df055600c400f817b012202dc24381e5093a12540018e9f1b96295c1c280531461000e00187af015e1472001ccbb18ba33040a78c1901762f2c0128003197a025420a83df0422016436586e101b60b6c1738a8c806b00c400f8091016e116c50c8a411baa00d4051811701ca00dc02d40e5812228646ea801f1482116c05b8031006a028c072403784fe05dc18d835f006e08644908acb107d028e0438e8317d6016c16780df02aa0aac001c12b183232f46608bcb191e000c65d405b84e612a201ac01f016e00d40b181590556037c60c8cbf01e6317201aca41147500c605b82ab003e024405b80a302f600c406f82d902ea02a43d740319baa126401a81ca803f116c00f85130272019c0488031138e051a00fc091004602dc167805b022602dc03585131c422484018801f0bba019c537836d13de3a3c5af40318a263884048805c803f02dc17085131c420aac22d8b1501220d7c018801e8227116c18d8b1480b7144c710845b162a08fc089831b08b62c54048805b06bd044e2e880910426019c53781531dce29ec58f838514ad037e0cf80550c9103066848d03071e2d4a05fc2e10181024605b82e5012202fc155409186420e6404840bf8ca21b3a03cc0170ba215240ec8078816f116c32c825d017e130405b8629037502de06980b704ba044c05f80df0cb2116c1b782ec81bf196422d8d4b0d0a0dbc1b3811c817f116c32c80b704ba044c06980bf01be04a45df8327023904a614a83b9048d02fe06981ab04ba057c5df865901a6116c6ef816b032604a407082a10bba14441948c01017e120c202815d0daa17742fb83ae817f03842ee851104ba198c05f419382be097468a416b88b609740af8a7702260d7c241815f04ba142c28981291a2a1964070828b0ebe0a82094c15f0cb2116c089825d177e02dc094415f8d0a116c1ba848308b6034c3428eed02260d7c05b86771be218a40d28a8703c2019c1d6414787762c52094ca371c6616242a541239af636241c48b98823319dc6f885a71cda0022089c25d145101262d38ad90091037e71084c30cb20f6203cc5b7160616ea02dc5d10cea1be403081d51de2016c03c81f6817f116c241806714de02347388ee71e9209a420640b78ba219d432c845b04ba02846eb83850a92151c82c80b709b6038414580bf18ee037c15086df125a16e206fc675158e126c2dc40b78cea116c6eb854704ba0e1405085d10cb2416405b80e1032613041bd847b010e2b1c49682a0816f116c12e80a10cb2136a02fc28b08ce038432c85a102be037c09184c1043a017c5e8811880bf003402f80df051619642338db304ca05aa02fc01501c20a2c32c84670b42057c02f808b20b2048c0bd80df0982087426283a5073a36cc13280130bba2e2c86384ed081a3ff40ff80b70bee17cc08e405f8246037c260821d074a1964070828b08ce168409485dd00be31dc089412981be0a2c6d984670cb200341d88123098a051a091c0e108ce0a2c32c85a102be048c520825882470384233836f051636cc06f846d001a004c32c839906d60e7482c85a104ca087409183b102f6057c3a180b78b9e057c6d980b7011604a40eb82a10416126c1fd85b8825324541218b8b09da16e2091c00d051636cc233801506de004c122811b854a3ff206fc0df002a00340098563075901c609480710245035604c8f9480170354255800b0cba2ef408d83b713961a9c07483f307e2170c3f1411b876e16fc5de84ab00163d5408d8f330f361dd40e3411b8b7e0354005873d05820fca06ac11b01aa12ac520803a823700ec2558a411eaa00ec25584b7138a13fc0da811a81ab12ac3f884b31652035438e803a8193130c26380c882fb0e34468412f82fa04bc0bb42939f1e08ba147c5c50eea)))) (q (q (ReplayFast.packedGroup 6 0x965dc860e804308cc7548af4802f174c02c8a5704020dc40f8834307c63afa009c1dd0c150046151855c800f001c441400982fa00c432440078022004c004802106362a1c003801680430c6c54380071a5e0974011800d004a3eec7ec8f270112020c043823505421604115836106ba27dc81c8021072d009618d8d2f04ba008c0128089046a0ddc860402586362a1c003900b001a09741bd8539044a02dc0318b64800f34bc12e80230cea169c14682a1046a0dec1bc8487000d0026008831b1a5e09740118025006603840638fbb106a18d411a800880672a1c01e84a11bae19d408c40258c5218bc008831b1a5e097401180251f763f6401e82350b1214e40068fed044a01c416440258022004c07086290636005e697825d0046005a009c01104ba004c0ca826c8027004c543831b1a5e09740198025007a128408c8634807b3eec04380e6804b00cc009800f063634bc12e8023007a00941b08db914160a942678a1d21be37c414680090fca1e4c0d68ca2804b004c18d848f08ee37c431a826b029a0a3400480c31cee1f943c987b3046a2a5c68081490472009201ec02301f600f402b85131c3a11fc7dd8fd9046a021201ec31b007900ce007831b04ba19d401f837b06f20e14019403f8106021c2148275135e173c24c403d8026003c0e78f8280670bac1b0401794f21bc47fe40118066005c00a825d064a0044191803d0012129c19388ff06fe020c0268c21146e194c26882ae807b00cc19383250022005400b825d0046012c01e804911fe129c107403d864609741438283050a28dc38487e50f6608d43c98a970dfe011c077870e8067008c02d847d007a013c02d8285050600cc12e802304e208d41bd83790ae2121c24984950116001c6eb8a35018201d4048803f19160e3c597403f812a0e3c01f814f02450256011821b16b2062430690fd1ede2cea01fc38f0246362c694841f0c223c1401f8910812309c46b98b7b1ade320c111841f029e00fc38d408b807a008c02d823506f2124c1bd804f00660a9412e808b146a183452c80b709a5022e3dc8387048d01e61568ffc80b734bc12e805b106a33f4004812100b6013c038c2a509a1016e697825d007a127424982a100e20ddc7ca805a80e3295c1bd80090112049a01ec033009e0a9401187cb055d00ce0278d2f04ba008c21187bb14560bc42438007007a01c402d80330382424425080e11bae098c51a80190a8208ec050819c80b7097424e90df0b024242019c05b0846022c02787bb1456016c011842305e2121c003803d04ba038c84881bf0b02162421f849f01a600cc03c8167012205ea03cc2f11c0603ea038c0230c0a00f4027842314560bc43dd8487000e016c12e8071121236a430181c10c0e4244252849d05e20a94011845102fe1c946da807880e3008c01e804f084628ac17887bb090e001c12e80711bae402c25080850142006203cc1c91b1e010c0cf8ccf071e2d22038ca2b0f76108c12e85812122038c3a1403d8046013c51587bb054a0a0c142803d14b2180c36d80b7042e3f7a01ec05b0846008c0278a2b05e21eec243800704ba00f4038807902ba025405180630026151450e8db68147008c2eb83ae812b008c08d804e80f3013c02d803d00461eec03c828b19d22e8a03cc071009e016c2118023050a28ac17887bb090e001c12e8701080a437c04a407180e2008c027805b04ba108c01e87bb00f2024438082f1054a0254249848309a5025614280fa80e3008c027805b04ba108c01e87bb00f202443808071011608e43954071850a0bc474182a500e10246136856b026614540c54079801a05746db81150a1e33a409d403d8f7600f4011812f050a0bc415287af00e3331c1144063887e14e40d9403d84ba0a941788023084628ac3dd8487000e0a1401e8063051600640198ffc80c71d8c515403d94561eec39d857d21be03ea003c57104e219d4003828d1f2a00f438b82850f261c2410a80630d9243f454b8183031230f43b340638dbe2a5a02dc2f1084602a405a805b09ae3e5202dca2b0f760974011805b00c603843d9909080c7016c05980a900fe0bc451587bb009e0a9412e80230f664244140815b1432045403881e9049e063402180a480b728ac3dd804f04ba160486f828901660bc407d404f80b634bc51587bb05e2169c02780231741016e6978819005a0134041837b06f2016c02783b905bd013e12e8a1f009e0a6a02dc08315b201ba02cc37f18422a9417d80890106345a029c51b1275013e25085888083187434c403788921a841aa8d39069204fa01ac32d07b5000e2a6801f0cba013c0e18053006a015404780030082063c16c8593006e17141968bc30ba23cf4330879b0f4a1dd439487390282068402c89711d56251a02cc035012e0152029c0370b8a00c402a8035003e237c1998bc3012e240a020c46108ba117c03c827d003100de0478890806b007c047803b006a226c2758053125e25ec75d8593097201043cd87990f4a19ec3ba87550e3e1ce4238861b0c3a00dc12a8ba71c323eb42ad8dfb0ae2107c0a14053811e226c00f84eb007615342e287c90083164c13c4035803e013c32e8ff70076023c4ab880d113642044aa401f80a6007c01a808f009e01044ab401f809e007c01a896480a7014c02a403580aa00d4029c04f0cba) (ReplayFast.packedGroup 6 0x64224803b00a2097437985dd0a1a11ac0658407087a2a241df80dd004a1dc4081812d160e2022012cc77051614ba00dc017001e00242ee808f000a197402182410f32366c010802f1ec2002c224801a80230044004400b801206ac0d0801704821e9439c879b0eaa1dd4021832d0052156c2af800b0c3619e4008847110561d2c4b04021815a0a8c12e80a100ce00844438bdd1e8a37cc012867700b6030c7318f48804b009444380670bba3d847a285150a7e2f7408f838304e20f5c0b884490ec6009c0198419082e1a52013cbfd1722009c69d40338066009c022403397ea2c445ef82210136015a012cbdd00ce145408f838307ae1c4c0b8844917b633e46798027009d0086033851502760db44f78e8d16bd001602a8005002e1124004802500660082012c017001e002432e84cd089231c4047801da0a60072010c02112b207f418a402180be112433a85dd02a207f408884090042009202fc5dd03f225640a84055802e0024047825d0cba19641b3836f20b201541e0802f00be092c3a181c501c60a840ae828b00f1017e017844904ba09b40d5826f0b5a183202ac009002e023c224800518e209742ee8407081200c47a7826c80631a243764005802e0024047800520b20cec1a58449005201cc28a80670cea084c036836d04d2402a014c05f00d9001600b833b06960024007808f177a015428683c7019600a40db800500610156047832d04821e6c3aa88ab19ce005c007889a8063143433a881108d241b44fd80b100f60e9c70a86230112049c150402983b20f9a004c209001200c402a8029010a01a42a68637007612d43bf40558106025c0148003008602143ba854d11d200c402a8077065a28c445540778a9a00a4474800304821e74034863700f901565c3890c8053021c2a68003008602143ba825d00ee09b404580290c4601540e940778062010c03b408b8a260984159826c810f09dc2a680310b96000c0438449020e407446881250bbe078c1364087800e000a042c79b0482000a02ac54d0b7a0d5c47485b70bbe0492004c055008601a42a6803111a200245834083801e005a03ecfe311cd01a6034825d0cf601f423a8f471d8901f603482410f360974021877504da10740d08ca103461b7203bc25d11360a3c473406980d20eaa03ac5c5067d01a6138800280b71a1434186751ec2404409b4033878a1e24053402f834a205200fcb3709b22de200bc007002d007600e800f005e007c0348074803f153458c801e805f007470a817b1f1e2c6442c80f9005e016c60d401d8066003c00e8075913620fc4e880f712e9007600e8033001e01a612087a50e721e646cd879b0eaa010c12e82b7113601a457088050e2222ac5748131107901a6417874b12c900ce7c7801d803a22ac286810b05c205ec42c80332186016e62f80f3199100ce42c817b05c2430c60d401f85c20aac0c38c751a7a03cc61d401d803a0b840bd88592186332a00ec4d5001e0b8444d817b179a21640678c45183600bc080400f8f2e01d41a3800f17e200ca007c00f003a007c03a805a803b01d400e800f0a221ab429389df00d20c6403b8bfe80eb145c00786ad003a149c03a817305c201f203ac07513bd01f615581871a7d01de03b87fc80eb007c16a40698556067c0bd8cc080b7016c4a2400f8892003c288834719d5003e007801d868e28c2007c00f1be20422007c00f0b9e14441a3848512b201f2007c3470a22173c241846120b2003c083808d032211ba007c511068e120c23085cf0622020c356800f03b607b400e400f8c4a003c0cb806900fe01d406640838c6633b203ec3470a221ab41cf880680eb039c230848280e305540994017802e000c4594039800e00e2035c3351105018e154854e8067174c35d84490e0a34e41a483430a760d640888590802f005c019405d94660dcc0cc405b84e201544594059810e020c05c4057830a283451e404f88320112024c2bd1d71011e0b68ae10e6e3ab201fc0ff01323d9c7f8403d8b8a2b72019c023000e01aa00bc0070046119400b401d9c0236bc6694017802e27d429d85d3060d005e003806b002a0174003817b01fa00ca00ac01718c2034434e801d0dae00fc43f8257002a00f200ec023002f3e3c00e80bd11c61a742e980471966159c4fa86231d7e19b41cf85d3008e27d400e80bd0d3a32cc2b781cd002d011e00e80bd008e36a454288e3178201246e24047803a02f46d48a8511c62f0402380498d3a00fc4648f810a72094459c4047803a02f44718da913562a145e089ed1a66401c34e807d07ee28ca00ec5d30d3a184c305801d1492232475e80d10cda19cc31186530ace00e471d87610dda011c05e82e100fa401a023c23701d605fc07d401d8ba61a74309896b1f1e00740238049074a00e4265802306a60f2c74180eb0a39012634e85d303ce159a023c5d30d3a00743058f8f0c26109c2628c5905c20354519401d8ba61a74309801d098a130c3288f8b008e04d41fe8a4c808f1a142e9804707fa0a5c6fb8f83037a34ca023c5d30ace14f44ff401d817a1a742e9860b1f1e00fc309896b084e19742a6804707061d8437683a50ade159c4fa8a530c463b1c11b8c3701d605fc42c80f5062e166404987830d8a007406c8b2a808f3e3c610803f813e232201ed105073e26aa019c19f017d)) (q (ReplayFast.packedGroup 6 0x44616864b10c10016003800100520014007807505c600542ea801b10ca1f5c008864b035d003e00380010052175403b8647001e0b8c03c801b0f860af439c807105ed001600b802900ee005400c8007003a356400288b2802f00a403a801710ca225400a863b0022192c15e8503007a22ea004c0090075007600483308037013c6da401980120d6a00bc009113d002e005803e8027226c004c03100110046008800f1169004602788610bbe016c04180310076004431c802b05a2004c305823d211216fc45b40138c7200ec2eb85bd05a2192c0078249009242243d58ed10f02027438f8ee9083e052c6fc8299169d004602d80310106218483180450076013c2ef89e31136096c15e863b157624042eb860b047a3bac2cf8c1c801f00a42ef85e1002215c4009800f10cd004e2b88949006e41cc02785cb00b216d42a38380801f013c2e5800f0c110046015801103ca178400b8037116e013c2b885df0b96004c305822720e616e200bc5e10022013c16182d104e2058400082e3002e171c00c8005005a00bc450806b061a0cf444b85050baa36d43ec4019802207942b88178802f1784008801503ca15c40bc88bc8023178400888b70bbe013c2eb86090ae2003c1cf842300aa0c9c19185b48023013c2b885df10ae172c3058609002601a47e18547001e0e7c02a400f8846295c1bd83270b690026019847f0c4a015a003c02902c1000e014805b0006017c0ab8043073e019c06a80651379000e011805b008202240048ab5221a00a4011805b006a02240048ab500ce005402081690006077c007805d1616001c0a9808100da01bc3468369004616f4042803b00c631b41cd807d03de0c2c03d8072800f008c02d8041001e017458580671b9e00d402180071d6e0602003c023008201741b4802300823e543468c6d0022001c03b8c7f16ea03c4623400f8046000c02d8035010a019c00a8041005a2bbc06a83750d1a003c2ea8c6d06b6275400f400f8046016c016837500ce00d406a8aef010a010c00a82cf010201941ad83cf002d0026011805b010a008c02d804300ce01040288029006a0064004801d001e08147f7400f8046016c021805100ce00a401a80410032002400e80a1030200541b1801b02d21e1c2eb8613001e00e403f81550042437c03e830b0096358c6af8d57018a2dd2025c0531336094c026401d8046010c12f8267003a40940308003086500761ba808a80370c8c1e78bf7001e0ae2004c62d0012021a00ccc71178242ca00bc04b00fa006c00b8019003a2dda00bcb71002e359200dcd5316da006c6ac407d88120c2c03e400980123e52045c369005901ce177804c803f007c008403f801e01ca01ace4b00690096012803e8027009400940038526000a044c02513dd021e01280fe810b03240014083845e000a040c025025d01fe0128f4880fb009416e407b804a093203cc02503e901de012885880eb009448e4073a14a000a038c025218501b601282f280d300944714067804a2fe2032cfa30005018e7eb800280bf0094773405d8dae000a02dc8c90005015e715800280ab376c00140518c9e000a027c69d00050136012886c809700941704045804a25ba021c02502f5010633580028073009410f40379f4e000a01ac0250d490036012800c8063000c01784c7005b00e4011402b804a21d2014cf8f000500960318002803f0094015801f005a005c0148b3a805b35a426c8ca4803f006c00c801e805700ac00d801916fd00ae5c780171add00960128c81003a00c2011c003110a2992006c0031f1e2162003c51b114d000641c8003005a001c01182e100720ee4055804b009a041457790b9005e1944006808100fe04541368633005641f40008acb15d61f12000c5a9144641ac06780008067000c01786890cda189c31286730d16120401c826d01ae348400186890cda193c017868b0c1210c41484031995a362426c8d7c805f08b40014029970613645c7402780821c8a012cb9907262cfa010cd23021a01c42024015802a000a00ec3891105006e1ca888280330e1c4414017871e220a008c4f51155003e28788aa801719dc45540098656081a001c003117100162c788828007005c001800910ea22cc0cd80e9036206a442882c3001622dc2e1800509f600ec1a68bba8017000c459853b03f61c1401d88910b920012004c6a1002e000c459819b034e1db401b88511c9e224402e85c909f60afc002c63f17622b94101845280070024002800f002218cc00182310431000e00181a10031000e00580030482003c004879b0eea010c2e280350abd0066576801180060024007800b0b8a010c120879b0eea005c0088005043206842af832d0ab214cc535825d0f321d6c05b844f1462120434288ab095618d432b848b13990046289844f08dd003e00180d30342226c02182410f361dd403a800b9122001604780090bba005c002833b01a6002c22483230812101c7a7803080170cec7654005811e097402182410f361dd40028f47194100160048017001e1974047804304821e646cd80050042006c03280110052002c266801c802319740028009002e023c02182410f32366c01087a50e72112400c8011087a2a246f885770d121bb411e82f912e5006600b808f000a1974004804304821e6c3cc8d9b0042006c007802f00ca) (q (ReplayFast.packedGroup 1 0x3641688e73008e009c3de87d30a3603b40058850800300ac0038001000a000c00780150032003400e8304801f001401485d5004a006c00a802900e2) (ReplayFast.packedGroup 0 0x401b802b0006004c25888a6800700540048029002600444598861114e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33195 : (runProg 6 (evenMask 217) (s33195,get4 s33195 0) p33195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h99 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u29 := (R (R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93) u112 112)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33195 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4981,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1115,Z5976,Z1115,Z1115⟩,⟨Z1963,(R Z7042 u74 74),Z1963,Z1963⟩,(R u120 Z2913 120)⟩,⟨⟨(R u71 Z321 71),(R (R Z5129 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,Z6296,Z1370,Z1370⟩,⟨(R (R Z2186 u74 74) u122 122),Z7266,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u12 Z564 12),(R (R Z5292 u48 48) u112 112),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1640,Z6708,Z1640,Z1640⟩,⟨(R u62 Z2358 62),Z7599,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3503⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5668,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6861 u116 116),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2655 99),(R Z7838 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z6040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z7078 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5153 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z6400,Z1393,Z1393⟩,⟨(R u99 Z2230 99),(R Z7356 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z653,Z5441,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z6744 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2423 u48 48),Z7674,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3574⟩,⟨⟨Z864,Z5730,Z864,Z864⟩,⟨(R u99 Z1851 99),(R Z6887 u74 74),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2729,Z3862⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5043,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1196,(R Z6128 u74 74),Z1196,Z1196⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7137 u74 74),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z404 1),(R (R Z5183 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6476,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2270,(R Z7450 u28 28),Z2270,Z2270⟩,Z3355⟩,⟨⟨(R u7 Z710 7),(R (R Z5481 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z6782,Z1743,Z1743⟩,⟨(R u121 Z2544 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩,⟨⟨Z961,Z5777,Z961,Z961⟩,⟨Z1900,(R Z6922 u28 28),Z1900,Z1900⟩,(R u62 Z2780 62),Z3885⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z5095 u20 20) u48 48) u84 84) u112 112),Z290,Z290⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6220,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2119 121),Z7196,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z535,Z5256,Z535,Z535⟩,⟨(R (R Z1601 u93 93) u127 127),Z6572,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2323,Z7508,Z2323,Z2323⟩,Z3425⟩,⟨⟨(R u71 Z748 71),Z5613,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z6839 u28 28),Z1762,Z1762⟩,⟨Z2593,Z7787,Z2593,Z2593⟩,Z3733⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z5826,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z1929,Z6973,Z1929,Z1929⟩,(R u63 Z2836 63),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4987,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),(R Z5992 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1972,(R Z7049 u74 74),Z1972,Z1972⟩,(R u120 (R Z2925 u116 116) 120)⟩,⟨⟨(R u71 Z332 71),(R (R Z5136 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R Z6312 u28 28),Z1375,Z1375⟩,⟨Z2196,Z7283,Z2196,Z2196⟩,(R u126 Z3202 126)⟩,⟨⟨(R u29 Z615 29),Z5299,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1652,Z6723,Z1652,Z1652⟩,⟨(R Z2370 u48 48),(R Z7625 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R (R Z5687 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z6872 u116 116),Z1831,Z1831⟩,⟨(R u99 Z2659 99),(R Z7846 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),Z6056,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7086 u74 74),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z5161 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1433 90),Z6416,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2238,Z7383,Z2238,Z2238⟩,Z3321⟩,⟨⟨Z657,Z5450,Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z6754 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u112 112),(R Z7680 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3591⟩,⟨⟨(R u90 Z899 90),(R (R Z5736 u48 48) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1859,(R (R Z6891 u28 28) u74 74),Z1859,Z1859⟩,(R Z2740 u61 61),Z3868⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5062 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6160 u74 74),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2068 120),(R (R Z7143 u74 74) u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z430 65),Z5214,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z6492,Z1553,Z1553⟩,⟨(R Z2289 u112 112),Z7457,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3373⟩,⟨⟨(R u7 Z719 7),(R (R Z5490 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,Z6789,Z1750,Z1750⟩,⟨(R u121 Z2551 121),(R Z7754 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3675⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5794,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1911,Z6928,Z1911,Z1911⟩,(R u62 Z2792 62),(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5100 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6240,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z7221,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3107⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5262,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6592,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2332,Z7518,Z2332,Z2332⟩,Z3441⟩,⟨⟨Z758,(R (R Z5625 u48 48) u112 112),Z758,Z758⟩,⟨(R u99 Z1794 99),(R Z6844 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7803,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3752⟩,⟨⟨Z1079,(R (R Z5845 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1937,Z6983,Z1937,Z1937⟩,(R Z2848 u56 56),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4995 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z6012,Z1129,Z1129⟩,⟨Z1976,(R Z7060 u74 74),Z1976,Z1976⟩,(R u120 (R Z2929 u116 116) 120)⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5141 u20 20) u48 48) u84 84) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z6336,Z1379,Z1379⟩,⟨(R Z2215 u35 35),Z7298,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u63 Z3229 63)⟩,⟨⟨Z632,Z5432,Z632,Z632⟩,⟨(R Z1658 u94 94),(R Z6729 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2391 126),Z7637,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩,⟨⟨(R u65 Z843 65),Z5708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R Z6876 u116 116),Z1835,Z1835⟩,Z2674,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5027,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z6084,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7112 u74 74),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5168 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u29 Z1459 29),(R Z6444 u116 116),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u12 Z2246 12),Z7417,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3331⟩,⟨⟨Z693,Z5462,Z693,Z693⟩,⟨Z1723,Z6760,Z1723,Z1723⟩,⟨(R Z2453 u127 127),Z7701,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3613⟩,⟨⟨(R u90 Z910 90),Z5756,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1876,(R Z6896 u74 74),Z1876,Z1876⟩,Z2761,Z3876⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112),Z247,Z247⟩,⟨(R u120 Z1223 120),Z6180,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2078 u112 112),(R Z7158 u74 74),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z465 u26 26),(R (R Z5240 u48 48) u112 112),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u63 Z1560 63),Z6524,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7474,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3380⟩,⟨⟨(R u7 Z725 7),Z5497,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,⟨Z2566,Z7770,Z2566,Z2566⟩,Z3694⟩,⟨⟨(R u29 Z1038 29),(R (R Z5800 u48 48) u112 112),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1921 u69 69),Z6940,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u126 Z2807 126),(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5118 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1341,(R Z6256 u28 28),Z1341,Z1341⟩,⟨Z2157,Z7242,Z2157,Z2157⟩,(R Z3120 u122 122)⟩,⟨⟨(R u12 Z548 12),(R (R Z5270 u48 48) u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1620,Z6656,Z1620,Z1620⟩,⟨Z2342,Z7535,Z2342,Z2342⟩,Z3449⟩,⟨⟨(R u12 Z775 12),(R (R Z5633 u48 48) u112 112),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u99 Z1802 99),Z6851,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2613,(R Z7810 u116 116),Z2613,Z2613⟩,Z3763⟩,⟨⟨Z1092,Z5906,Z1092,Z1092⟩,⟨Z1952,(R Z6995 u28 28),Z1952,Z1952⟩,(R u120 Z2857 120),Z4953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5004,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1139 7),Z6028,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R (R Z7072 u28 28) u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5148 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z6360,Z1386,Z1386⟩,⟨Z2222,Z7314,Z2222,Z2222⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z5436 u48 48) u112 112),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u1 Z1678 1),(R Z6737 u74 74),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2401,(R (R Z7650 u28 28) u116 116),Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u65 Z851 65),Z5715,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1845 99),(R Z6881 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R (R Z2692 u20 20) u56 56),Z3858⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5036 u48 48) u112 112),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u71 Z1175 71),(R Z6108 u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u48 48),(R Z7124 u74 74),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z387,(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112),Z387,Z387⟩,⟨(R (R u29 Z1470 29) u61 61),Z6457,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2256,(R Z7445 u28 28),Z2256,Z2256⟩,Z3341⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5473,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1735,Z6773,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7729,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5769 u48 48) u112 112),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1894 u5 5),(R Z6900 u74 74),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2769,Z3880⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5089 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1235,(R Z6196 u28 28),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z7182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u12 Z503 12),Z5247,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6552 u28 28),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2310,Z7485,Z2310,Z2310⟩,Z3386⟩,⟨⟨(R u71 Z740 71),Z5604,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z6824,Z1758,Z1758⟩,⟨Z2582,(R Z7774 u116 116),Z2582,Z2582⟩,Z3713⟩,⟨⟨Z1056,(R (R Z5817 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1925,Z6955,Z1925,Z1925⟩,(R u126 Z2815 126),(R (R Z4917 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5122 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,Z6276,Z1361,Z1361⟩,⟨Z2167,(R Z7253 u28 28),Z2167,Z2167⟩,(R u62 Z3191 62)⟩,⟨⟨(R u12 Z555 12),(R (R Z5278 u48 48) u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6672,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2347,(R Z7566 u116 116),Z2347,Z2347⟩,Z3491⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5645,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6857,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2631,Z7814,Z2631,Z2631⟩,Z3780⟩,⟨⟨Z1103,(R Z5960 u74 74),Z1103,Z1103⟩,⟨Z1956,Z7022,Z1956,Z1956⟩,(R Z2877 u127 127),Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4983,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1118,Z5980,Z1118,Z1118⟩,⟨Z1965,(R (R Z7043 u28 28) u74 74),Z1965,Z1965⟩,(R u120 Z2914 120)⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,Z6300,Z1372,Z1372⟩,⟨(R (R Z2187 u74 74) u122 122),Z7267,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u126 Z3197 126)⟩,⟨⟨Z599,(R (R Z5293 u48 48) u112 112),Z599,Z599⟩,⟨Z1649,(R Z6713 u74 74),Z1649,Z1649⟩,⟨(R u62 Z2365 62),Z7607,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨Z811,(R (R Z5673 u48 48) u112 112),Z811,Z811⟩,⟨Z1818,Z6869,Z1818,Z1818⟩,⟨(R u99 Z2656 99),Z7839,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5013,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z6044,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z7080 u74 74) u116 116),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5155 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1421 90),Z6404,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u99 Z2232 99),Z7364,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3318⟩,⟨⟨Z654,Z5444,Z654,Z654⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z6746 u74 74) u116 116),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2438,Z7675,Z2438,Z2438⟩,Z3575⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5732 u48 48) u112 112),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u99 Z1853 99),(R Z6888 u74 74),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2731,Z3863⟩⟩,⟨⟨⟨Z180,Z5045,Z180,Z180⟩,⟨(R Z1203 u20 20),(R (R Z6132 u28 28) u74 74),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2057,(R Z7139 u74 74),Z2057,Z2057⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5185 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1515 62),Z6480,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2271,(R (R Z7451 u28 28) u116 116),Z2271,Z2271⟩,Z3357⟩,⟨⟨(R u7 Z713 7),Z5486,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z6783 u28 28),Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z7742 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3668⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5781,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1902,Z6923,Z1902,Z1902⟩,(R u62 Z2781 62),Z3886⟩⟩,⟨⟨⟨Z291,(R (R Z5096 u20 20) u84 84),Z291,Z291⟩,⟨(R u121 Z1276 121),Z6224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z7198,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z538,Z5258,Z538,Z538⟩,⟨(R (R Z1602 u93 93) u127 127),Z6580,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2325,(R Z7510 u116 116),Z2325,Z2325⟩,Z3427⟩,⟨⟨(R u71 Z749 71),Z5615,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,(R Z6840 u28 28),Z1763,Z1763⟩,⟨Z2596,Z7788,Z2596,Z2596⟩,Z3735⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R (R Z5839 u48 48) u112 112),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1931,Z6976,Z1931,Z1931⟩,Z2837,Z4928⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4991,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1126 u94 94),Z5996,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,(R (R Z7051 u74 74) u116 116),Z1973,Z1973⟩,(R u120 (R Z2926 u116 116) 120)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5138 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1376,Z6316,Z1376,Z1376⟩,⟨(R Z2210 u35 35),(R Z7285 u116 116),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z621 u5 5),Z5301,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1654 u94 94),Z6725,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2380 126),Z7627,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨(R u1 Z825 1),(R (R Z5688 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1832,Z6873,Z1832,Z1832⟩,⟨(R Z2661 u116 116),(R Z7848 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5017,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),Z6060,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z7101 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6428,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2242,Z7385,Z2242,Z2242⟩,Z3322⟩,⟨⟨Z663,Z5455,Z663,Z663⟩,⟨(R u65 Z1704 65),Z6755,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7683 u116 116),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3593⟩,⟨⟨(R u90 Z907 90),Z5739,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1862,(R Z6892 u74 74),Z1862,Z1862⟩,(R Z2744 u61 61),Z3873⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5063 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1212 120),(R Z6168 u74 74),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2069,(R Z7146 u74 74),Z2069,Z2069⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z431 65),Z5216,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u29 Z1554 29),Z6500,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7458,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3375⟩,⟨⟨(R u7 Z720 7),(R (R Z5492 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R Z6791 u116 116),Z1751,Z1751⟩,⟨Z2556,(R Z7755 u28 28),Z2556,Z2556⟩,Z3689⟩,⟨⟨(R Z969 u67 67),(R (R Z5796 u48 48) u112 112),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1914,(R Z6936 u28 28),Z1914,Z1914⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5115 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z6244,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z7223,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3116⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5264,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1606,(R Z6596 u116 116),Z1606,Z1606⟩,⟨Z2334,(R Z7520 u116 116),Z2334,Z2334⟩,Z3443⟩,⟨⟨Z761,Z5628,Z761,Z761⟩,⟨(R u99 Z1796 99),(R (R Z6846 u28 28) u116 116),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7806 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3753⟩,⟨⟨Z1082,(R (R Z5848 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1948,Z6986,Z1948,Z1948⟩,(R u120 Z2852 120),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z6016,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z7062 u74 74),Z1977,Z1977⟩,(R u120 (R Z2930 u116 116) 120)⟩,⟨⟨(R u7 Z337 7),(R (R Z5142 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,Z6340,Z1381,Z1381⟩,⟨(R u99 Z2217 99),Z7299,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u63 Z3231 63)⟩,⟨⟨Z638,Z5433,Z638,Z638⟩,⟨Z1659,(R Z6731 u74 74),Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z7639,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3531⟩,⟨⟨(R u65 Z845 65),(R (R Z5710 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z6878,Z1836,Z1836⟩,Z2680,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5029 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z6092,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z7114 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u29 Z1461 29),Z6448,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2250,Z7428,Z2250,Z2250⟩,Z3333⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5466 u48 48) u112 112),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1724,(R Z6762 u116 116),Z1724,Z1724⟩,⟨Z2507,Z7719,Z2507,Z2507⟩,Z3614⟩,⟨⟨(R Z913 u84 84),Z5759,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R Z6897 u74 74),Z1879,Z1879⟩,Z2764,Z3877⟩⟩,⟨⟨⟨Z267,(R (R Z5067 u20 20) u84 84),Z267,Z267⟩,⟨(R u120 Z1224 120),Z6184,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,(R Z7160 u74 74),Z2083,Z2083⟩,(R u121 Z3048 121)⟩,⟨⟨Z493,Z5241,Z493,Z493⟩,⟨(R u63 Z1562 63),Z6532,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7475,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3382⟩,⟨⟨(R u71 Z733 71),Z5504,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z6813,Z1755,Z1755⟩,⟨Z2572,Z7771,Z2572,Z2572⟩,Z3696⟩,⟨⟨(R u29 Z1041 29),Z5805,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R Z1922 u69 69),Z6942,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 (R u120 Z2809 120) 126),(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5119 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1352,Z6260,Z1352,Z1352⟩,⟨Z2159,Z7244,Z2159,Z2159⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u12 Z550 12),Z5271,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1627 u28 28),Z6660,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2344,(R Z7559 u116 116),Z2344,Z2344⟩,Z3452⟩,⟨⟨Z787,(R (R Z5634 u48 48) u112 112),Z787,Z787⟩,⟨(R u99 Z1803 99),Z6852,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2620,Z7811,Z2620,Z2620⟩,Z3775⟩,⟨⟨Z1098,Z5918,Z1098,Z1098⟩,⟨Z1953,Z7003,Z1953,Z1953⟩,(R u120 Z2858 120),Z4954⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5005 u48 48) u112 112),Z35,Z35⟩,⟨(R u7 Z1141 7),(R Z6029 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z7073 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z6368,Z1389,Z1389⟩,⟨(R u99 Z2223 99),Z7326,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5437,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z6738 u28 28) u74 74),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u63 Z2413 63),Z7654,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3550⟩,⟨⟨(R u65 Z853 65),(R (R Z5718 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1846 99),(R Z6884 u74 74),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2719,Z3859⟩⟩,⟨⟨⟨Z141,(R (R Z5037 u48 48) u112 112),Z141,Z141⟩,⟨Z1177,(R Z6112 u74 74),Z1177,Z1177⟩,⟨(R Z2053 u56 56),(R (R Z7128 u28 28) u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z5178 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u29 Z1471 29) u61 61),Z6460,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u12 Z2257 12),(R Z7447 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3351⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5474 u48 48) u112 112),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1739,Z6774,Z1739,Z1739⟩,⟨(R u121 Z2538 121),(R Z7735 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5770 u48 48) u112 112),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1895 u5 5),Z6909,(R Z1895 u5 5),(R Z1895 u5 5)⟩,Z2770,Z3881⟩⟩,⟨⟨⟨Z287,(R (R Z5091 u20 20) u84 84),Z287,Z287⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6200,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 Z2112 121),Z7191,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z519 u3 3),Z5248,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u63 Z1571 63),(R Z6556 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2313,Z7495,Z2313,Z2313⟩,Z3388⟩,⟨⟨(R u71 Z742 71),Z5608,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,Z6825,Z1759,Z1759⟩,⟨Z2584,Z7782,Z2584,Z2584⟩,Z3716⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R (R Z5818 u48 48) u112 112),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1926,(R Z6957 u116 116),Z1926,Z1926⟩,(R u126 Z2816 126),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5125 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),Z6280,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2173,Z7259,Z2173,Z2173⟩,(R u62 Z3192 62)⟩,⟨⟨(R u12 Z557 12),Z5283,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1637,Z6680,Z1637,Z1637⟩,⟨Z2348,Z7572,Z2348,Z2348⟩,Z3498⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5656 u48 48) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6858,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2634 u35 35),(R Z7815 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3783⟩,⟨⟨Z1105,Z5964,Z1105,Z1105⟩,⟨Z1957,Z7023,Z1957,Z1957⟩,(R u120 Z2907 120),(R (R Z4959 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4984 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,Z5984,Z1121,Z1121⟩,⟨Z1966,(R Z7044 u74 74),Z1966,Z1966⟩,(R u120 Z2920 120)⟩,⟨⟨(R u71 Z330 71),(R (R Z5132 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z6304,Z1373,Z1373⟩,⟨(R (R Z2188 u74 74) u122 122),Z7268,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u126 Z3198 126)⟩,⟨⟨Z606,(R (R Z5294 u48 48) u112 112),Z606,Z606⟩,⟨Z1650,Z6715,Z1650,Z1650⟩,⟨(R u62 Z2367 62),Z7608,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3506⟩,⟨⟨(R u1 Z814 1),(R (R Z5680 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z6870,Z1829,Z1829⟩,⟨Z2657,Z7843,Z2657,Z2657⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5014 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z6048,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z7083 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z5157 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1424 90),Z6408,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u99 Z2233 99),Z7372,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3319⟩,⟨⟨Z655,Z5445,Z655,Z655⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6749,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2440,(R Z7676 u116 116),Z2440,Z2440⟩,Z3579⟩,⟨⟨(R u90 Z895 90),(R (R Z5733 u48 48) u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1855,(R Z6889 u74 74),Z1855,Z1855⟩,Z2735,Z3864⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5058 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6136 u74 74),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2059 120),(R Z7141 u74 74),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z427 65),Z5209,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1516 62),Z6484,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2276,Z7453,Z2276,Z2276⟩,Z3359⟩,⟨⟨(R u7 Z714 7),(R (R Z5488 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z6784,Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z7743 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5789 u48 48) u112 112),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1903,Z6924,Z1903,Z1903⟩,(R u62 Z2789 62),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5097 u20 20) u84 84),Z292,Z292⟩,⟨(R u121 Z1277 121),Z6232,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z7200 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5260,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6584,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2326,Z7513,Z2326,Z2326⟩,Z3428⟩,⟨⟨(R u71 Z751 71),(R (R Z5618 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,(R Z6842 u28 28),Z1764,Z1764⟩,⟨Z2605,(R Z7789 u116 116),Z2605,Z2605⟩,Z3739⟩,⟨⟨Z1076,(R (R Z5841 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1933,Z6978,Z1933,Z1933⟩,(R u63 Z2839 63),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),Z6000,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1974,(R (R Z7058 u28 28) u74 74),Z1974,Z1974⟩,(R u120 (R Z2927 u116 116) 120)⟩,⟨⟨Z334,(R (R Z5139 u20 20) u84 84),Z334,Z334⟩,⟨Z1377,Z6328,Z1377,Z1377⟩,⟨Z2212,(R Z7288 u116 116),Z2212,Z2212⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z626,Z5303,Z626,Z626⟩,⟨(R Z1655 u94 94),Z6726,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2382 126),(R Z7628 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3522⟩,⟨⟨(R u1 Z827 1),(R (R Z5689 u48 48) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,Z6874,Z1833,Z1833⟩,⟨Z2668,(R Z7849 u116 116),Z2668,Z2668⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5019,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z6068,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z7103 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5166 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u29 Z1450 29),Z6432,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2244,(R Z7390 u116 116),Z2244,Z2244⟩,Z3325⟩,⟨⟨Z676,Z5456,Z676,Z676⟩,⟨Z1712,Z6758,Z1712,Z1712⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7691 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3595⟩,⟨⟨(R u90 Z908 90),Z5741,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1870 u116 116),(R Z6893 u74 74),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2757,Z3874⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5064 u20 20) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1217 120),Z6172,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2072 120),(R Z7147 u74 74),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z436 u74 74),Z5218,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6512,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7462,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3376⟩,⟨⟨(R u7 Z722 7),Z5494,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,Z6800,Z1752,Z1752⟩,⟨Z2560,(R (R Z7761 u28 28) u116 116),Z2560,Z2560⟩,Z3690⟩,⟨⟨Z1023,(R (R Z5797 u48 48) u112 112),Z1023,Z1023⟩,⟨(R Z1919 u69 69),Z6937,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2803 126),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5116 u20 20) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z6248,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2131,Z7232,Z2131,Z2131⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R Z545 u67 67),Z5266,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1608,Z6600,Z1608,Z1608⟩,⟨Z2336,(R Z7525 u28 28),Z2336,Z2336⟩,Z3446⟩,⟨⟨(R u12 Z770 12),Z5630,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u99 Z1797 99),Z6848,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2611 u122 122),Z7808,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3754⟩,⟨⟨Z1088,Z5886,Z1088,Z1088⟩,⟨Z1950,Z6988,Z1950,Z1950⟩,(R u120 Z2854 120),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4998,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z6020,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z7064 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5143 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z6348,Z1384,Z1384⟩,⟨(R u99 Z2220 99),Z7301,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5434,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u1 Z1666 1),(R Z6732 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z7641 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩,⟨⟨(R u65 Z847 65),Z5711,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R Z6879 u116 116),Z1837,Z1837⟩,(R (R Z2689 u20 20) u56 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5032,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z6100,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z7119 u74 74),Z2030,Z2030⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u29 Z1464 29),Z6452,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u12 Z2251 12),Z7438,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3337⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5468,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1726,Z6764,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z7727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨Z917,(R (R Z5761 u48 48) u112 112),Z917,Z917⟩,⟨Z1885,(R Z6898 u74 74),Z1885,Z1885⟩,Z2766,Z3878⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5068 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u120 Z1228 120),Z6188,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2086 57),(R Z7162 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u12 Z496 12),Z5242,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u63 Z1563 63),(R Z6536 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2295,Z7483,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R u71 Z736 71),(R (R Z5591 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z6814,Z1756,Z1756⟩,⟨Z2576,Z7772,Z2576,Z2576⟩,Z3708⟩,⟨⟨(R Z1046 u5 5),Z5809,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1923 u69 69),Z6950,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,Z6264,Z1355,Z1355⟩,⟨Z2163,(R Z7248 u28 28),Z2163,Z2163⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u12 Z551 12),Z5272,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6664,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2345,Z7561,Z2345,Z2345⟩,Z3488⟩,⟨⟨Z798,(R (R Z5636 u48 48) u112 112),Z798,Z798⟩,⟨(R u99 Z1805 99),Z6853,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2622,Z7812,Z2622,Z2622⟩,Z3776⟩,⟨⟨Z1101,Z5942,Z1101,Z1101⟩,⟨Z1954,(R Z7007 u116 116),Z1954,Z1954⟩,Z2863,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R Z6032 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z7074 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5151 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,Z6380,Z1390,Z1390⟩,⟨(R u99 Z2224 99),Z7337,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5438,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z1692 65),(R Z6739 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2415 63),Z7661,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3551⟩,⟨⟨(R u65 Z854 65),Z5723,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1848 99),(R Z6885 u74 74),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2722,Z3860⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5038 u48 48) u112 112),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1182,(R Z6120 u74 74),Z1182,Z1182⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z7131 u28 28) u74 74),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3018⟩,⟨⟨(R u1 Z392 1),(R (R Z5179 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6469,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u12 Z2258 12),(R Z7448 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3352⟩,⟨⟨Z705,Z5475,Z705,Z705⟩,⟨Z1740,Z6775,Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z7737 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨(R Z943 u3 3),(R (R Z5772 u48 48) u112 112),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1897 u5 5),Z6911,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2772,Z3882⟩⟩,⟨⟨⟨Z288,(R (R Z5092 u20 20) u84 84),Z288,Z288⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6212,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2115 121),(R Z7192 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3071⟩,⟨⟨Z531,Z5249,Z531,Z531⟩,⟨Z1585,(R Z6560 u28 28),Z1585,Z1585⟩,⟨(R Z2318 u61 61),Z7503,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3390⟩,⟨⟨(R u71 Z745 71),(R (R Z5610 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,Z6828,Z1760,Z1760⟩,⟨Z2585,Z7783,Z2585,Z2585⟩,Z3719⟩,⟨⟨(R Z1072 u69 69),(R (R Z5819 u48 48) u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1927,Z6965,Z1927,Z1927⟩,(R u126 Z2818 126),Z4922⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5127 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1364 u28 28),Z6284,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u122 122),Z7261,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u12 Z559 12),(R (R Z5285 u48 48) u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1638,Z6688,Z1638,Z1638⟩,⟨(R u62 Z2354 62),Z7582,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3500⟩,⟨⟨(R Z808 u112 112),Z5664,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6859,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2651 99),(R Z7835 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3789⟩,⟨⟨Z1108,Z5968,Z1108,Z1108⟩,⟨Z1961,(R Z7029 u116 116),Z1961,Z1961⟩,(R u120 Z2908 120),Z4962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4986,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),Z5988,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1971,(R Z7047 u74 74),Z1971,Z1971⟩,(R u120 Z2924 120)⟩,⟨⟨(R u71 Z331 71),(R (R Z5133 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,Z6308,Z1374,Z1374⟩,⟨Z2189,Z7278,Z2189,Z2189⟩,(R u126 Z3201 126)⟩,⟨⟨(R u29 Z609 29),(R (R Z5296 u48 48) u112 112),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1651,Z6716,Z1651,Z1651⟩,⟨(R u62 Z2368 62),Z7623,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3517⟩,⟨⟨(R u1 Z817 1),Z5683,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z6871,Z1830,Z1830⟩,⟨(R u99 Z2658 99),(R Z7844 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5015,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),Z6052,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z7084 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z6412 u28 28),Z1427,Z1427⟩,⟨(R u99 Z2235 99),(R Z7375 u116 116),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3320⟩,⟨⟨Z656,(R (R Z5447 u48 48) u112 112),Z656,Z656⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6753,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7677,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3589⟩,⟨⟨Z897,(R (R Z5734 u48 48) u112 112),Z897,Z897⟩,⟨Z1857,(R Z6890 u74 74),Z1857,Z1857⟩,Z2738,Z3866⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5060 u20 20) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1206 u56 56),(R Z6148 u74 74),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2062 120),(R Z7142 u74 74),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z428 65),Z5210,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1520 62),(R Z6488 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,Z7455,Z2282,Z2282⟩,Z3372⟩,⟨⟨(R u7 Z716 7),(R (R Z5489 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z6787,Z1749,Z1749⟩,⟨(R u121 Z2550 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3672⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5792,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1905,Z6926,Z1905,Z1905⟩,(R u62 Z2790 62),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5098 u20 20) u84 84),Z293,Z293⟩,⟨(R u90 Z1316 90),Z6236,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2125 121),Z7211,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3104⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5261 u48 48) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1604 u127 127),Z6588,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2330,Z7516,Z2330,Z2330⟩,Z3430⟩,⟨⟨Z754,Z5623,Z754,Z754⟩,⟨(R u99 Z1793 99),(R Z6843 u28 28),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7792 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3742⟩,⟨⟨Z1077,(R (R Z5843 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1934,(R Z6980 u116 116),Z1934,Z1934⟩,(R u63 Z2843 63),(R (R Z4930 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4994,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u94 94),Z6008,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1975,(R Z7059 u74 74),Z1975,Z1975⟩,(R u120 Z2928 120)⟩,⟨⟨(R u7 Z335 7),(R (R Z5140 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z6332,Z1378,Z1378⟩,⟨(R Z2213 u35 35),(R Z7297 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u63 Z3228 63)⟩,⟨⟨Z629,Z5431,Z629,Z629⟩,⟨(R Z1656 u94 94),Z6727,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2384 126),Z7634,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨(R u65 Z840 65),(R (R Z5691 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z6875,Z1834,Z1834⟩,⟨Z2669,(R Z7851 u116 116),Z2669,Z2669⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5022 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z6080,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7107 u74 74),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5167 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u29 Z1455 29),Z6440,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2245,(R Z7393 u116 116),Z2245,Z2245⟩,Z3326⟩,⟨⟨Z680,(R (R Z5457 u48 48) u112 112),Z680,Z680⟩,⟨Z1718,Z6759,Z1718,Z1718⟩,⟨(R (R Z2452 u112 112) u127 127),Z7699,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3596⟩,⟨⟨Z909,(R (R Z5754 u48 48) u112 112),Z909,Z909⟩,⟨Z1871,(R Z6895 u74 74),Z1871,Z1871⟩,Z2758,Z3875⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5065 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1222,Z6176,Z1222,Z1222⟩,⟨(R u120 Z2075 120),(R Z7148 u74 74),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u12 Z453 12),Z5236,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1559,Z6516,Z1559,Z1559⟩,⟨(R Z2292 u76 76),Z7464,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3378⟩,⟨⟨(R u7 Z723 7),Z5495,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R Z6804 u116 116),Z1753,Z1753⟩,⟨Z2561,(R (R Z7764 u28 28) u116 116),Z2561,Z2561⟩,Z3691⟩,⟨⟨(R u29 Z1032 29),(R (R Z5798 u48 48) u112 112),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1920 u69 69),Z6938,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u126 Z2806 126),(R (R Z4912 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5117 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z6252,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2154,Z7239,Z2154,Z2154⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u12 Z547 12),Z5268,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1614,Z6608,Z1614,Z1614⟩,⟨Z2339,Z7533,Z2339,Z2339⟩,Z3447⟩,⟨⟨Z772,(R (R Z5632 u48 48) u112 112),Z772,Z772⟩,⟨(R u99 Z1799 99),Z6850,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7809,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3756⟩,⟨⟨Z1089,Z5894,Z1089,Z1089⟩,⟨Z1951,(R Z6990 u116 116),Z1951,Z1951⟩,(R u120 Z2855 120),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5000,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R Z6024 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z7071 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z5144 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,Z6356,Z1385,Z1385⟩,⟨Z2221,Z7303,Z2221,Z2221⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z647 u69 69),Z5435,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1677 1),(R Z6733 u74 74),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2396 u112 112),(R Z7646 u28 28),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3546⟩,⟨⟨(R u65 Z849 65),Z5713,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z6880,Z1838,Z1838⟩,(R (R Z2691 u20 20) u56 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5034,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R Z6104 u74 74),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,(R Z7122 u74 74),Z2031,Z2031⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z386,(R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112),Z386,Z386⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z6456 u28 28),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u12 Z2252 12),(R Z7444 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3339⟩,⟨⟨(R Z702 u94 94),Z5471,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,Z6771,Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z7728 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5768 u48 48) u112 112),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1893 u5 5),(R (R Z6899 u74 74) u116 116),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2767,Z3879⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5069 u20 20) u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1229 u84 84),Z6192,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2089 57),(R (R Z7168 u74 74) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u12 Z499 12),Z5243,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6548 u28 28),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2304,(R Z7484 u116 116),Z2304,Z2304⟩,Z3385⟩,⟨⟨(R u71 Z739 71),(R (R Z5601 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z6823,Z1757,Z1757⟩,⟨Z2581,Z7773,Z2581,Z2581⟩,Z3710⟩,⟨⟨Z1053,Z5812,Z1053,Z1053⟩,⟨Z1924,Z6953,Z1924,Z1924⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5121 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,Z6272,Z1358,Z1358⟩,⟨Z2164,(R Z7251 u28 28),Z2164,Z2164⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u12 Z553 12),Z5273,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6668 u116 116),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2346,Z7563,Z2346,Z2346⟩,Z3489⟩,⟨⟨(R Z805 u76 76),Z5639,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 Z1808 99),(R Z6854 u116 116),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2626,(R Z7813 u116 116),Z2626,Z2626⟩,Z3778⟩,⟨⟨Z1102,Z5956,Z1102,Z1102⟩,⟨Z1955,Z7010,Z1955,Z1955⟩,Z2864,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5008,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z6036,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z7076 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z343 7),(R (R Z5152 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,Z6392,Z1391,Z1391⟩,⟨(R u99 Z2226 99),Z7347,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u126 Z3303 126)⟩,⟨⟨Z652,Z5439,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z6742 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2417 63),Z7673,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3572⟩,⟨⟨(R u65 Z856 65),(R (R Z5725 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1849 99),(R Z6886 u74 74),(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2723,Z3861⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5040 u48 48) u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1184,(R Z6124 u74 74),Z1184,Z1184⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7133 u28 28) u74 74),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u1 Z398 1),(R (R Z5181 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6472,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u12 Z2262 12),(R Z7449 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3353⟩,⟨⟨(R u7 Z707 7),Z5479,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R Z6777 u116 116),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z7738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨Z958,Z5775,Z958,Z958⟩,⟨Z1899,Z6912,Z1899,Z1899⟩,(R u62 Z2777 62),Z3883⟩⟩,⟨⟨⟨Z289,(R (R Z5094 u20 20) u84 84),Z289,Z289⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6216,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2117 121),Z7193,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3092 u64 64)⟩,⟨⟨Z532,(R (R Z5251 u48 48) u112 112),Z532,Z532⟩,⟨(R Z1600 u93 93),(R Z6568 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2320 u61 61),Z7506,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3413⟩,⟨⟨(R u71 Z746 71),Z5612,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z6833,Z1761,Z1761⟩,⟨Z2586,Z7784,Z2586,Z2586⟩,Z3722⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R (R Z5821 u48 48) u112 112),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z1928,(R Z6969 u116 116),Z1928,Z1928⟩,Z2825,Z4924⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5128 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,Z6292,Z1369,Z1369⟩,⟨(R (R Z2185 u74 74) u122 122),Z7262,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u12 Z561 12),Z5288,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1639,Z6692,Z1639,Z1639⟩,⟨(R u62 Z2356 62),(R Z7591 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3501⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5665 u48 48) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6860,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2652,Z7837,Z2652,Z2652⟩,Z3795⟩,⟨⟨Z1114,Z5972,Z1114,Z1114⟩,⟨Z1962,(R Z7038 u74 74),Z1962,Z1962⟩,(R u120 Z2912 120),Z4964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33195 ok33195)
