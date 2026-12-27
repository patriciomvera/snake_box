import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s24990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128652189450280) (lf 90117) (lf 90117)) (node (lf 8633913990596238000266) (lf 8634085127377715462188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523156041) (lf 7453340374375221149722) (lf 44535523156041) (lf 44535523156041)) (lf 15973843120)) (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 9150539935839179931724) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 882806693175001126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 1252047979033116695) (lf 125359358771296) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325087) (lf 7969732107153134878732) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 7453367415764194721854) (lf 15101321423) (lf 15101321423)) (lf 3244351)) (node (node (lf 15100813469) (lf 900814488306286632) (lf 15100813469) (lf 15100813469)) (node (lf 127008023044291) (lf 909835981346619412) (lf 127008023044291) (lf 127008023044291)) (lf 131407143526599) (lf 3539321))) (node (node (node (lf 1204359) (lf 1008906381149601846) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 8486421108292781178934) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 7453250305681208459296) (lf 14295916739) (lf 14295916739)) (lf 2023543)) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503480342) (lf 9150611997831264501844) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622509769) (lf 7969903258232626429990) (lf 123709622509769) (lf 123709622509769)) (lf 3293461)) (node (node (lf 12550643867) (lf 6862963500321660567580) (lf 12550643867) (lf 12550643867)) (node (lf 6644359235) (lf 909828289194442764) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179297) (lf 8191327254005001420868) (lf 123710025179297) (lf 123710025179297)) (lf 3457357)) (node (node (lf 15235113123) (lf 918844280247222312) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 720658409120333846) (lf 13490512069) (lf 13490512069)) (lf 61030211084331) (lf 9060024331))) (node (node (node (lf 2483134469) (lf 1008916277022687304) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 8633977048683239768122) (lf 7449600047) (lf 7449600047)) (node (lf 120960574963908) (lf 7453232293481722200100) (lf 120960574963908) (lf 120960574963908)) (lf 1117028512710705334)) (node (node (lf 3288473613) (lf 112162668904506) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 765688905285664780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005339) (lf 909828291610361904) (lf 14967005339) (lf 14967005339)) (lf 3277089)) (node (node (lf 120956816408716) (lf 7822257242551085383708) (lf 120956816408716) (lf 120956816408716)) (node (lf 55531042086981) (lf 747682203089190932) (lf 55531042086981) (lf 55531042086981)) (lf 15369789603) (lf 3490145)) (node (node (lf 56628540153895) (lf 7527091331768779194412) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 891813891356016662) (lf 44535388921869) (lf 44535388921869)) (lf 1062978719843958954) (lf 14228217940))) (node (node (node (lf 221195) (lf 1053965467436007520) (lf 221195) (lf 221195)) (node (lf 1369121227842846736) (lf 8265060189303468556360) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881943) (lf 7305766427282834440228) (lf 122610110881943) (lf 122610110881943)) (lf 7449862207)) (node (node (lf 10403111059) (lf 116561923440716) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454634) (lf 6125012663782550487052) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810645) (lf 891817192172601406) (lf 1810645) (lf 1810645)) (lf 3326251)) (node (node (lf 14966595743) (lf 8486421093999130017820) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 909818389160312852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1062975421309026468) (lf 3309935)) (node (node (lf 1333091880732508196) (lf 8486403088396713525292) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465227) (lf 7010483408616565243930) (lf 5436465227) (lf 5436465227)) (lf 15906676941) (lf 918820095219302428)))) (node (node (node (node (lf 155659) (lf 837764098019508268) (lf 155659) (lf 155659)) (node (lf 33538393350187) (lf 8634112148975479734316) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750363153) (lf 891797393983979546) (lf 53331750363153) (lf 53331750363153)) (lf 811091)) (node (node (lf 7527046286980976582794) (lf 12482723880) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1507506) (lf 8486511192379956658252) (lf 1507506) (lf 1507506)) (node (lf 66526426882133) (lf 972878685722574886) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 963857191810515078) (lf 128658162139236) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819308705) (lf 747674509326467084) (lf 12819308705) (lf 12819308705)) (node (lf 1008928926440472734) (lf 891817185193279550) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3547567)) (node (node (lf 2617548835) (lf 1008900880973791272) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 1071965570347876372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 135805189808295) (lf 3391869))) (node (node (node (lf 1335435) (lf 1053942377691824182) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 8412679167994082541622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 891813892027105312) (lf 14430134419) (lf 14430134419)) (lf 8121147447)) (node (node (lf 1433739) (lf 123156845821996) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 76973665845260) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 8191327237512327004198) (lf 136904298930389) (lf 136904298930389)) (lf 3277079)) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 7453340366678639755276) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062240) (lf 8191327255104513048646) (lf 123709958062240) (lf 123709958062240)) (lf 3342673)) (node (node (lf 10773348921001831055364) (lf 1117002666804314152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 7453223278585886048278) (lf 1663051) (lf 1663051)) (lf 61030076801099) (lf 1105960))) (node (node (node (lf 13221798021) (lf 1026932874555457612) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 8486421110491804434490) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 7305676355290286866468) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264583256)) (node (node (lf 3288604689) (lf 125356808634426) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 882782497342128140) (lf 16711622839) (lf 16711622839)) (node (lf 122060556353690) (lf 7305766433879904206896) (lf 122060556353690) (lf 122060556353690)) (lf 3162407)) (node (node (lf 2214846487) (lf 8633913981795782049820) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 909811792090447892) (lf 125908377182403) (lf 125908377182403)) (lf 15772442819) (lf 3424613)) (node (node (lf 10847144912193109426215) (lf 7379535393577343860780) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100344827939109294114897932) (lf 7453340372176197894166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315742797) (lf 15301927012))) (node (node (node (lf 1269899) (lf 1117018061242564708) (lf 1269899) (lf 1269899)) (node (lf 1450157) (lf 8412670170690432434248) (lf 1450157) (lf 1450157)) (node (lf 122609976631495) (lf 7453376408669798318116) (lf 122609976631495) (lf 122609976631495)) (lf 3162371)) (node (node (lf 14161240211) (lf 136353133035596) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 7010456379322219577356) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 891820490707484740) (lf 15101305037) (lf 15101305037)) (lf 3178801)) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 101166478606356) (lf 47833655337027) (lf 47833655337027)) (lf 65427854647335) (lf 3391859)) (node (node (lf 90067113590792198824411146) (lf 8265060173910305767468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 6272631660065350516762) (lf 5302214727) (lf 5302214727)) (lf 7449960551) (lf 1026906486276390940)))) (node (node (node (node (lf 548883) (lf 1008900883591462956) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 7822320307239519846454) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 8191264180520473935898) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023603)) (node (node (lf 647185) (lf 14362001448) (lf 647185) (lf 647185)) (node (lf 34638307680295) (lf 8634103159368411021388) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 7305793449980110340134) (lf 53332287332425) (lf 53332287332425)) (lf 3211535)) (node (node (lf 1269787) (lf 774704900767809564) (lf 1269787) (lf 1269787)) (node (lf 12752191648) (lf 7305676342096147333132) (lf 12752191648) (lf 12752191648)) (node (lf 53332555735073) (lf 8781560010671462629438) (lf 53332555735073) (lf 53332555735073)) (lf 3227975)) (node (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 118753162035220) (lf 44535120453701) (lf 44535120453701)) (lf 2040039) (lf 3506557))) (node (node (node (lf 1597603) (lf 963872584167505978) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 8486511180285328752694) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632900) (lf 7305793446681575456800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986798647)) (node (node (lf 1695879) (lf 102266795671606) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 909818392046288934) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008925627905638600) (lf 7969786166841337839658) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3195163)) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 7969876222341210996748) (lf 15235342531) (lf 15235342531)) (lf 7181475939) (lf 3490135)) (node (node (lf 15369347237) (lf 1026932871938015272) (lf 15369347237) (lf 15369347237)) (node (lf 12175328513094859710474) (lf 747680006884605974) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 130307900334251) (lf 11543863340))) (node (node (node (lf 1630343) (lf 963886877818667092) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 9150539925943575281722) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7010555471708161441828) (lf 52232641372183) (lf 52232641372183)) (lf 136905708208312)) (node (node (lf 11879456909) (lf 112163608428616) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 972854491231715340) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 882802289357127728) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 4228112411) (lf 8265042150715703230492) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 855771894291628052) (lf 117111478853765) (lf 117111478853765)) (lf 13134604257418382426148) (lf 3408231)) (node (node (lf 1035923583015338118) (lf 8486340038001930223660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 891795194960723990) (lf 121509793800333) (lf 121509793800333)) (lf 7315497005) (lf 15704612970))) (node (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 8634085142770878251080) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 999889283538616356) (lf 122609976533143) (lf 122609976533143)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 126458065109076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576148527) (lf 6272613637970259607564) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 108863999836230) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 53328528793629) (lf 8412679153700431380508) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687899719) (lf 96762392346644) (lf 56630687899719) (lf 56630687899719)) (lf 15504007367) (lf 3539315)) (node (node (lf 102816082665643) (lf 9150503889449974857772) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 6272640667264605274138) (lf 7449731143) (lf 7449731143)) (lf 16040943823) (lf 100059182333963)))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 9150485880549023481910) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 7453232291282698944544) (lf 5839151171) (lf 5839151171)) (lf 135255098540210)) (node (node (lf 647215) (lf 15704342568) (lf 647215) (lf 647215)) (node (lf 65424633159703) (lf 8486511196778003169364) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438565960) (lf 7453376409769309945894) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326223)) (node (node (lf 10404224882845128286218) (lf 954848888546983964) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4765294659) (lf 7305703363693911605260) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 7969903274725300846660) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195211)) (node (node (lf 11476983971) (lf 918836583665713192) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 7453178242589612261398) (lf 5436416069) (lf 5436416069)) (lf 1876169) (lf 3408255))) (node (node (node (lf 172037) (lf 1053944576715079738) (lf 172037) (lf 172037)) (node (lf 4228243499) (lf 7822320309438543102010) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 909815091028377632) (lf 121510599237829) (lf 121510599237829)) (lf 16712130743)) (node (node (lf 7600842271574581133446) (lf 125356540198966) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 693631310173995020) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554312) (lf 891806190077001770) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326235)) (node (node (lf 121506840682637) (lf 8264961085922410414108) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 693636807732150292) (lf 55531042021443) (lf 55531042021443)) (lf 7181459523) (lf 3342687)) (node (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 7453250300183650320406) (lf 15772246211) (lf 15772246211)) (lf 129207851638955) (lf 12483387450))) (node (node (node (lf 1188989886728896516) (lf 1117009265149542484) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1450033) (lf 8634103149472806371386) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 855785095276511268) (lf 119311441748167) (lf 119311441748167)) (lf 761917)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 7305586270103599759372) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241820749) (lf 7969885249331675054128) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 6375858207) (lf 9150485866255372320796) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 891802890870751252) (lf 125908377182341) (lf 125908377182341)) (lf 15369789605) (lf 3391851)) (node (node (lf 26940786663461) (lf 7822320301741961707564) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 999881586957221910) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15906726061) (lf 85771235426332))) (node (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 8265096220299510841420) (lf 1466515) (lf 1466515)) (node (lf 8191327264458147414166) (lf 828759099599880230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3383707)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 720652911562194956) (lf 4228309023) (lf 4228309023)) (node (lf 53332690001951) (lf 1071967774337515594) (lf 53332690001951) (lf 53332690001951)) (lf 3391803)) (node (node (lf 1297089471455674384) (lf 8486529180390187106332) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736550504854519879) (lf 909831583300042772) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 16040911015) (lf 3424633)) (node (node (lf 129205167055019) (lf 8634031084182186917932) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 7010528444612839030810) (lf 16040714443) (lf 16040714443)) (lf 1076488969238724782) (lf 116557292929064))))) (node (node (node (node (node (lf 155653) (lf 136348502523944) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 8486529189186280128556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 7305793443383040573466) (lf 53331750412365) (lf 53331750412365)) (lf 974947)) (node (node (lf 6346382602072256233604) (lf 136349911810076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 8265105227498765598796) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 891813892429758502) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 10256777044239291965458) (lf 126458870415456) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015911309471) (lf 828753600296828940) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162959) (lf 882809985938522174) (lf 123710025162959) (lf 123710025162959)) (lf 3277119)) (node (node (lf 15100813457) (lf 918828887084204072) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 108857020432404) (lf 127008023109831) (lf 127008023109831)) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 1335431) (lf 1008906381418037302) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 8633995060882726027318) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7305703374689027883040) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 8634112170965712289876) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 8191264187117543702566) (lf 136904298930391) (lf 136904298930391)) (lf 3162391)) (node (node (lf 12550660251) (lf 7379472334386467536924) (lf 12550660251) (lf 12550660251)) (node (lf 97322144410151951708749891) (lf 101164465651724) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890961569) (lf 8781623064364780814404) (lf 123709890961569) (lf 123709890961569)) (lf 3178833)) (node (node (lf 1351717) (lf 954873077803057192) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 6272631657866327261206) (lf 14564270279) (lf 14564270279)) (lf 59930565173323) (lf 100064618266635))) (node (node (node (lf 4630683653) (lf 1117002668079775816) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 7822338323837052616762) (lf 11879702699) (lf 11879702699)) (node (lf 120960776315076) (lf 7969741127546529169444) (lf 120960776315076) (lf 120960776315076)) (lf 2039929)) (node (node (lf 270353) (lf 116560715481146) (lf 270353) (lf 270353)) (node (lf 9076626847213796245654) (lf 792710503452540940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966939803) (lf 101166881570864) (lf 14966939803) (lf 14966939803)) (lf 3293473)) (node (node (lf 120957017759884) (lf 8264979100320919928860) (lf 120957017759884) (lf 120957017759884)) (node (lf 117111478853827) (lf 765696601867108372) (lf 117111478853827) (lf 117111478853827)) (lf 15772475619) (lf 3514795)) (node (node (lf 56628540203047) (lf 7822239236948668891180) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 909828289865531414) (lf 42336231399437) (lf 42336231399437)) (lf 1071985919098699946) (lf 14362402902))) (node (node (node (lf 352267) (lf 1117015861950873696) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 8486421118188385828936) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 7453340379872779288612) (lf 135804250415303) (lf 135804250415303)) (lf 210014640652382)) (node (node (lf 12013723795) (lf 123158993305676) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 6272586616372495335436) (lf 104466155454618) (lf 104466155454618)) (node (lf 1810637) (lf 909831590682116158) (lf 1810637) (lf 1810637)) (lf 3391789)) (node (node (lf 10671579287) (lf 8633995046589074866204) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 91264834125844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892455) (lf 3342703)) (node (node (lf 1400875) (lf 8633977040986658373676) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 7305631313796454940698) (lf 5436465223) (lf 5436465223)) (lf 15906676909) (lf 954848892238331932)))) (node (node (node (node (lf 286731) (lf 918828891312324652) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 7379535399074901999670) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 7969885237237047148570) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13651122103079349665842)) (node (node (lf 7527046286980775231620) (lf 13422362664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1458340) (lf 8634085144969901506636) (lf 1458340) (lf 1458340)) (node (lf 53332287348809) (lf 1071957877524906022) (lf 53332287348809) (lf 53332287348809)) (lf 3244301)) (node (node (lf 963870385950048390) (lf 136354743648356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819243169) (lf 7969741114352389636108) (lf 12819243169) (lf 12819243169)) (node (lf 1843297) (lf 7969885257028256448574) (lf 1843297) (lf 1843297)) (lf 3457347)) (node (node (lf 2885984291) (lf 1026915279751708712) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489772093574) (lf 111056043720724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 9076870067985174806694) (lf 3416479))) (node (node (node (lf 1597579) (lf 1116992772475125814) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 8486466144289054965814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728707) (lf 909828290536620064) (lf 1728707) (lf 1728707)) (lf 974951)) (node (node (lf 1695883) (lf 125355869110316) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 891789699885613068) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026697) (lf 828759099868315690) (lf 136903762026697) (lf 136903762026697)) (lf 3293463)) (node (node (lf 18143888236565) (lf 8486276978811053899804) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 7305793435686459179020) (lf 15235326147) (lf 15235326147)) (node (lf 123709823844512) (lf 999917870841004112) (lf 123709823844512) (lf 123709823844512)) (lf 3391829)) (node (node (lf 11611185315) (lf 954875276826345512) (lf 11611185315) (lf 11611185315)) (node (lf 58829174300739) (lf 738672807629848598) (lf 58829174300739) (lf 58829174300739)) (lf 61030076604459) (lf 327691))) (node (node (node (lf 107763146522757) (lf 1053954470104891403) (lf 107763146522757) (lf 107763146522757)) (node (lf 11745452199) (lf 8633995063081749282874) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 7453250307880231714852) (lf 48934106488855) (lf 48934106488855)) (lf 206716307144792)) (node (node (lf 5436088337) (lf 126456320278586) (lf 5436088337) (lf 5436088337)) (node (lf 2039993) (lf 891789696731086860) (lf 2039993) (lf 2039993)) (node (lf 122060556288154) (lf 7453340386469849055280) (lf 122060556288154) (lf 122060556288154)) (lf 3211559)) (node (node (lf 4228128799) (lf 9150422815860589019164) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 972862187813158932) (lf 117111747322053) (lf 117111747322053)) (lf 15772442787) (lf 3457381)) (node (node (lf 10847144912193109418018) (lf 7527109346167288709164) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121509793849541) (lf 7305793441184017317910) (lf 121509793849541) (lf 121509793849541)) (lf 7315742765) (lf 15436144742))) (node (node (node (lf 1400971) (lf 1117021359777448042) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 8634031099575349706824) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 891802891542118436) (lf 122609976631447) (lf 122609976631447)) (lf 3187075)) (node (node (lf 945853788618670227) (lf 117661971955796) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4094124061) (lf 7305604284502109274124) (lf 4094124061) (lf 4094124061)) (node (lf 15101304989) (lf 909834889216999492) (lf 15101304989) (lf 15101304989)) (lf 3211569)) (node (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 909820588183601172) (lf 56629748359235) (lf 56629748359235)) (lf 13208400242012121219110) (lf 3424627)) (node (node (lf 90068884478223274941366282) (lf 8412634126500250615852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 6493992588950267789338) (lf 6375989323) (lf 6375989323)) (lf 7449927759) (lf 1053928084040663068)))) (node (node (node (node (lf 548899) (lf 1008900883859898412) (lf 548899) (lf 548899)) (node (lf 90673421238059478307651620) (lf 7896107283534492270646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 7453223284083444187168) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 385035) (lf 15033172008) (lf 385035) (lf 385035)) (node (lf 30239992635415) (lf 9150611993433217990732) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 7453367402570055188518) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 32437673631771) (lf 837755296490520604) (lf 32437673631771) (lf 32437673631771)) (node (lf 12752126112) (lf 7453250294686092181516) (lf 12752126112) (lf 12752126112)) (node (lf 53332287299617) (lf 972881979022901310) (lf 53332287299617) (lf 53332287299617)) (lf 3260743)) (node (node (lf 11476967587) (lf 837769590141796392) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 122052099571732) (lf 4899528773) (lf 4899528773)) (lf 1892553) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 1008908580441292858) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632852) (lf 882793493264105504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986667575)) (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (node (lf 100617327796375) (lf 909831586185822270) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570708) (lf 855785095679164458) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244315)) (node (node (lf 51129505521685) (lf 7379517370382741323804) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235375299) (lf 7453376395475658784780) (lf 15235375299) (lf 15235375299)) (lf 6778806339) (lf 3178841)) (node (node (lf 125905692565637) (lf 1035940071326973992) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 7969741119849947774998) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407411962059) (lf 12214919222))) (node (node (node (lf 4899282961) (lf 1008922874092453972) (lf 4899282961) (lf 4899282961)) (node (lf 16040452263) (lf 9150548933142830039098) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 7305703376888051138596) (lf 65426780905495) (lf 65426780905495)) (lf 958557)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 999876089398591500) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321749) (lf 7969876242132420296752) (lf 6510321749) (lf 6510321749)) (lf 3326247)) (node (node (lf 6375596059) (lf 8412616103305648078876) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 909815090625380372) (lf 125908377247941) (lf 125908377247941)) (lf 13134604253569890156580) (lf 3457383)) (node (node (lf 1035927981061849222) (lf 8633913990591875072044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 7969885235038023893014) (lf 130305886822541) (lf 130305886822541)) (lf 1941739) (lf 16644104312))) (node (node (node (lf 80999653353768227677749252) (lf 102265050841116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 8634103157169387765832) (lf 1499315) (lf 1499315)) (node (lf 135804653068439) (lf 6494019617145101828134) (lf 135804653068439) (lf 135804653068439)) (lf 3350935)) (node (node (lf 1243039678052057092) (lf 128657088397396) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638576148511) (lf 7010483400919983849484) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 972886383511928902) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 1297054836638056464) (lf 8412724189696705167388) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630151012419) (lf 108863999754260) (lf 56630151012419) (lf 56630151012419)) (lf 15504007335) (lf 3252619)) (node (node (lf 129204361732267) (lf 8265096202707324796972) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 7453232287984164061210) (lf 7449862223) (lf 7449862223)) (lf 16040943791) (lf 100064886702120)))) (node (node (node (node (lf 1204357) (lf 837769595577647158) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 7822338321638029361206) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 747685504442744864) (lf 5839151123) (lf 5839151123)) (lf 991349)) (node (node (lf 9961593105864873607178) (lf 16643981352) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11437260579116744491030) (lf 8634085149367948017748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509781) (lf 891803991053746214) (lf 123709622509781) (lf 123709622509781)) (lf 3178773)) (node (node (lf 10404224882845061103626) (lf 1026906483658653724) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033730115) (lf 7453277316283856453644) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738332016672) (lf 972885277557784644) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244363)) (node (node (lf 12013854883) (lf 954865381221548072) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 6125039690877872898070) (lf 5973286981) (lf 5973286981)) (lf 2040009) (lf 3441023))) (node (node (node (lf 303109) (lf 963880280480464968) (lf 303109) (lf 303109)) (node (lf 7449468971) (lf 7896107285733515526202) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217476) (lf 6272640672762163413028) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577781975)) (node (node (lf 1187857) (lf 128655075131446) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 720652908340871180) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967087259) (lf 7969885246033140170794) (lf 14967087259) (lf 14967087259)) (lf 3178785)) (node (node (lf 87971467575436) (lf 8412535038512355262492) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734412161093) (lf 891795194289242132) (lf 46734412161093) (lf 46734412161093)) (lf 15504023779) (lf 3375457)) (node (node (lf 30239321546787) (lf 1035951066443415592) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634004080183119200394) (lf 7305703369191469744150) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1071986469458690250) (lf 13422878792))) (node (node (node (lf 145140367032336) (lf 1026943869403299936) (lf 145140367032336) (lf 145140367032336)) (node (lf 11215841098488869093392) (lf 8634112156672061128762) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 882806693040783396) (lf 119311441748119) (lf 119311441748119)) (lf 1711431637323710524)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 7453160222693544607756) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 909823887121399856) (lf 6241820701) (lf 6241820701)) (lf 3244331)) (node (node (lf 10805829787) (lf 7822338307344378200092) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 909817289648668692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676933) (lf 3162479)) (node (node (lf 2751782949) (lf 7896107278036934131756) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097464460) (lf 6125039693076896153626) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1941733) (lf 774704907143184412))) (node (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856883) (lf 8412670172889455689804) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 7305703377987562766374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 1252030385236402194) (lf 126458199326806) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11732412989545260630046) (lf 7969714092754625363980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338127) (lf 118759604551760) (lf 6510338127) (lf 6510338127)) (lf 3440955)) (node (node (lf 10805829789) (lf 8634103132980131954716) (lf 10805829789) (lf 10805829789)) (node (lf 12027736550504854511682) (lf 891820483057057812) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577781959) (lf 3449251)) (node (node (lf 129205167022243) (lf 8412679162496524402732) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 7453250302382673575962) (lf 14966972615) (lf 14966972615)) (lf 1958125) (lf 123154362794024))))) (node (node (node (node (node (lf 286725) (lf 136348770959400) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 8634103141776224976940) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 7969876230037792391194) (lf 53331750412361) (lf 53331750412361)) (lf 974931)) (node (node (lf 7526974222789667537028) (lf 11543085096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606373) (lf 8634040108973627719756) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348821) (lf 909828290939273254) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (node (lf 860289795624386718) (lf 7305658327697637818380) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 7969876249829001691198) (lf 123710025162911) (lf 123710025162911)) (lf 3309887)) (node (node (lf 1008894837821505680) (lf 954857684640038952) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7896134315035445444742) (lf 972886377069330452) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 135805726941383) (lf 3219847))) (node (node (node (lf 1597575) (lf 1026920779927552054) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 8265096208204882935862) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761491) (lf 7453277327278972731424) (lf 1761491) (lf 1761491)) (lf 8121147495)) (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 9150639020528540401750) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043081) (lf 972868784883367974) (lf 136903762043081) (lf 136903762043081)) (lf 3211543)) (node (node (lf 12550627475) (lf 7527046286976412385308) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 7231979437793722482700) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095064) (lf 972886377069412422) (lf 123709958095064) (lf 123709958095064)) (lf 3211601)) (node (node (lf 55528357437477) (lf 1008916274136809512) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270277) (lf 828752501456273430) (lf 14564270277) (lf 14564270277)) (lf 59930565173291) (lf 10470088732))) (node (node (node (lf 11074117765) (lf 954875280517398604) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 8265060181606887161914) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 6494019616045590200356) (lf 1761367) (lf 1761367)) (lf 1693419988264583256)) (node (node (lf 401425) (lf 117660227125306) (lf 401425) (lf 401425)) (node (lf 9076653869361651826838) (lf 101164465160204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161633435) (lf 972878686393663536) (lf 14161633435) (lf 14161633435)) (lf 3195173)) (node (node (lf 1302559) (lf 8412553052910864777244) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 101165404733460) (lf 117111747289283) (lf 117111747289283)) (lf 15504007363) (lf 3375461)) (node (node (lf 10846928735012546469922) (lf 8412535047308448284716) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535388872717) (lf 101165136740374) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 14362435670))) (node (node (node (lf 614411) (lf 1117015862219309152) (lf 614411) (lf 614411)) (node (lf 1450159) (lf 8633995070778330677320) (lf 1450159) (lf 1450159)) (node (lf 119311441649815) (lf 7453367401470543560740) (lf 119311441649815) (lf 119311441649815)) (lf 210014640652350)) (node (node (lf 14161207443) (lf 125358016593996) (lf 14161207443) (lf 14161207443)) (node (lf 102816283967642) (lf 6493947545257412608012) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810589) (lf 972881985465417790) (lf 1810589) (lf 1810589)) (lf 3457325)) (node (node (lf 12819095707) (lf 9150503880653881835548) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 972868784883023892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 56631493189671) (lf 3482023)) (node (node (lf 32438613270563) (lf 9150485875051465343020) (lf 32438613270563) (lf 32438613270563)) (node (lf 6376005711) (lf 7453205266386399789082) (lf 6376005711) (lf 6376005711)) (lf 15906480301) (lf 1008892087498440732)))) (node (node (node (node (lf 548875) (lf 954857688331354156) (lf 548875) (lf 548875)) (node (lf 59926672416811) (lf 8412553067204515938358) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396576851988690042896) (lf 909811792493494298) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023651)) (node (node (lf 253969) (lf 13690830888) (lf 253969) (lf 253969)) (node (lf 1507492) (lf 9150593979034708475980) (lf 1507492) (lf 1507492)) (node (lf 66526963769431) (lf 7305766428382346068006) (lf 66526963769431) (lf 66526963769431)) (lf 3293453)) (node (node (lf 963870386419851398) (lf 136354877866086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416589985) (lf 828755799320117260) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 909831583702794302) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 999910174259494932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1892581) (lf 3441021))) (node (node (node (lf 1335443) (lf 918836587893719098) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 9150548930943806783542) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 7305766425083811184672) (lf 1728659) (lf 1728659)) (lf 974935)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 765696606900404250) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 7305703380186586021930) (lf 136904298930377) (lf 136904298930377)) (lf 3326231)) (node (node (lf 18143888236557) (lf 8633850931400998748188) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 7453367388276404027404) (lf 13624729795) (lf 13624729795)) (lf 1859683) (lf 3490133)) (node (node (lf 15369281699) (lf 963882476215304232) (lf 15369281699) (lf 15369281699)) (node (lf 12175202411205714526218) (lf 7305658333195195957270) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13355938164705535475754) (lf 1138728))) (node (node (node (lf 1237127) (lf 1053954472319729740) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 8265096210403906191418) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 7969759141945038684196) (lf 52232641470535) (lf 52232641470535)) (lf 16712130777)) (node (node (lf 5436219409) (lf 128655343566906) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 909804095509004300) (lf 1531963) (lf 1531963)) (node (lf 120960373571738) (lf 7305793455477668479024) (lf 120960373571738) (lf 120960373571738)) (lf 3227943)) (node (node (lf 6375612447) (lf 7527172387765978988572) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342661) (lf 747685501624123412) (lf 112713432342661) (lf 112713432342661)) (lf 1876069) (lf 3506533)) (node (node (lf 127005875298467) (lf 7822257251347178405932) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 882787995705966614) (lf 130305886871749) (lf 130305886871749)) (lf 7315693645) (lf 15435874315))) (node (node (node (lf 1663115) (lf 10469310492) (lf 1663115) (lf 1663115)) (node (lf 1450129) (lf 8412679177889687191624) (lf 1450129) (lf 1450129)) (node (lf 118211661586583) (lf 7969885242734605287460) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 46731190509587) (lf 123159530176596) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 7453178237092054122508) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 107764488208452) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 14966841503) (lf 8634031075386093895708) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 891809487940616212) (lf 47834058006599) (lf 47834058006599)) (lf 13208400238163494748198) (lf 3473779)) (node (node (lf 90068884532267570048622602) (lf 8486421102795223040044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 7305649328194964455450) (lf 7449731147) (lf 7449731147)) (lf 13503516619794991923246) (lf 1116978478555529244)))) (node (node (node (node (lf 9518817198302440800260) (lf 1026915282369413164) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 90673421238059478307602444) (lf 8265042165009354391606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 738678305187987488) (lf 5839167571) (lf 5839167571)) (lf 1859763)) (node (node (lf 385055) (lf 15301640232) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 8634112166567665778764) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 882796791798988838) (lf 66526426865737) (lf 66526426865737)) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 900805692213231644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12349472928) (lf 7969759128750899150860) (lf 12349472928) (lf 12349472928)) (node (lf 12986944728738600517712) (lf 891820483728162884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293511)) (node (node (lf 12013838499) (lf 1008906378532012072) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 5903651740395191353366) (lf 5436416071) (lf 5436416071)) (lf 16711999689) (lf 3359103))) (node (node (node (lf 1089541) (lf 1026922978950807610) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 8634112154473037873206) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 7969876233336327274528) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130791)) (node (node (lf 1695903) (lf 112162400469046) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 107759991914564) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117012018962530504) (lf 909828291207708714) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277083)) (node (node (lf 121506840682651) (lf 7527091322972686172188) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 891789697402585100) (lf 1613893) (lf 1613893)) (lf 7181492323) (lf 3162463)) (node (node (lf 15369281669) (lf 1053954470104891432) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 8191102048734865047574) (lf 13893214411) (lf 13893214411)) (lf 131407411962027) (lf 12214951990))) (node (node (node (lf 145138219352068) (lf 1026937272601968724) (lf 145138219352068) (lf 145138219352068)) (node (lf 16040583343) (lf 9150593969139103825978) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 7453277329477995986980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 893021)) (node (node (lf 96767761850508) (lf 117661166649416) (lf 96767761850508) (lf 96767761850508)) (node (lf 11584834534455804051498) (lf 1071933684510261260) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510321741) (lf 7453376415266868084784) (lf 6510321741) (lf 6510321741)) (lf 3457321)) (node (node (lf 4228112407) (lf 8486403079600620503068) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 87966299193364) (lf 117111747289221) (lf 117111747289221)) (lf 107598678076771388835266596) (lf 3539303)) (node (node (lf 1035927981531652230) (lf 9150422824656682041388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097464516) (lf 8191246163922941165590) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906726117) (lf 16643981323))) (node (node (node (lf 81000833945388945089052676) (lf 109961632350236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 9150611991234194735176) (lf 1532083) (lf 1532083)) (node (lf 135804116066455) (lf 828755801064947750) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 7305631306099873546252) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001999) (lf 999907981276201030) (lf 53332690001999) (lf 53332690001999)) (lf 3522871)) (node (node (lf 10625756950164884652048) (lf 8634085118581622439964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027664488512367419458) (lf 111063023042580) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 16577847527) (lf 3375481)) (node (node (lf 129205167038635) (lf 8412670155297269645356) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 6494019610548032061466) (lf 13893198023) (lf 13893198023)) (lf 16040911055) (lf 102263909990440)))) (node (node (node (node (lf 1335429) (lf 954863185889493046) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 8265060179407863906358) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 7969741125347505913888) (lf 14430150867) (lf 14430150867)) (lf 958565)) (node (node (lf 1187979) (lf 100067101294636) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 9150593983432754987092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764553) (lf 7969885243834116915238) (lf 119311441764553) (lf 119311441764553)) (lf 3195157)) (node (node (lf 102815008792731) (lf 1035913683047612444) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 7969786150348663422988) (lf 5033746499) (lf 5033746499)) (node (lf 12986944727638820388896) (lf 999906875724660804) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342667)) (node (node (lf 15235080355) (lf 1008908577555300392) (lf 15235080355) (lf 15235080355)) (node (lf 5973352521) (lf 7305631311597431685142) (lf 5973352521) (lf 5973352521)) (lf 136354878750920) (lf 3473791))) (node (node (node (lf 565253) (lf 1008916276754251848) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 8265042167208377647162) (lf 4228243495) (lf 4228243495)) (node (lf 120960776315090) (lf 828753601907441700) (lf 120960776315090) (lf 120960776315090)) (lf 16577781943)) (node (node (lf 139277) (lf 136351656640566) (lf 139277) (lf 139277)) (node (lf 7010591510958326464662) (lf 738667307118788620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832722075) (lf 909820588586516522) (lf 14832722075) (lf 14832722075)) (lf 3211553)) (node (node (lf 120957017759898) (lf 7379535384781250838556) (lf 120957017759898) (lf 120957017759898)) (node (lf 55530505183301) (lf 909809593067159572) (lf 55530505183301) (lf 55530505183301)) (lf 15772459235) (lf 3408225)) (node (node (lf 30239724216359) (lf 6863008545114027376684) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 7453277321781414592534) (lf 1679437) (lf 1679437)) (lf 1071986469458690218) (lf 13691314252))) (node (node (node (lf 1138699) (lf 1026943869671735392) (lf 1138699) (lf 1138699)) (node (lf 11215841098488869093392) (lf 7822338331533634011208) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 909828290805055524) (lf 122610110881991) (lf 122610110881991)) (lf 1941725)) (node (node (lf 3422724115) (lf 128656283091016) (lf 3422724115) (lf 3422724115)) (node (lf 105015911276699) (lf 675616915288408076) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241755165) (lf 7969903263730184568880) (lf 6241755165) (lf 6241755165)) (lf 3260715)) (node (node (lf 10805829783) (lf 8265060165114212745244) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 90165322481684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676901) (lf 3244399)) (node (node (lf 3288670247) (lf 8265042159511796252716) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 6272613645666841002010) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941709) (lf 819740903416971292))) (node (node (node (lf 112711552868493) (lf 125354795368476) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 8486457149184428113996) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 7453277330577507614758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 1252047977422446610) (lf 128657222615126) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819325111) (lf 7010501415318493364236) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393488019486) (lf 122058139484240) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522875)) (node (node (lf 15100813471) (lf 819749693805658152) (lf 15100813471) (lf 15100813471)) (node (lf 118211393167559) (lf 107757508788244) (lf 118211393167559) (lf 118211393167559)) (lf 16577781927) (lf 3473785)) (node (node (lf 6862972516324592599178) (lf 9150548925446248644652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 7453277323980437848090) (lf 16040714439) (lf 16040714439)) (lf 1958065) (lf 125353654517800))))) (node (node (node (node (node (lf 548869) (lf 819749699509993516) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 7453376403172240179226) (lf 53331750395977) (lf 53331750395977)) (lf 974899)) (node (node (lf 7527046280383705464964) (lf 12214255656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349489316) (lf 8412724216084984234060) (lf 12349489316) (lf 12349489316)) (node (lf 48934106603593) (lf 101166210482214) (lf 48934106603593) (lf 48934106603593)) (lf 3178765)) (node (node (lf 819742003734659206) (lf 126459138850916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819308721) (lf 7453232280287582666764) (lf 12819308721) (lf 12819308721)) (node (lf 14967038159) (lf 7453376422963449479230) (lf 14967038159) (lf 14967038159)) (lf 3350935)) (node (node (lf 1335331) (lf 963864884028997672) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 999907975236206612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143297191) (lf 3375485))) (node (node (node (lf 1204363) (lf 1035927978913873974) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 8486457137089800208438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 792721500716531744) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 1302667) (lf 117659287601196) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 8486529217773582450784) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 999890383050244134) (lf 123709622493385) (lf 123709622493385)) (lf 3227927)) (node (node (lf 6862900449933387776138) (lf 7822194192156302082076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 7305766414088694906892) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095008) (lf 999907975236288582) (lf 123709958095008) (lf 123709958095008)) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 1026930672914726952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746303684) (lf 7305649325995941199894) (lf 118760746303684) (lf 118760746303684)) (lf 59930564976683) (lf 10470121500))) (node (node (node (lf 13221601413) (lf 1008918476045942860) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 8412634134196832010298) (lf 12819243183) (lf 12819243183)) (node (lf 48934106587159) (lf 7010528450110397169700) (lf 48934106587159) (lf 48934106587159)) (lf 206716307161204)) (node (node (lf 663569) (lf 123157785346106) (lf 663569) (lf 663569)) (node (lf 1515703) (lf 855760899175251980) (lf 1515703) (lf 1515703)) (node (lf 122060556353738) (lf 1071957878195994672) (lf 122060556353738) (lf 122060556353738)) (lf 3309861)) (node (node (lf 2214846491) (lf 8486340029205837201436) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 855768595756695572) (lf 125907840311491) (lf 125907840311491)) (lf 15504007331) (lf 3391845)) (node (node (lf 10847144907794660253730) (lf 9150404810258172526636) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 100344827939107644646129676) (lf 972878684648833046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315742821) (lf 15033491552))) (node (node (node (lf 1155211) (lf 1053967666459263076) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 8265096218100487585864) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 7969876235535350530084) (lf 135804250415255) (lf 135804250415255)) (lf 210014640521278)) (node (node (lf 12013756563) (lf 126457528238156) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 828747003226963980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 999903583229689918) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 999890383049900052) (lf 1630279) (lf 1630279)) (lf 61029808136231) (lf 3359091)) (node (node (lf 58827831877675) (lf 7822338316140471222316) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 7969714100451206758426) (lf 7449747535) (lf 7449747535)) (lf 1957999) (lf 1008892087766876188)))) (node (node (node (node (lf 286739) (lf 963864887586111532) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 7527172402059630149686) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 7969903251635556663322) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2023635)) (node (node (lf 385041) (lf 14227767336) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 8486529206778466173004) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 7453340380972290916390) (lf 66526426882121) (lf 66526426882121)) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 136355146301546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752191664) (lf 7231889365801174908940) (lf 12752191664) (lf 12752191664)) (node (lf 53332689952801) (lf 8191264200311683235902) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 6644129827) (lf 1053936877918584872) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 1071967769371164692) (lf 1646665) (lf 1646665)) (lf 15504023753) (lf 3473789))) (node (node (node (lf 1597587) (lf 954865384912748602) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 8412724203990356328502) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7453340377673756033056) (lf 1744981) (lf 1744981)) (lf 974903)) (node (node (lf 1433735) (lf 136350985551916) (lf 1433735) (lf 1433735)) (node (lf 135802102669463) (lf 909811794976522266) (lf 135802102669463) (lf 135802102669463)) (node (lf 9150593986187843240136) (lf 7453277332776530870314) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3162395)) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 882782498147827724) (lf 14161600707) (lf 14161600707)) (lf 6913040483) (lf 3359063)) (node (node (lf 11611185285) (lf 1008918473160097832) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 7453232285785140805654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13355929156955920744490) (lf 11543830572))) (node (node (node (lf 1368199) (lf 1117004867103031372) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 8486457139288823463994) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 8781415881189735350308) (lf 52232641470487) (lf 52232641470487)) (lf 16711884985)) (node (node (lf 10805715085) (lf 136351925076026) (lf 10805715085) (lf 10805715085)) (node (lf 33539064422427) (lf 76971182817292) (lf 33539064422427) (lf 33539064422427)) (node (lf 122059885199514) (lf 7453367408067613327408) (lf 122059885199514) (lf 122059885199514)) (lf 3260711)) (node (node (lf 2080595991) (lf 7822320292945868685340) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 765699900402040852) (lf 125908377215173) (lf 125908377215173)) (lf 13134604257418382426180) (lf 3539301)) (node (node (lf 819750800901554310) (lf 8412553061706957799468) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 7969876227838769135638) (lf 112713566560397) (lf 112713566560397)) (lf 7315693613) (lf 15704580202))) (node (node (node (lf 24740957921293) (lf 94568469331996) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 8412724213885960978504) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 972867685371740196) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 1243008891726479364) (lf 125358553464916) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 7969687071156861091852) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 972885284000301124) (lf 14832803997) (lf 14832803997)) (lf 3309873)) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 909823886718533652) (lf 56630151028807) (lf 56630151028807)) (lf 16040911075) (lf 3506547)) (node (node (lf 90068884532267569981440010) (lf 8633995055385167888428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 7453223280784909303834) (lf 6375989319) (lf 6375989319)) (lf 16040943847) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 1053936880133685292) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 8412616117599299239990) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 7305658338692754096160) (lf 5704933443) (lf 5704933443)) (lf 1728691)) (node (node (lf 647199) (lf 15435874344) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 8412724220483030745172) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 7969876236634862157862) (lf 66526963769417) (lf 66526963769417)) (lf 3293455)) (node (node (lf 10404098780955983101962) (lf 918820090991149084) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1597507) (lf 7010555458514021908492) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 7969885260326791331908) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342663)) (node (node (lf 15235063971) (lf 900822184887795752) (lf 15235063971) (lf 15235063971)) (node (lf 5973286983) (lf 6272586621870053474326) (lf 5973286983) (lf 5973286983)) (lf 2040037) (lf 3383707))) (node (node (node (lf 106501) (lf 1035930178205564986) (lf 106501) (lf 106501)) (node (lf 3154468903) (lf 7527172404258653405242) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 7453376406470775062560) (lf 119311307530437) (lf 119311307530437)) (lf 16712130775)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (node (lf 135802505322663) (lf 675616911396077580) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454570696) (lf 7453340383171314171946) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3293467)) (node (node (lf 121506572230797) (lf 7822239228152575868956) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734143692867) (lf 7969885229540465754124) (lf 46734143692867) (lf 46734143692867)) (lf 6913024067) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 1008922871206674472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772262603) (lf 828755799991205910) (lf 15772262603) (lf 15772262603)) (lf 131407411765419) (lf 12483354682))) (node (node (node (lf 145140366835716) (lf 1053958870366240852) (lf 145140366835716) (lf 145140366835716)) (node (lf 8781505959783715651750) (lf 8486529196882861523002) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 7969786163542802956324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 892989)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051482) (lf 5682272791614206427148) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510321693) (lf 891809488611885104) (lf 6510321693) (lf 6510321693)) (lf 3162411)) (node (node (lf 6375596055) (lf 8633977032190565351452) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 972865486348091412) (lf 125907840311429) (lf 125907840311429)) (lf 13134604257418382180388) (lf 3359083)) (node (node (lf 8486322024707295297670) (lf 7527172396562072010796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 972859988790345750) (lf 990904631520952460) (lf 990904631520952460)) (lf 15906726093) (lf 16644137080))) (node (node (node (lf 81000834017446539126980612) (lf 112160655638556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 8634112164368642523208) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571270) (lf 7453250308979743342630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 47830836371475) (lf 123159664394326) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309039) (lf 7453205258689818394636) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 111063023091786) (lf 6510338135) (lf 6510338135)) (lf 3359035)) (node (node (lf 10625756950164884652048) (lf 9150593952646429409308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106405347394) (lf 12348686356) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 16040911047) (lf 3408249)) (node (node (lf 102816082649251) (lf 8486457131592242069548) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 828755800259641370) (lf 14966972619) (lf 14966972619)) (lf 16040911023) (lf 112159246352424)))) (node (node (node (node (lf 1597573) (lf 963870385144250422) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 8412634131997808754742) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 8191102054232423186464) (lf 1745107) (lf 1745107)) (lf 958549)) (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 8634103163766457532500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762043093) (lf 8191246172719034187814) (lf 136903762043093) (lf 136903762043093)) (lf 3227925)) (node (node (lf 10537361555) (lf 6715389547731715719196) (lf 10537361555) (lf 10537361555)) (node (lf 5570617411) (lf 882806691430170636) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212121) (lf 1071964470836330564) (lf 123710025212121) (lf 123710025212121)) (lf 3375437)) (node (node (lf 12013887651) (lf 1026922976333217832) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 7453205264187376533526) (lf 119310502125765) (lf 119310502125765)) (lf 1925227) (lf 1105931))) (node (node (node (lf 1409392645) (lf 1008916274136809483) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 8412616119798322495546) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 7305658340891777351716) (lf 118761551708356) (lf 118761551708356)) (lf 16577650871)) (node (node (lf 2214731789) (lf 109963645616186) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 747674506507747340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005387) (lf 891813893100847152) (lf 14967005387) (lf 14967005387)) (lf 3244321)) (node (node (lf 990879889489084556) (lf 7527109337371195686940) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 82468740972564) (lf 55531042054213) (lf 55531042054213)) (lf 15369789635) (lf 3440993)) (node (node (lf 56628003282983) (lf 7379517379178834346028) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921925) (lf 792716003158392854) (lf 44535388921925) (lf 44535388921925)) (lf 1071986469458493610) (lf 14228185172))) (node (node (node (lf 106507) (lf 1035951068658057312) (lf 106507) (lf 106507)) (node (lf 1369121227842879504) (lf 7896125307828606435400) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804653084887) (lf 101166076264484) (lf 135804653084887) (lf 135804653084887)) (lf 1933532)) (node (node (lf 1812127763) (lf 136352864600136) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 6051225687487578062860) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843421) (lf 972874282441506864) (lf 1843421) (lf 1843421)) (lf 3309867)) (node (node (lf 12819112095) (lf 8412634117704157593628) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 891803990382395412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369543845) (lf 3285391)) (node (node (lf 3288670245) (lf 8412616112101741101100) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 828750302701420570) (lf 1695823) (lf 1695823)) (lf 1941677) (lf 837755301926486044))) (node (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 8634031101774372962380) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 7969786164642314584102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)) (node (node (lf 1252047979033059346) (lf 136353804124246) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12819325103) (lf 738667310071709708) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 7305793463174249873470) (lf 15101321431) (lf 15101321431)) (lf 3162431)) (node (node (lf 10805813393) (lf 837764092583575592) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 972885277557686292) (lf 127008023060679) (lf 127008023060679)) (lf 15503777959) (lf 3506553)) (node (node (lf 8633859947400709554314) (lf 8412724198492798189612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 909828290133966874) (lf 16040845519) (lf 16040845519)) (lf 1941681) (lf 126453166161960))))))
set_option maxRecDepth 524288 in
private def p24990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a459e81149cf7018408d8b3d81b62cf26efc23d1bbe2ff45cc80c503ba05543684ddf847a01846ef82d1031a07bc36d86df0ee61cdc36686b71b322ef60a880610236077406f8bbc9bbf054411e8caf177207747414ddd9bba377a73cc0510719377e6478ccb180232dc594823100c206340ee80c5041637a40f54ddd9cf237745f98bfd15da2fec11e81dd00be082c6ef4ddd9cf201840a88e7b02a2018411e8ddd195e2ef4168818d01be046c742ce1503dd377611e815103ba3774741c0c50da13a062848e7f884a13326eec23d00c22ee456d82d11b32082c6ee81ec9cfb17641134e799cf22fcc14a8b989cf301840a88e791cf731f463b8baf160e08cc16880df0416046c0f68e159c2a1ad273cc061047a0a545de8bb915b6077406282d1031a082c6f481ee8e0b1cdc3824e39847a054471c8d990d9a1dcc3804bc3852a2f0a38ec7070e3939de3c186ae9ce7013c7394e4582ba02e26d6c191036d1a9e6d681ee8d2b1a5404d46738ce601da349c09b0d261dcc3538e4501f539d6290847c9ce715e40e84e4d8e1a19ea347c09b1c9a1a3a338c0650ce2394270bce1702f1391e18e8e469ce3186c6994dbf9b7e026a737c2371b3139b626e8d409cd71c3c38cc7850e3139a603582430171399e04d868f0f0619ec02c80051c7d09ae13580b89b8b026c6e280fc8e23026c34786930f061dcc33d87111ccb015c731c00706e9398602782450171397e1cc840a9cb705440308e5a8f331e643314e5d852a1b4272dc0df1cb30a546f64e5783de003c08a4e55806e01da729cdef0db539461f0831d1c9f0e541bb4e4b9c96026a726c7830e461032725c6931c9337bc02c46998d32026a723c5ab0765391614781ce868f0d1c2b04e438d1e026a720c20504b938fe6cd81c69abb357413047698f161da43054e3d8a16104271dc1db0076015271cc2d105f538de6f786ec9c6b364c02d4e33864a0e12718c0c303ba08c43684dab8a1e1042368cdcf0e6e1b440e2800f000a36aa6e7c6830d56373a6dfcdbf03911c0e3af87029c5f1cdc36f4e2d829635162878d449c5705440308e2a8e2f1c1c38b4e2b85f6045438287370d6d19ce339809a9c531a4404d4d4587ca026c2088d450d1d389e01c80c30256015c34ec69d01dd389609481729c4737c40b94db9832236e2710cdef0d15387e06f80fa83d30b440f44d8d809e363270ec06303d1386e70081e10daa1df2700c61b1c011be63c586f89c33030c0a4817301f6385e6e386be9c2b1d7c36e4e1383d638460398e0f8dbe1cdc3464e0d80ce034410d8de09c17068c1454e09848a073a703c6471c0b196c3bb878b0f111b563b286d49c0715dc24046758cea1cb26c6c2451b19380631186468ef31dec3bc46978d2e026a395c78b0e55377e0c68ddf1b3137fe0c083129bfb18b427b86669bf705941824df984e20bd416b469d8d3a1e1433e4d9d809a05a46ce4df783d636b604d8dad0db137d63c186d69be71dcc3664df18d7e37be3b9867e9bcf07746f34ded8136371408146f78f2e1bda6f5c0b5060937a636c8dcb04b9379e01c80548d131e143444d418c16196c6a087669bcb1e543334de38c3635fc3cac65b1a821e526f0c0450105377e0f58ddd8d96370e3c286d89b7f370c366468783020c52339c68f0f061a1a338c717013619cc34c466b8d921b4433586710cf61c546df4ddb8d26026a6dfcdbf00b1376618c8dd781360ddc3498dd58ee61c426e9c6c91ba306340e34dcf80aa000c07d4dcd80e6096c3448dcb8f0a1baa6e4cdc5013537066e0809a9b8f1dcc3534dc58d4e370e3b986929b831a546ac80fa84bf026c34b825f0ddf19c43774dbf800e0dda351c7830d4536f601d80c31b7701546c9c09b1b2619ea6dcc251009e0a9c0e74db78ebe1ad26d3cda70d9136d60a780fa9b671e0c3644db18f0a1ac2386c7830e1936be04d86b11b5b1e1434846a98d521d7c3674dab81f601546d4c6a31b4f1e0c33d4da582e6368e07786bd1b431e1434e4d9f8ce21b423acc78b0eb1367615481069b371b4404d86710d2d36660c681c49b2f096c6cac09b0dd2364e3c1868e9b23028405183049b1f013c1288d8d8322073a6c5c04f04a206440e84d898c46199469886449a67188c6994d8786961bd6276843a8cef19dc37a4d858336067430c46758cea1dfa6c1c6250c8936063ba86798cf21e546bfc6230ccd35f613982889af7107424f843c9af318bc3334d77883a13bc21e46f18f2e1bc26bac4e30cbd35ce2788d718bba197a3b5c76b0c1535be0c0852a8e5f1e5c3974d6d84da099405c4d6b849a07f26b4c4e3076e0f526b3c6451acb14546b1c7790ef61cfa6b0c2e305ca01ac0c9824d03fd357e238846901d5357636487830dd11bfe3c186fe9ab7029405a81849ab31d7c3544d5780a20fd46aac3871aa715c42bd86189aa309d41434d4f8c3a155c0cbc65b0e921dec3c64195832a065c30c44798c7611e402883f5070d353602883f50709352e32784b89a930ffc05c47358f061cd26a3c5e50cbd35163c1872288ff11fc30784789a8713c432f4d418f2e1e1a69fc61b0c8e154469ec7770e8f1e2c3a34d3b8cb61b943b2878e9a73179469bc4e90cbd34d630d86230b16179c699c6470cca34c63ba8d2f8f2e1e52324c61b0c521922696c421084600ca322c61b0c89) (q (ReplayFast.packedGroup 6 0x1dee11e8e5a8ee7036c713476b829203f23b2c1491c611d8e1f18e4e8ec3017c72a45538c3a154a2aac61d0aa90456030811480ef017c03b41eb80c607aa08bc061022d046e030811a80e7017c03943af80ca0eba08cc06102310eb603283ac876301941d8407580be01d221ac61f086910ce30f843283df018c0f743b380ca0eca323c61b0c8d192e30d864a8863187c21841ed80c607b22abc61d0aad153e30e854e8aa318742a8475f8ef61daa379c77b0de51d263bd87488eb71e2c3c346e38f161b8a00ac77300291a7e3b9869e8e871e0c72146698f0619a2384c7830eb51bf638486fc8dcf1c2437347418e861d02398c7430e611cb63a1872c86471d9419147538eca1d4a390c7650e411d2e3b2874a8cdf1e5c33747578f2e1d5a383c7070ec51ce638387388e531c1c39447378e6e1d82363c7370d8d1b063af86c08cdb1e1433646c58f0a1b1232dc7930cb51e263c8865a8f0f1e2432d47718f0e196a3b7c78f0cb51db63c6865a8c171dc430547678ede182a385c76d0c1519be3b3860a86471c2c19140158cde0052336c66d002919a633480148db3030c36c4d4d85a2054411c82fa986f037c6da4c0f828e395a5ccc04f1c111b962778d7a8dbf01ac6b5408b80ce022a043c067010d073e02781ce877701b41dd41d7809e075a0e9c04f03a5074602781d083ab013c0ea420380d6080a0fec06b03f907fe03581fe840301ac100438780a20e1a083c04d020d0436026810c821f0134087408580ce0212041c067010502260338088821701340854109809a0422093c069024d0e260288388871701441c5438580a20e12348c32d1a99026e5cc809b191e332c3488c2f18021ac45bc46cd8d7e05ca358c0c9028e30da348ccb7031a30040308ccb04622de43488b290182082c01f812f1c251a465bc8c010072332c06280db02ba0134083801b1c6604a4372409b97321ac404d8bfd18fa32bc58d806102a208f4168818d03de1b7c39b86b71bbe3844742409b8466026c3488bf315da2fec5f281dd00be082c0c681eb1b96096a348c1510d221b346cc46d99c460152366c06104660134168818d181e07bc36c87850dd607745a98acd0416096a348c061046631dc60c8b0705a2031409680370416374a04dc09b17f62c4c63b869116d51abe062803901b61b92348c12f018a054403080db1bce1abc33d409b8466018c04d8b4917e62bb40c6820b03d619fe36d87730cfe1b5a04dc15d046601340a882d1180e041c119806305a206340f786d90f0a1a4436d87730d9a19fc3378151005e035c6ee80c503ba026c6e883df0ac638540978039002a01641b9838f070e2cca70ac56307be2b3401b801500b20dcc1c783871701301e0318b0716c2082c06d812f03da385408a46b197321ac45fe8c7d195e01840a882d1047a06340f786df0e6e1adc6038e85984a2dbc72bc06101b604ac08a4c07809a0574083801b01ae1ad2358cb990d622fec63b8151180e36666108d9916d5387e2a480329b33031461bc12b1c46379a603c15d18ee0134083801b1c660574026810716d604a406b8039018a1b9634e8de68d931d9437246b18d621b246038b4903ba03141198de7182319fc3b986ed04c1303e1198063031a0b440f786d90f0a1a4436d87730d9a19fc337815101b6377409580c503ba00e404d8dd1002a01641ef8563062e0dac1c78387186d301e1198063031a0b440f786d90f0a1bac06281dd04c11b261198bf3183203140a882d116c21af609586bd02e51ac65cc86c90d611b5e0628de68d9306340ae8233009a041c086802d003600bc06b86b5169203140ee80391c3e06340318159182211c42308c07181e0e5c02c867b0f061b2436b8d9905e607ba70fc15d1c6604e401c81dd018a063406780630466019c0268e1f03d6081410380871cae2fba70fc18d00c61b6c36c87730f0a19bc33f86cd0d22005402c8dd101360dac1c7856307be0e1c60346b5819e019c6ee81291c3d1ac65cc8bf302ba013408380d7003600b41688151019e018c11980670d62077c6208e33025204e408a86b50ebe1b740f68205010e395e0db85e10cbd1ac606b801b05a205440628063046638cc09481150d621e1437582609c67033c0338e1f810a020c69c81849c2301340ae81069bbf018406b8115025e2dba686cd0d025a04ac566425b8466032412d4ddd80c605441688e8502291af603186c10d7a1d7c3c286dd0d62395a6e5cdcb0db1374e70881ec9a1b2bdc0978b529a03054414a8e1e973337745cc8c8f1996300465b8bc9018a07741188ddf185e34340958b78871b34041c6867b0ac61e0c6e94d0180aa016c01e838f1c663402741c723081d343606f814f00c2045c35986b10ee61e1433f86910d7a016c04d8175080a34326efc0df029e03140c680610462377c0f586db0ee619fc6f38b789bbf033c062806100ce08141038c6316f201146f380830cf604a4357c7830d5e045a5cccddd173231f463b8bf3175e018c168815101be377c08d4de180c6019c0f781ed031608146f08c409bbf037c0a880c505a2018c11986b30d621ad43b987850ebe1a7c35e86dd03de07b4002818b040a31046ef8c1902e639ee0958b609bbf011403380cf01062d8409480ee973308f46ef829517322ee4030815105a206340f786df0e6e1adc73d4b3d80c2) (ReplayFast.packedGroup 6 0xfc1868c848f171c2c33d80550ee7000c002878a8e170b4411c8e771bea045400781ee822b0b440a8811486030c0405c4703843635cc043420d82da0832379c31906e91b0e2f880b880f71114084403f807e01ec66046bd8bda1c1c369407b807e01ec65a4337806e04b436c432386461c2a106c2551a91079629e85c082ef368407840c18ba6170203dc03f17fe328c0bb803f00f5026e6f8817480f71ac45ba403f813601ec060830916362ff4612812d16de00fc0a3818f81b6303c34d40c98ab21862060c07b02ee08c406081e517f62bb40c68b49019204c401f818e83cb07945898037025a077406480550cfa36845b580db01dd0796118818d041a00dc0f2420d8d622b320f2c0c9025a063e1058cae818305dc03d818f17f62bb40c6820b0182077419b418f8136328c1848c2082ef2fcc0c78c7680f7026c03d8c7d17fa0c246128cdb16de32f40ed8c55008a1dcc1c78399072a0e746678cd519ba157c327859d088e15c42bd8437050a186203dc09b00f631dc5b58bfb06121ac461041338dee1dc203dcd5503ba07940678d5501361c0c03d8aaf181a2d2405d818d045e0bbc36b867b0d0236cc6fa86c1038a37440f581ef0c620824106827105ae1bec37b86f30ee20a7c2888133029205da03dc1e5019e1c0c03d8d548cff00c41af407b80f6355a201c7430d3219ec38b86bc80f7051c05d818d045e018c33f8337040a35ec436807b111a1b0c0ba8403080e38d2361c0bb0d8535ee0228129011622642eb85c10a9615640db47038e062f926b5c39d00b5355e3588b8a83cb35540ee81e48d5f06540db41e59aaa026c17781e51692063411780390dae1abc33d867d17de36cc6fa8da1008a07146e881eb03de18c4102820904e2020c16b81290df603bc37980d9053d07966ab8d5501360794022867e8d7b398c02c41e5828e03240b7818d045e018c03387a91ad621b40f281eb040a1af20f2c6db1b8637bc71486d703c935ae0a3806300ce04a4095808303ca08146fb467f8d5e19fc5adc12b16b5355e04d870306122f926aac18f17e52ef62288102971b368c0ba41e587be2e2c1f283e7171a2e3c0b681e48d8708bc5de86c2999711840864ca3831e07743814c0784ea0b9257bc205010d1c0e0c7818d018a301c57b818f031a026c3818c0706122c82381c0c50e05324e22285631cf1301e60386af182601140c7818d045e026c5a980db0dae00e433d867d1b6637d46d081c503d607bc147820501de0b340948d910105301e0c78c07013531061928386980f057c1848c41180d07b60f68106988301147198d5716e9301e1848c5d0d5f03141178207199519fe33f82070d5e2d6a33fc0c5031a08bc66581eb0cfe2d6a5d7c7431d052c1e18c837695ef2bdc381c20b066d1af604384f10279111e19283a106c10cde1178de903d507b6071828883cb095405c418f81361c0c60c81ed088e077c62080c9045e01140c78b61028e018c09580db00721af40b981e50d7e1aec3348def0d3e0c5c02b80f1071e0cdc2178c931563157c1b0418f96c239ec0c7469b8d3603ba0c7c03901b632140a38063031e2ebc15481691b3a043401780e501c61dcc1c78ab1194211843278465194635546038c9895632ac458383df0e852c1e1c783970f223262558c0390cf61a6c35d8b0700ad063e17787730072036c642814715620e3c0c78ca10c9e303c6aac69b0d7603c40ba842f0a1612e20c7c03901b6051c0c7869b0d762c1e078849102e9063e351818f186d111e0648b07041604b45b080db007e01cc345869f01dd07b63818c19197a2d820c7c0df0d4637d43b581ed03d618cc22382d3031e0a7433b860a9997062c01d81eb1ca6015265ec147025600e436c4cb7880a05d2657c0731c1e07aa603c3ef0e850ca619583290c310886022822107a6021a5dcc0551b5230da381cc850612026a35ac03901b61a7634e805481371c0c35a809b17fa32bc58d8ccb031a2dbc3cbc12f0f2d1e4e3c487410a29010611881d901820104108879281371c0c0ee809b0e06301c5fd86b5162632dc01b80c102a201841188d550d96367c34486830d2e01645dc8075080232f26aac15104620a3c0e2800f177200dc06080550cf6303e73b8116977b1bbc1304bb9825e2daa35ac70301362ee46658bfd195e08e4168818d03de1b746db86b5184a303c5b746b5851e32bc0c68ccb04722ff416881ef0db637cc0e281db18aa01145de815d16de036c35a4bbd995e0b4411c818d03de1b7436d8df3038a36dc5de4bb98e06026c6038bfb177230843588b6a977308c40ee80c5177205741478b6b1aaa062462580451c66355e09486ae9aab077411881c51b3e1a0c36b8b6a977332dc0a8828f0da22ee2603c70301360a3c60381dd1cde367c34186d716f1301e14781dd031a08c473786cb1b3e370c34181ef05a21b5c5a4479781b61e2a15ec2bd0c220b12381cbf3191e31dc63e82d1047205446038bf3191e31dc11c82d118fa026c14780c50e06306435e8b608e072d845f982d102a21e5c06782391bc21b7438182fa8f2f2fcc06d823905a204a47154693809e1a4a35ec1470d791e4e02f8dcc8ce7017c339479180a23552338c3e90ce11e3e0a48dbc88f311e423d478d865a355a3c5c2391bb907a603181e88f0f031c72f478587ca36aa3c1c0651c8d))) (q (ReplayFast.packedGroup 6 0xcf44d14df78c06182422a4df187f61e420d0c5cb03ce1dc437b82d4833f067c0d086189bd3018c11786969bcf06440e84de187d20c741bd8e6b0765377e29085089bbb06243344337864a0cda6e9c56706f1373606f8dc49b970eec2718c629b9301941f587429b87059416f81269b7b18ac3324db581a636ae0af80b89b47034c0b080b899df33bc1cc8cfa9b330ff41c54d91848607fc2e985ba9b0f090c10b819303f935ee18683091991355e69e86468c0f01343034b75884a2dd22aac5310aa935561e083bf15911b7636e83748c0f014423f42a1819e2b3a14dc29b0c0e0a826a4c39506f134c61ce8399179d34463a087889a1f01ac12680b89a1b09440e74d0781b2037c55c4d018cda19f267cce531c39338e0c68e1c99bb0124019418b845e062c10381ea99b7117466ac3fb071530e61fa8c38999f05246e48100996f0b7c36f454189a6150428a45ad8b5a0bbc0f182e0843f087c0688086995f0bd43248d310ccd328e1238304991f34bc3314c7d8a5e154263bc415090a10ca634c4e70cbd3196273843a98c710942644c5d84d20c5262ac41f1b0d31062e9865e98730cb41c34c2f8bbe197a21ac41f08750d96610843486b70d6c00f83649857011c1e7832706b9309630a856098431cb43c44c1989c2107c21e4c138eee3802607c72b0e8e153c3048430981b137c600c5db0cbd2ffe20f844097fb06c41454bfb84ea0a2a5f9c35308812fbe31f848097cb107421f4bc9883a10f25e1c1f505c92ea627984c8973f137c32f4b8f8a7a16ea5bcc4e3076e131a5bac12109912cb6596873e96df1dfc3224b6b8eee19122a0c73d0e7e1cac3bc84330c0a191229fc5410a7e00ca135c41f098d098e131826a96c31de43244b5b8b8a197a5a9ce050c892d260fa82e0967b09d41704b33832607fa596c7790c892ca612682df1bf52c6e38a8dd51b3e2c4e6ed800b038d2bb603380cf01712b6e27184cc95670c941cf83848f2f011c042477386ee393402c42fb84660bea3afc5430b751c2e34b870505f51c0e27581428df700f41c983770dbb393402b46db81c23842283c507084a131a35ac5e507b91a9e0738275024d14de0b18106882f055414a80fa83df077411b818d00c600e436b80d90cf619f43348db31bea36847378dd103d607bc3188293052a14dc10482d701e61bec20b875e8d37157c1af8363074a138421e468d884a137c27f84c68b0b06dc13b82888a97152c70f45818b02161430c460b89de197a198c331065e18621eac71706e90466031823905a21a9a089c4e907a9036e6d381c6807f036c06380c31872036c01f80c7061a33da06dc0db196a036c34d803f0226076c5fd8c4b0c162c4c5b5812f061a04ec08c460b81a21c0a089cbfb02262daa1c6c1891c76369c0e241138d6a0c34610812b16d5036e34d803f01b6044c1838bfe8227044c0a38307061630aa1b9c2cd0609063e1fd8e78822708dc0898307031e2c8219bc3a1070d063e031818f0d2a1b041858c2b025a05ca0c7c5fd19ee0f9c67c41138616044c34086c1031e076c1838c5d18563894706418f860e30ac1c68b74822b01340b480b88227034471d83070e06317206dc0db007e1a6c089811517ca2bb45a4813b026204662fe85ff0b7e220208ac30d17fd044e068811303b61c0c5f74113980208dc0c68b490072015433d8db31bea39bc17a81ee81b71a6c01f811301a2034c38580db165230bc5bc812d006e063a06dc70b046e063403182d103de1b6c36e8dc31bde36dc3608e291a1a045400180db00ae2d4c65b8b8a822700fc08981510e160c3467141138d36044c0ed803f02320cdc6718b29061a30bc5bc812d006e036c6d24337807e1a6c08981db023208dc0c682d103de1b6c36e8e2f1bde36dc360868d066e343408a800301b6015c5668b5300ea05d42038b8a866f1a6c0c6803f0226076c08c830d0ee5046608c870318c5046611b818d00c60b440f786db0dba370c6e38db71c52340419b83730c1604623c5c16b020d182e0948e0d16b6304a1b9c04d07be019c0ae80b904920dcc094811501b62e3c1f38b8a86e738341868c5c866f0b445d48b3d1c19044e34d803f066e03d41b98151156608dc0c6806316f2036c01c80550cf619f46d98df50cd236847378dd103de14dc31882d3022603c420b860b0cee0a7a1b9c69b046e06341b9878b03de0b44594803700aa19ec5bc8e770f2d1e2e11b80630db6370c6f78df31c52015402d8dd107be00f401b838f06de158c5968c4116650dce01f869b066e1e2c1b98c2f071a2de234ec5d70b810e3606d803902561a721b9c067009a08dc0c6806302ba2de406d803900aa19ec6d987430cd237441ef831706e602e46838249071a344423883f31a1d1e2e11b818d00c60b443c581ef02521b6c6e18e0d1bde37cc7148e3b00aa016c6e883df007a0e3c1b7856318ca3104634479781b604bc08b477396421e5c5ba46d18bae350a19bc773046e06343688bc905a21e2c71c81ef02522f0c36d830d1bde2e7c71d83371752383456d46d1846e1b4414a8ce3061a30bc65e8b7883cb174c0f24aaf809a39123b9c151029e2f22385c151028e30ba34dc03f0e161a6a381ce0d008a1c0a385c30719091a6e5578c7717e6323c3b98bf318ee323c5578b6101b61c2c34d4aaf97e62abc73d8c18955f) (q (ReplayFast.packedGroup 6 0x1ac03485c10c2613323edc06d00ce1f6a3dac7b50fc51f6e2eb83da8f6b1ed457187e08f6b09c430d84d918821fac3b3c2f5034114662d1805d16c2137c27181330fce211c038885300da019c015801900d62c340f3882903ca21741b18341163d0bce036806b03ca170442e852d06821d9c09fc72d086101762d1805d15ae04fc179851909a61f0228cc7c109260ba430d806d00ce19243bb875b0b8a174442484f107b50bce099813f0fc6134c24987db0e820bcc28c816f04e20ba430d806d00d60c4417781a10fd607943f485cf1681146624984d300da01a428b84f309950bce3f184d3092618a4174861b09c62c5c3f042f18ba2212209fc50b05d2186c71187dd0fe6387440e84d30f121d04033806905e205bc09f42f189a62b7a02ec7b500ba2b5c40e405d8f6a135c2d182e90c3604cc709805d0b9e1d6c3bb8ad70c921234428806d00d2109471384ce80df13cc6f1405d8c52135c28582e90c3601b4033805d00d601a440687890eb61d043bb8645091a01bc40781e5101501be13884d703ce06845fb8bb7161a32d417982f100de04b46e683e107d61462407cad71c3d2036036806700d617142e885cb1092202c0f2885709da0d4c1ee480b95ae21523dac4d70b460ba430d806d00d6124c40587b50c5219143bb87750eb634bc2e285cb0b9e219c2df88250ccb179c332480b8926135c174861b1016388c5d1480b80da01ac0f282e90c3619243bb875b0b8a172c414865e8fb70ba430d877f0f12192471145a38266201c56b85a28b4b01b4034812b0512145c30b84f3099d168e40688390fb6136c17582710c52168c407862904e2203417584db0b46186c40588150eb61ddc31485a4901f204c26d82eb0c52186c2748b5b0eb61ddc2d2caf30c8a122440745a38c3601b403584930c8a1ddc3ad85c5102a202c57487690a5a170440b85a30b4a32d2574c06d00d2104c56d48398c521f7c409883909ca2ba241cc49309a601b403380690c8a1ddc3bf872b0e8220e4218816f0a3a0504278880b078a0efc590413382661ff43d84ae980da01a420984cc95c717745f4481580da01ac40a4adf8a2e2ab627984e500da01a4265483980ce01a409f48158b9a172440a81e5102d04fe272813e9067019c03585e317bd20c65718ae905a22ab2417c4a708751ff6033806b04d22f723ecc65d044d04ce16587d70266206c5b087d88fe7019c03484ef02811f7e033806917b51f663f9861b0fbe0bb43ec883309ae381431486468fe701b403585cb0b9e20e40f288348fb31f7c17686290c3601b456b882f09b6137c346865f106217143a7c48916a51b9e273849b179116a639b869682670b2c3eb8b6115be2bc4099806d00d60794053809d15ca2b8c3ee87eb16a209c426882138c360682099caf115be0b2c3eb8b6102662ce41028029003206dc10987fd0fb1084e2e7806b00da19742df80a90052073c17481a5189630ec62788290b5215443a786e703ba084a099caf115be384c16587d716c2186c2f381331a6608140148019036e0bbc3f981a516731fa43fec0a7013a137c0c28ae28fe717f46224133840a00a400c81b70152073c174806b0fe61ff413885cf02660b541778e0f167104ce268861b02652bf630d82f51a65209617a882495e32b7c32e82cb0fae01b403581e715e220a42fe85be955b019c0348aad15d12bc656f8b610152029c57e8af090531344174861b105218a427084df09c6387c4268b178ba22d4a57ec0a7013a2b9626f818495bf384c1028beb061a0c2457e8b1715ca38c456f4b17815200a40e7806b00d22e5c5f88bf517f20a546234afd86120c340548029039e01ac57e8b17188a1eb40ed81df18e531160548029039e01ac61d8c451672311e0ee87f2962f197c00c8029040a311a57ec309061a081403382d1162e38c457e4b17841e081c58b4e318cbe00640148c478bb606da5f5cb61188e2faa707c1a50f59311e10281e7188e383a715c0ab014e01b40348e250a12132a707c06d00d21334628c6170515311e036801900d600a40db81e50fa12fae57187a695cb019c034820f040e2b9257ecafd041631425f4c06d00ce0f6a5a7c5310aa12bc6182831295c701ac5718af1025a04bc5a74af195c6019c0358ac102562bc25edc4eb030204fa5b0c4e516c12e8e3b68b958ef2192a5b0c06700d205025a0cb610ed92126036806b0b96173c4244b39988e2e8c14a8c3a95af01b403484e115ad2b7e033806b00d22b7c5f4820b17d52b5e20f84cc955b2ab414a8b39172a04c456b4ae18ade1862556c06700d22f6c5a0813115c10b66035806905b22ab40994bdd8bbe089a5a1c76f0e96153a571c06700d601a45718bdd02622d0a5f0c2f510512f7e0d8822896a30bd43ee429f853e1e0432347958f2a19920d0c2e90341212642681e510912bce036868d10252ba6033806915e62ba25a2c6291c552bce7078b51025e2bca574cae917c12b9e033806917be2b9c0988b449c570a7c32287818cee1e02711c06d00d6172c2e78e231051389e27982f51bc5389603680691cfd388e0f288249c3f215c24988609c3b207424988229c2b18dc3284e13804e029c0834c21984210c25a3c61b16a52ba65a3813115d1383e095812d158d2bee0978afa9c13092c0cc81d09bf736a407d49b9848a379a4d1c9b91356) (ReplayFast.packedGroup 6 0x9400b8ab08a83200c2a087f890831114257483990722f8c0978af4907304c40958aea90471a8c07d440988120e741c782c5016202b425b8509104520662ad865e8f1f197c2ee835e8adb1e843a14409888a0e641ce8395080a101c204838f058a01443e987bd1032192c3bb877d0eea1dfc3a387531a5e1d0441c85170ada1f2442084b90f1e345a420c41d09da2fca2b6c56d0f9621042f388458c46198a2b6c6250a5e15b42a9884383b61ea2420c051009e18ec2c5852d0a86153c2e387ce9073195426884d30f7e107422083530f92153c29685310a5e1f3c3e585ef0b770edc2dd478f809a01445e98149009e3274011854d0abe31b40ed803b1c76062433d867d0d461b143b58101034e002406f8295040a1e3c6058d0b046e32dc65d483580c220d241bc4ef088120d60a78dcc9063138432f4829804a005c2ee855b06bd18d62ee85d307750b1616286350c9e20ac414864f00a21aa440c882d8872197a414c38f00a2009400b88289057166c3dd4773802600143b942f38b9e0bca414c3950732165c1b08ce890331f1c2038818901301441ca839916f51aa61ca839919d118e601280170ab60d8231ac6a90c7220a431a804f101232a2414c635058a1aa4411c051072a34a240fc415086118d6028804f0c720b2c3288e150d5218d441487c3102a208c2258c9e9013207c3dd46398c720b2440446fb86321bea412c051009e30fc0ef8c7a8e7738dc12e42c58e7620941628667816202b4028804d0cce1422414c7c70f76122c3e14825816202b431b85088e770b14695804d0e762f62411c04f009a2ed440fc59510292076410885f03821fea40ac7a9102a1eca39dc0510e76112c693473b809a0b1439d481b809a1cee028847f0f851aa605880ad00a2013428486370ccf109423e449f83961aa408142c58b36206c326864f0906013c0268025002e207424f87c70f761efc31584d30a2a1cec697866705de0b143d985970f521f241b081c1067e320240ec0ad016214243278cfc903716443e548198bba1ef240bc4e5024204f240ac1c10f95204e27784f106b9203e272865e901b1f2c3dd83710f85202e0ee87a89013013c02682730585201e02881dd197d20163408713072a399217dc14b05f519ae33581c68fdf080c13d82e28fd706243f4c23f038d1f9e20587e39c921c9a3f0c3fd070d1f6e2bf8de68fa3029405185f88f8b36140e747c182ae1a5a3d8c30905c11e9e11b81ca8ecf0394236810e876b138c1da85068d7b1af40e346c983d61b8438385ec8b5316a42f64633809e074401480b88b4b1ddc3a3854e8b47107431f8618879317341e44519867e1296298854e87bb13ac29343c9867a153a178c15f1a1d07961db83dc81b71dbc39083c8815709e414540a78bd215aa037cc75190a16ac645406781b6016202ec13300ba202440d8e130152006401481cf0fea019c0e088370b1a20d40db81a5174a206c05480a7052a0c1462c4067901201b4033801900d600a463a8b03190a082c1078c79187a17fc0db855f07b2321c64083bf1059017603780ab00ba1ec43ef87a702660bc417a81e503ce1f4428c865109be129228cc06d00d6183406044a59c2602a4053806d00d2132c18285211061079605480a700d60c14659405d81561f7c037805d026620643f7851900da01ac4278071094a079c43581e510d2213c05480a700ce00ac00c8ad710b20d8c182834105ea2c92252c06700d62c32055cad7015601b403385dd09c60f6a055c05d015604cc2528599100a213c42c881900560064014886906c606dc1a081a518b51296427885910ca00ac00c85a3108502ae3ed80aa85e706942ab40ab81561f1216cc4a51c2902ae16c8aad00de111409980ab0152029c182850905ea339a178c0a90052073a16cc13300da01a416c87dd09990b6609984450d9219442418ad700de18cc138806700560064035865d09a2138c2cd835d05b2210440987e710a6211c19d80710c3e10541798b0f03ce218216cc06f0f6204cc22286c90ca2120c31982710b4a138c17882e909a2197456b806d00d6211430f84150f123504396852d18ee170416c45a585d22b5c3e084e305e2134409986510906187c20a87890e5a169421846c98156029c03680690c1e142426745a589a2138c17887890e821dbc364806d00d20a2414686170346133c279874f0a2a05bc1e2831504b2085216cc2e909a2187c27182f10f121d043f0884d03ce169416c406f826601b4034880700de208c56b881d0fb6207c3b384f3099e1f7630b82888fb704cc05480a7013a389427283050f6b061418847679c460ba4269861f0f121cb40338069090a10543a7816f086604ec3ee812b15cd1d3e68885168b470d74203833b19d901be02e806f1055128e2518e1480df04cc05580a9014e01b403484df0d1a132c26683050c1e19446ef831080bb01b430d85a305d201745b0806f1c461f744118ad7103a136c346881f0c4e1d3a28cc4e915c501be56b85a302662d8428c87b50c3601bc3ed876709ba2b8c422476784e21d9a3edc1e70b9609c4174806700d6136c16c8b0d025e2da2037c5a316c214643da82e900da01ac034806f10ae07943ed8855108a173c26e8e27099501be2d18b610a321ed4174806d00d2136c3f18ae3109a17442658be100dd1f8e28c85d300da)))) (q (q (ReplayFast.packedGroup 6 0x326c4058cd683df026c1c780ad013e01440ba864f03de352c0c284b7043313bc58641ef80a2026c0ba85230cbe014404d81750a46193c3e9830d002e008c5ff87bf0f52380441287770aba1d1c0db85c50bc617643e485190f9d05d60ba839d073634520bacd170732349206ec155109d026e028809b185203746118051009a2e740278c17058e0c1c3d982951859037604d8051009e202c60b409b86a600e41c78051009e013406181ef0526026c04a80970292052c5e08bad17a22eec1cc839d07561b5c0ee8bcb17a619ec33e86850c9e36cc6d0872902ea10bc078800f01ba07145a287d282eb009400b840f06b9026e1a980c300720e3c028804f009a05d464d8bd119ae036436b81dd046219ec04d86a30a161dac59d8d250f4208620bac353018600e41c78051009e01341cc83ab02ea1afc6f7869f00aa209420c86d7175a0f4c648441980a201346668bbb07a71fe406c8323885e03c214cc051009e201c641429385320eac1cc829303de0d4c0618039071e0c8c06c814917190eae2858b40864701440268025002e2f2c4098854853307bc1a98051009e01346788c9b17a2036418388611c310a4e0f787a48433052406c80c3007219ec33e86810d461d0c6d086c10ed603c40ba8445085e142c27a82c5095d07be1a980c3015a027c028804f009a008400b8129026204ac0f78c9b17a22cd460481490106049c10282cd0526383410c8c6b197238ec0c4823719f10a4e01080ad024e0b34026805117a2013c64d8cd710721b5c0ee8e5d0cf634246fa8dc319c632e20f7c353026204a40618051013e013c026801707321cc40f78bad15b22f2c042808307a2081442a8bbb10721b5c0ee873a83df04a41a98399026201441c7809f009e005c0f78809160a324404283d31672197a0f7c14906a60364094802107321cc41ce812b0262030c01c8051071e2d745558b2b166e2ce442a8b1910721b5c0ee87651cba19ec33e829905262c9c3518dc30ed62c4403181ef167e1d0c20c83ab0a720c8a59cc025002e2ce25afc43906b92d7604f8017010a020c5acc5e51ae920e60288021046208f411b8cc91b8632b2398c12b0252014404f80171072300c5ac808488ab189c22a873116dd2ba671086d6904b2ba4028882503b6314a5a9c1b10f912d062878408817f04c405f4b3f80c6063433640bf817e01d256fc025002e139c56f4b3b8892122c24782c510c52c3620e844090d70a543b2409b813601521b7c63b09010d4e1a9839906de01445c14867842201da1a9c36f06a601445bd467389fa1ce4356436f872a0e4c5be8353871e009400b836f06be21ac1a9838f10cd0d4e1a984f300a20134586838f004a005c1b7835d086e1204308835f0abe0a2a1b7c35310d62cec3398b3f08a2055c27483ef009e21541b78acf079e2d8c5b88b5317150dbe1f783bd09d22cfc0ab885506de2dc259fc04d167d19ce59d835310d60fbc5a08b0d009a2cfc0ab8673159e2d661e88b5587a6197a5a9c065161d19ce1c783bd06de2dc42ff865f0872352a1b7c0bd006e013c5b1801700460774118836f0ce62d74102855f036d2cee1ca886a8e6b1cd427e486b96820e3c586835300a2009400b8b8310d6142c6a5843918021e3a207c3bd081d21ae1c7886b00a2013459d8b5302ae031c0278b5f09e60ef42718b5515960f3c5c084c71b92107c33d87f91c762d625aac051009a2cec5a9815707ca031c02f8bae96a7013c0288b5f046208fc5b685fd17112d4633a864a96832ddc1ca805116e52ce621c84e306b92c9630b861109012c5e3138644961f03140ee82310e86371433d800300a92c360288b0d170a0e745c14b0d872e0e545c84b0380a22bd657a8397072a33ea57accf3073a33c2579c18d1c7d2bc611b8dd0871b076c1c64aeb95d20314028804f187e2c1401d82110ec2388402a4ae984b207744124ae79b023802571c8290cbd2b7e274835c86df08c40c482110ce601dc1b7868b15af37cc0e34ab198620e546194aad8c8a323c3ba486590ca31ba430c2951a112026028804f193a0e7464d454198da0e74635435386a615043e3435390c201445c1839d0732031c404838f10d601445c38b8516e6193c0278b5f0fa60d4c27f84b486a71e7c37383530f861f2431386450eee1dd43a3872f1bee11542a98419083600ec0c48d011c7521ae0288809009e2d7c1c78025002e0d7c2af884316b121862a088610f8d21a60ee87fa90cb076c3fd4861872e0e542a0886517262ddc5c8864f0a422d54061804f16c6013459f87c30f3e1f4c1b68861047e08f46c448678b1a2032432c4ff172521860a4869502f31b040a4817890bb159c11f8ddb1baa0dec0088321063e37b414c82930c8a19bc3ba46398c72197a2a0c50b0a811c4e3898dd51ab2376c00480fc90b314c42e3855090af192c3e948558bfe197a429c52f0a9d21460268bd718de052401d86d8909f08f472e480398de076c6524541881201442a08b828fef13b45e4454188120e3c012801700460e4c1cb8b7d1722150421c87f706be200c5ae8d47036d200e0278b6303b600ec0268b3f058a200c325877f0e82146c28a814909ae1b623fbc04f16c60b141a9855f16ba076c40187f70c9613546b24541872e0e3c1c98b7d009e2d8c16287f916ba076c2a0484999e2211e1c98cec8ff3) (q (ReplayFast.packedGroup 6 0x96e103825a881f1dcc3354409831a1e9a200c3410aa90f4e43c8875092a220a095c12b15f62f9a1e7c4e708790f36069852887970b9410b8d6087570d0419f89a086db0e74289841086d7085c2af8369832606da1aec41f09910d4e2a380328667188c556432386360efc1d6429985ca0c12110c5770fc108762db8dca83df03846ce41a7826a2b920bbc4eb185d04be036804d05760acc6c28619066600ca079c60d0c26361405fc24503a102f62e6854e80ef189429785a50c8d01d62e68d3e80e71f1c249882b0fa5017e2b387e88083013403a805f00820e5c1ca8bd68083017c03a80bd00e60e3c012801700820a6403b4041872a02fc0798040817f02b404f804d09e206145d04041871e0e5402680ad013e013c03b8bb117422b741e9818510aa2eac0948041177d01ce026805f00ea0d4c0278039072a01cc1de812f09c62ec456e8855017e2ba45df412f80e60e3c07981ef00ed03ce5aa807680e70e3c06183950072013404f804f004a005c03b8bb106ba0d7c21c854d0abe21545d58bbf03b6062471d867d0d121b1403981a715ee2b72039c13100e502f602f8075071e01dc414807500be02f403b409b84e60a2a03bc04d07260e545e6405f80ea01441e5805f07260e5404d80771562148468e815701e501de04d83cb00ea0e4c1ca805f009e32541a9814900ee03cc6688d1d0bfe147c32f409b8796026c03a839500be193c1a9803909060e3c09784b910ae10743bf84410e820f340bb41a989da1102079c50b06a601d406c83ef08a203ca097c1a9096d03ce339812e80bf0f2c04d864f06a6017c0a480d9071e00e41d584b70972111421780fd0d4a3684079405f871e009400b822106d20f2c21c835300ea017c110809b0796193c10e838f090601d41a983d300720dac19181771ac6215a191c04f0a420c8c2288ca7108631c21b5c025002e0da62c6836084430e3c04d83cb0c9e0874241807506a61f4c40687cb088a1894322877f0e8200e40bb8adf064618e20bbc48301b21f1c25c851b085e14740bb812e835306a4162421d872a01d205ec38f043901de0a480c301b21b5c0ee82310cf637bc3518db30ed60dc41b68b1280bf0e3c1c9839500720364028804f1562306c03b8af900be02f41108c1503120dac71d83691a01088605e8039004a005c011855f08020d7c0db869f077a0814345876080ef027c03b8c150442197a03bc04f183600e40ed818916aa01da1b5c18903b6017c05e8e3b0cf61a8c6d98ddd01fa0dac04a81c6879b01d41ca83cb06a603641c783cd087207bc1e7812f0ed60b1442043cf804a005c1ae83bd018600e402786a51ab21a2434080bf00aa2c240ed87f915fd0f3627184d109ca0f2c04d807507260e543278ab5009e32540a480c309060d4c04f8017010a2cbc02f81310fca1fb4325877f0e8214541f78451161e217466885fd1a3d0f2e1c783cb00ea0e541cb83931a362b7c1e6885519bd0f36027880b194904ae098812b15dd0f2e03a83cb09e6114440d43cb87960b143e943cb80ea0e541c98397071e01440268d1b079a11fc2798c190ff20f3c325877f0e820f2a1e7c04f194a1fe443243cd80ea0e541cb83931a36013c652838f0f86114422986450efe30643a087f918de076c3fd83cb809e329463781db0a36145426b885082ef135c0bb86a487570e3c56f8ae286471b9c3e1421d95be197a04dc09b00a61ea203bc09f004a005c1af808700ee153410286a10d8e069a0f7c025002e0f445af409b80ea0e541a9838f00a2013c00b802301362c0c4248c871c761b5c62f8cc30ff2157c21c81b7043a197a04dc09b03de2c0c1c78025002e0a4c14cc35d06be10e440c4293879a0f2c32f41ef86a601d41ca804d178a03640278c870cfa368433d8039071e33dc032831d1bba100462f41a988a21f0a097c15708a203f204dc07507260e54676407580a201d404d80f18d5233c204dc38f013603c4097852315c504be03a805106a601345e08cf1018e013c641812f19ea055c1f281a9197e0a6411886d70ada19ea0d4c07506a601340288bc101b2026c67880c7025e33d40ab83e5061601340288bc1009e320c15e8ce1047a0a543d18dc0825f01d4028809b009a2f04678804f190613cc204812f03520bbc14a82bd104106a60288cbf06163382097c05100ea33c42798409009e21a464140f180a22bd403ac09b00a20c34149807519b20e7466b407585260e3c0f78353007201440128017018a0f3c06c80751012077411886d70cfa1a0c6d086c50dde10042a0818901e20d842a681a881e3027c00b842f01e204a4720808280ef027c0128017010a0d74094832280eb0f3c06c80c500720e3c028880903ba1b5c33d867d0d461a246d086c50802150403a8b35073a2cda03ac189004a005c03a8211077a069c2a6835e80eb0144011807500ee04bc433820504160eac5f68cb7189110063fc842f01e50f3e028804d17a60e745e84073842201ca149c35301360c341c7805103de0f4c4128039009a0a4c06380550cf61a8c1e7880b1776036420b8d7a879f0e3c02883d3061a00e402783cf18f50f4e01280170ff2157c21c878e879f0134028804f175a031c3cf882500aa19ec1848c8d046605543a1840107c21ef457583cf19310eae028804d174e318406c84168527026c028830d009e) (ReplayFast.packedGroup 6 0x192a0f8c1f903e22b725ddc15b024d2ede066840c975f15fc19b4ae397121b7a27ac4f51cf22b8c01882ad03a52eb61f4831d06e92eae0ab8bbc974f14f42de435d89c20d725d2cc89052a33925d1c0c500b12e5e340805690c713543ad441b81b2106c22b485f808220ea42dcc2f15b920f6138829c905713dc3e1481d8df20b52408c19701791fe626984930ff11fee3fd881110c601042cd883c902320445cb885f008220f42cc885b0a5e1894134882b0bce191c738877d05de1d4c187856b058e2072415c7a710232e5c42f8041107a166442d852f0c4a20442e7882a97430134028842517dd2e763bb872b103d2e5e020859310792cd62c38b368d8b0f8c36246bf846a1afa546c5d315191ad604086b4962b139459a41b38bca06ca252c5c7094907962eb81e4886b137c58a43d989c210d21ebc3d90cba0f5a3b5c399007a015a367c6cf0d02015400281c68dbb1b141ca8d590ed6004400186dc908318744204b958e8e155a5c9c27905112e460d18556970f09246d14b398c1e1844075470383021c0a555caab09a613645304aa586b22ce20d0c1a115492c762f98b910c012c5627f8c62953b0d242108440951b17bc2de47e78c761f9a540ca8d153a13545404a8d89a613645464b0197263412108c06d170d083e0b682e28417082c6588b1d041e315a105c20b040e084458a420b9602082c6264b939a4219846914b91848609242de4b8f848607f25c6c19304012e2613a8288970f0c9c0194b8581b203f2115c26904552e0e2ed880e8d6330d464b8cd316fe1ac46024b818fa218025bec269044a0c4c161c24d04050afe16182bf02d204225bdccc503ba32225bbc2550bf12dd61fd838696e7158430a828a96e30ba46fc4b6f85a222225b6c4b908fd2da656c84cc9433284450a8493143109f631e827d0c312d862e8821496bf05246e24b5d864a2d025aac27705152d3e16180e50c3117062e085f303f92d0613b827900652ce61a488f284fb09f459c4b3f854a186259dc46708b618623e7c4250f9d2ce613f8032966f094c0e848fd91a6124c46b48f381560a2c13b8032908b13cc1804731836208aa0a0c731028118be311862e8d6b13c435a47cf89ca131a23ec0e308f904660c6811886031f3c42242ff85fe0c021b1c017004a01441b183a691d723cc24488fc890f121c47a4495892a23aa243c8df090e23fa3c5cbcd072a2f2a23bc47d0f1611da598c1e316612cd609084cc96630ea42d74b2f864a0e22596c18109d612842954b2b89fe1492516c1a51a9d18be316862f14592c9e275865e96330b2c1884b138e321c922a2c48d11f10d4e31d86190a8a0d4a588c62915fd2c361a28440961310745e48441093a2c16024835f160700c40db4aff8a62171c41543578c460d5a3cdcdfd172a1e6a57dc441066a155a57ac5c715e92be624e8bc895ef173c2e389f895eb191469e8b4e91ef122447b4aef84ea0b2c1444aeb8a5e1da2574c341032e1292572c1c10ad5204e194835e901b20344094ae3866239e256fc33b1a3634641e08b3082830504469448b8916235a56ec12104ea358414542c9859235f2245c48711ed050624588ea827b04f402381408f331d6c3cc4ad987ee0eea55ac7750c8d2ac62f38600955b101c6b3413d827a050406780869557297426a8a669523124c24a88d694f318a43128a268f77241446f849111e917a602087ba85c30a041704283891a125c46a428185020a0c01945ad8a6a17a42d68dbc94eb05fc18949eb87fa0e124bbc4f7091a0cca4b7c4d709aa258a4b3c2e505c609340ff495d8bba13b432f495b880e1452434cd3d0c89219e30d8ba290cb18ec30c486190c2259426a897690c3137426b8a8c90bb217426a84d712bd217654384dd12e5215e270841f009211023d3c5df0f4d21466b2864a909309ec17348438b8e355c25248418b9e1d6a09fc13f0e9920e60e7858a904317341a08820867f124419f84308cc717a43158662905f0d04607482b834a34fa414c4e90a49209629786251a7d208630f8c20903718ec1bf8476901b171c40648139026173c2e689ee902728142e88a90901b172c2e489ea9017202c406895b09aa259a406c4d709ba29e2405c4d909a6136c4ae480992de137454048078222318a402c32d07ea0eea2a8c1970aa11fe6596851686ab13b41aa84408fdb180c32247cf8f9e1e6a3f4c03305061f9e21486188fcb17a473843579b0219120d9c357036615823e7c7791c011f1e0ad80b88f4f09a430047a38eb6304a3c7c5310f051e16248849314e91e0e3118d3e8ee7066412582028ec3070470d47318922121446a4711891a23aa36bc0c70fcd1b1e3178cae8d37012434d411982a204621b6c0c706d908761fc821c8d8b031c40246bf819a0982338c0c70ce110062e38400834f056c0d346a582a6046a0f2c4e303c91a861f88dd28d17091c6da468982c2377a0f4c23903d119f606587848ce70fa43c1466b89ce20ba2aac4e50aa913d60cd84f486d701241b5432387c20c8a31cc4e516e914de07085368b4b17545c740f38ae603ca2b6c567081d155609084ca8a9f0fec22e8ab287bb06041ee45478322073a21dc49d08751506253841f18c914e60d285cf18f9146e12281d48a331c44000800d0db913d615181d2895f06440e944539b52015a20cc27505c5))) (q (q (ReplayFast.packedGroup 6 0x64455e8ab719ce114456981870ac603dc0e68199033609440b684c3053103de5678acd063a00ec72886710e1e03dc33640298af2064455e8445006200a40118ce5159611442258ad315a20ffc106817919d31a2406a4ce783322b040c88abd088a00c4014802304762b54671820d15a61144565858719cb0ff473c4ce384762b541178ac30af205e2635cc6b158133865ee8ac0955f034c5574cdd8cc22b5266cc661158d335e1f18ace99a317f456147078ac60336567824b1582018c1228ac304a62b5411680cd07ce1a6471487071b6217b42d58661159a2b4c2618ab91a0e3336168811a998b2b541bf866115a611746624cc982aa0a5424f8ddb1bda37cc00781ca893f0024005849e998b13fc60c8ad10b221eea35dc7430d761a5c382828f05560bec6a68ab7059a2ae46e0817301ae323a65dc14902960ad655b82b5158d0976117820704b916be01d8acf0176028404c83e107c60f941f38acd15962b4c56a832d08e227ac5ed838f0b5e161c1478c8b157e07146d3805882f3034c55d8acf0176028c65d8abf02f232fc0e841798176034c55d8cbb157e028c6628acb02f20742662c0d315762b3c05d80a501420e5436e845117ee1114569868519871ca471e850882f302ec56780d3157632ec55f819b033a00c405283871cf211641c78ad117ee144c0bc8680997f0f841f183e5159a2b2c5698c4917b532ee0a481db109e2b1465cc307158d32d60838ab68e7708bc103873a99671114228810e8db7055c0a9814d156e2ae436d8aba996311c45694caf82da16dc6144cad958a36e455e4ca789862b3264fc59f040532661ca8ace991f04a40934c8d80c608e46ed4c8b83b6322656282ab157d321e1948cdc97df013c5f78055157a00d40c8803d00660ca45644c8582aa2b141558ab697e708b41178231046a2b0455f8bf315a9320e56181df019a08d4704825d040e2b020c5c18b08213206150839503be00ec6394c7b860e2b12087c10f156d31e60c8819b051531de1868ac498eb13bc5ff4c73818e01623aec0cd08211c2656c8abf0322033438487230eba375439b83f1072a10440c585631c12379c56082511bd22b1c0aa8ab703a613e61558ac483170e541f887631ca20de40c58acd09f2076456946c984761b22638c217051531ae5ee8c65854e2b12579c06315e52ede2b383f11baa37cc1bb801300bd2b66066823f03ba1d9e1ca856c8e43167c2f646bd846238fc34b8d97030e063439b8205158217b465b86df0b3e0b6c4b3469b83de2b12033c0010016019a2d7c10f0ece038c2c042939cba2ada0ecc3e305261d743848dd50e460ddc5db831700260c641de81d915910a4e0a2823507c617b42cf829306ee37543938bb7077a2b64261802f157205440a78ac7156e0ad40834293862e0c6456c82931591076611a83e315b2130c25f859f15721a6c0a8814f157a2b1c55b85af157e159c0ec86bc8b5f0ad4104cc591589062e18e8acd06322b24003800d062e08d406683e30d321a5c34787290e0e38bc1de8411041217b42b18567157e16bc56984bf0d362af40c5871f9c122b022d7c0cd046a198456382511bce392c1e3c1df1579082626a831d06320c8400680cd07c62aa42e483c70e3e1c843ab876f0b5e082412f4c6182d20434230839715a1317e12a8c3b16ed316662c8abb1c22038455c815118b70c245634c59828e14dc55c4c5388e2313e3308ad2989b39d42404ae18aea2b82548c3a1044101e603c814291fb0e4c1ca8d1a8f771eec47e8a91092e23b2625c8ab1147174447244638b9a228a22cc46308b21862624c46908de36120b9c0c302e5229645288ae979711d430c4b8b97962e2c1e18ace97970f141df8acc8fc7031c3f18bca966b0ff459a8587006239e2623c58b0b3931161df8bcb0b5630fe3928719075d2f2e1df8bca987b3714389801106e930ee30a85b5053130ce71580b89863039c0934c1589a63052616c4250901219626d84dd14f910ce20e8864825b10542448432825704ac09643cf894e0f3a614c50909be1332603c06b00d2301a611c425099d131e5f484c690d321a4252494389aa13744a14c2185da135c3ad4b2b868212923aac4a1165519de33b8754982b1354470478594de1e1453449038926240a35fc0cd0d7d07ee0fa81fb036d2b963188ae488fb11f423b4c0f834a216233fcc0f16d50ac630c858b1b0a0ac200ec01d0cfd0ac612882b1039d302e12882a70f8930261cc8cd2970f0ffc5c34555876e1552601c2f50c5220f43c08e00841f059c107483d838220f239dcbef03be1cea16ac2f504e20b52546c543151910ee20e843a8ebf17bc3af4bf9847a07222b6c3f10ad92d5e12782029697187c26d875a825b2b445a5812d16ad2fbe01d8bee97ef00ec02b4bf580560d7a5f9c1991ce52fc62b9861897df077c02a4bed8c52189c5094beb824e2f8e00d8be285af09c416b4be982ce049a5f3c16b02191afe11a8d950d7d2f8e017835e97c3052470b80fa97bf081c6cb4bdd8332092c0e74bdb87ea0cb473c4bd996360ddc5e6c00d002638fa5d3c5d5174d08962ef822495b70edc56d4b1784a60752280c5010a4919d633a8b1697970f84206479b891a1e6a5e2c6170c2211ea452c8a9092622925e0c5e70f4d2efe1638d7c977b0bac3ad4b9d84d20c4a0fcc489173a) (ReplayFast.packedGroup 6 0x8c45618027002a00843458abb159e026404a80d7005e143c35286b30d7237bc38e8739076613f4003831d088a2b2c4f5838f0d25023e55f8231158600a4013822d002a08f45638021017208dc560802d04ce1b7a00acabf159e08dc5608231158608f4563823f15aa023c11680d7005a00a41ff8ad3002a0c141858203051e09fc55d83070b6a143c5a782b917c22ada00ac23f15aa0fe456683fd15960c741ff8ad3004208dc5608231158608f456380990126035c017801b004e0b3414082df15721a9435986b90e3a0ecc2cf83cb157a062401d801483df08b4279802903de0aa46ce8ab9021a035c222846515960e5410e8acd175a1c3c6d8873586e61a9210ecd9d005e00a4154810d03de0874392c30715851c7e1fc85b31b95087611a822f15aa087456046d782b231641548ac68d3730e428683e5018e0e84564876b075e1cd433d43af82ae054c0ac8ab715721a6c563437d8052042211dc3e5018e1b5a0cec3af18922b4c0cd819d08b22b4456a8199158208ec03183e7018e0df45d78ac9084a361423a8ab702ae1b5e6c9876a88170f9c5668b8b081616ac18d8c3e86fb2b5456083f506fa2b342e185ab0a1a0e743468a70875f00c473c8bdb19ca0e241ef83fb159a2b5456983af157e066456085ab07460e845688ac91aaa143418d8c3f0f0d0ebe1fd8ad307be0e3c1d183a115a22b246aa850d063600f43c386d70e4a076c38c8abd075e064c2d58ac08db3052406b80031a0e323c36c432982aa37bc0638c8d158219ec0048743047a2afc2bc8e08802305540638ba301e619ec6f7870d0d46040407d84450012004441a8ad5166a2b2c1f18763191a158c38f40f3818e1dac564832900ae0e3c1ca839d15962b44079857f08b20e225d1c155018e00040038003007603ec55e86ad1b8e26e438b85630ec62b2c2c38ad5106b0f9c1208dda8fef2b04031867b0e862b1437dcac702960c3455d417983ba2e8a097c06d07ee17f456a8acb159200a437d85630ace2afc4dc82451cc22af4025851b03a200b40bc84bf025e2ada37dc3e3018e1bea205c0c7159a2e2c1f0840a8e27077456146938186015a229c3911bb1105e7048abe82d7018c5ef41458e260dd2014c145071e2b3c0638693159600a455f80b5073a0e645688ac9066e2acc2a785630aee11142328ad315aa2adc110823f199220d456381651571051656780c70d262b2c0148abf028a0f9c1f283e115aa2b4c566816b02da059c1968ab7158e2ae414a8c371ab21a04111ca9102c71dac5644145959e031c0148abf028a018400080091572058c0b28ab7158e114c20b414580522afc3fb8ad5028a08c466841458fee2b5456780c7044600a455f81451cce077466847f7959e031c1118693159600a455f8145016a08fc6ed8e671bde076c3b58057157a2b2401a8003064a0e842af8385088e0d7c22287f71b8a119455b4b6f95860de62fe8ad484b7064c10b81fe8447096c0148abf047a070c0df8ac706f2088a12dc5630d262b2c05a825b0ef70cdc564425b959e00a455f8145007a1dac12d867b03821a8c3a1806100122ae407d8163156d1a4e5678029157e05143498ab702d2058c0b5815d158e2ae45698abb047a018406583951a891bce1c886f28d272b3c1f18029157e05143498abb01961dec2288ad302da059c5638ab91a0e08f414a8cf08ef72b3c3498abb07c6032c36e4693959e0f8c0148abf02b605840af8ab915a62b1c06384510ef508861f78acb07e60fac56a8acd065a08821bccda900b5096e0148abf028a36ec0308ab902c6059412d419f833e080a12dc293158d088e0b4816519ce2ada014c02909f21a4a103cc65158d037e2bf81d080532adc01480de839b2b0455e8ac30446081c4bf40df9576057c563816115a6037c67c8cdc81bf2aec0af8ac702b62ae41bc819b03322dbc560402986f2030c06f8ad519f206440cc8abd158200ec02a867b0d061a8c377802904b62b1a014c14502ca00a468380fc81bf030c0a28ccf18f231ac00080030076370455e82350476037c56181cd158131ae1bc8c79018605146358055001237ea635c379028a030c63c8bb91b762ae41208165158d13d61f88ad486f3051405983791bce074470481d5157a33d4560828f19162b54031823b156e2b1415384f5159e2aec65f80c702b6341c6e043798af22b54679857915aa15fc56583f119f60de4569816d02c231aa67dc0b3039e064455e8ac503be2b0c186830718d713d455d43799596114456a8563028a0a3c08086ad0e2e0de41bd8053001a00446e08241047631ac5634cf9816639ca5b7c2e716dd096e12d8cd099eb2af40ef8cd099e72adc0b48ac702d6313a667c3e7159d0de6228837898f30a3c349c0b318f2073a27ac0c3158e051405984f5051e151c5ee81d5157a2b042bf857915962b541f88c8d1bde32645fb44f581862b1c05a80b301be2af40ef8ac3158a17f456a82410d262b2c2bf81d11c1213d456084451892018c56983f3199d1a4e0a2824107e21a4c2288ad302ce2ae46838cf180c23702349c713199e018c0068ac106f6158c70440df81862b1c05981910fb6379c565857915aa09041f880df0d25339e61b8ab88d272ae40b38c4e8cdb2f740318ac081bf037c030814501661a4a181c28f039d07366c683031b0d03de0cc8ac100c6)) (q (ReplayFast.packedGroup 6 0x4140708ab900c200546ed8dd50d2e367c01481471596159c02f8dbf00260a3c1bd84450219051e08280e11572018400a808f016e0394071802f028e05461c78790828f399c7258563007a1dea08ccccf018a04140708ab900c200546ed808f016e00bc01481191596159c5db8dbf072e0a3c6658ad0823311c473c83850ac60e3c7334105811e02dc05180e115720394071802f0042009c0a9814702a22b4c55d8ac7041a1a2c1288ad515862afc0828acb022f2b64567408f81c22ae407280e3005e045c1678acb011e054c569810588e2354c73c408f804e0084014811701720ea455d82a105722b545578ac307ce0c8405d8119158e023c55f80e11572018408286bc87530ae456a8ccf075104161678acb020a2b3408b80e11572018407180150ac62f6c6af833715a62b2411d8ace8753038455c814700c2005401380210052045c05c80bb0d321ca41678acb020a2b34071802f0752158c5ed83871abe0e3c569867d159d0ea60478abf01c22ae40308015004e00840148117017202ec34a8db70642046456380d706e636fa167c2b915aa0c8401380210052045c05c80bb02322b1c0478abf01c22ae4030801501ae159c1f882cf1576051c34a8dbf1b6e0dce147837302350b3e05d87670541041615c8ad507da009c0108029022e02e405d8119158e038455c806101c6005406b82cf15960ea40828d5f060a2b4c16681531b5e1a921d4c2cf15960ae456a83ed07520c8401380210052045c05c80bb02322b1c0478abf01c22ae4072801501ae00bc73c8563077a30a456942cf85722b540478abf0ace0f2a15cc32100520464563808f157e038407280e3005e11342b28acd0ad20ae42c186190b6a30ec560828f020a39bc365871907590ae608b802901c2038c08c8ac7089a0c840138021017202ec55c801501ae0ae41678305059a35b456182610dd636c43528ad308e608722b4c02901c2038c0728119158e11342b28acd0ac616041e58aca8acb16cc2db82cf0c31113608b8119158e03940718ae116ed0f2e1908027004200a408b80b901760464563808f157e038455c801501ae0fa41de8ad30796051c55d82a1072a103a1e5c0611b7e2f641478c60877b01840a98dbf0d2a0a3c6db8734875b167c2a183b319ca0c74565432182322b1c0478291157d0b4e1548ac4859f0ae414c411782322b1c0478abf022e0a460ee818f98f62b0a08bc0e101ca045c56583fb07ea133a08bcacf011e2afc14b818f158206341ef80e11572018400a80d715520a4456a83ff07f22b4c5668153072a0c7434a8ddb0d3238fc6db8dd50e3a15942b486a5022e2eb41d983ad059e0b4c22685a71cd90a460c683df01c22ae400a805f0ace1b4c579871702a61d8c569831d07ee2b320c7c119158e063c5628263855231620c7c3df011e2afc0708ab900c2038c00a86950d2e376c34c8db71b3e1cdc6ea871d031e2b5413183f515962b3c2b387630026017c0ee8ac30e4200b463881fe84c7038455c8061002a0f7c0478abf0d2a36dc34c871d031e2b546ed8dd501ae00b4566826304060b343528ad307f62b2c56785671ca1098e56683df00c2005434c871d0b3e16941ef802f00360ecc1d8831d06360ef45658ac907420d7a0c7c3df01ae00b41fe83ff07f22b2c5698acd0d4a0c74131411981c22ae403080e3002a035c01682ef02a2063c14b83211b6e04641ef83fd07fe0fe434c8acb15a62b3438e86a5063a0b4414883b28233063c07280e315c20c846db818f052e038455c815105de023c55f80e501c6035c017802d0b061acc56681190796333456046b3805e063c35984fd15960a5c0708ab900c200540a880e301ca160c34c871d063a17e42cf83b28d67063c14b80e11572018400a8151011e2afc01780e301ca160c34c871d064236dc17780d7005a2b4c3598acd0d4a0b4456083cb0b6a167c30c83b3063a2b2c23a8ce48d672ae408c83bb09c6132208cc59f0b6e046456045838b062b4c1f783eb15962b342c4cce50e3e2f2a2c1c4fd19ae2b2a27ec47119c90c860c7829701c22ae40a8806101ca038c00a8695055e2b4c56783e307c22b2c56684710b022f6a157c3e5159d063e0c78297818e2b3a148c59f07962b020c7cad501c22ae40a8808f157e018400a8aa909fa160c34b8ddb1b3e37540c7844518a62b2c2b386a106f6004c190831f03960a5c1488ac50cde1dd41cb864515a2193c486418f989e160c017818f15962b145f3808f157e159c0708ab900c200540a886971b3e0bbc07280e3003600b414782af0812072c6df8619158206240ee87ef157a2b0c29e81fb1b0d160e07180e107e60fc41f68ad315962b346af8bda89fb00a427e863b0c7a043227ecad501c22ae40a882ef00c20394071801501ae00b430c854307962b041688ccf0d2a36dc08d43cb85c6080a047c4f9011d099e2c185890c31098e1d982cd193d081e014810d0c762fc2049c02d03a1023e01681ce802b0054116802d039e00540478ad50482081a047c015045a00b47394015845a0084013802d00522afc118823715862b0400a808f04c607fa047cabf046e2b0411e8ac7011e0b7c01780270042006c1408015047e2b5401685b501262b4c10e84290fd211cc075421d885a32ba049cabf046e2b0411f8ad50b6e2b342cf823d158e023c16f8ab9059a) (ReplayFast.packedGroup 6 0x2afc0478ab7052a032205fc091157e023c55b814f00c20234565801501ae0a5c56783e3158a02fc6e0405f80be2b540478ab7029e01840468acb002a2b0c06280e10d321c5c06683f907fe2b345698acf063a11441ca8374819b023c55b802902222ce402f8ad51586024c066828f01222afc14a8ac701c62b4c062814f002a01840708e291b62035c014873481c7009c01080b9005e006c01687d118be0c1414087e9043a0b92070c08f156e024455f80cd052a2b1c147809300be2b54088808d159600bc00d8021004e00a41ef83e901722b343e885b7060a0a0414c40cd9586024c0488abf011a2b2c0478ab70042009c01480cd07be0f8c05c82a10eca2aea066cac301922b1c062805f15aa023c55b814f00c20234565801501ae00840138ded088a11442258ad315a20ffc674820c8193024c062805f15aa024455f808f156e053c030808d1596005401680c91c520334071871915820b34101859f0b6e2b3418e83b281930234565808f156e0084013802907be0f8c05c82a110d62aea049c05f15aa024455f808f156e053c06b8255049e2b1c56082d10192046a02fc297011a2b2c1f88091157e023c55b814f00c2005434b8d9f01262b0c0ee805f000a36ea049c08f156e024455f8093158a02fe14a8cb88127023456583f1011e2adc0a7801500c2035c6e04091805a024404980c5017e2b0a049c111012203940168093049609445608ac701c20332049c091012503960468acb011e00b41f88ad504a6075c13f842d01d50246016809104a2025e63281ce81230a5c2b18ac70ae615e4048808d15962b541f8808f02222ce455b814f00c2005406b802f00360084013802d0d3237b438b844508a2112c5698ad1012e2b0c5cc8acf04fe09f41608d2d0c9e394425a8acd074a04ba04bc08f156e158c563857915aa02440468acb07e2025c01680cd1582038c16681fd040a023456583f1011e2adc0a78061002a097a071c08f156e01840a780150e1503360478ab700c2053c00a86970e0a353204bc14f019902460468acb15aa0fc40478ab7029e018400a80d7051e039456180c517ba38a45608db119990236046808f156e038c55f8295158e2b14048814906122aea048c08f156e02340718abf158a0a545638725011e2adc04b80910ac6005406b802f018a077407f83fd0d9e356407e8445070a0e3c0338e6681ff005404b80910ac607740478ab7011a0a545638ad5018a1af4130800b15ae1bb2071c57f0121025e0488acf07ce15dc56a4091959e00bc0488387071e023c55b80c701fe2b4c0718097029e2ae41d08ac90ed61a14394840d09862e2a071c02f012239e404780c7088a2adc06b80fd01c635641f3868104462b5207fc0c7011e2adc0ab83e501c700bc0488387071e39e4222808f156e005406b80fd1b8a35640008b968123023c55b801501ae0f7c1fd83f515a62b34567815700ca031c6e28acf018e023c55b83df07f62b4c0ab801507ea2b3403287430cf600bc222844907122b441cf8162811b02341fd8ad3011e2adc1ef8157159e031c06b801507ea2b340328dc0811b2b3c017808d070e158c1c28015018e0244569845d15a2046407f839d15861aac6ac80e31b3e1a0455f8057000a072a08cc02f011a0e140488ad308ba2b4400a80ff0d5635646cf839d0d02040c0868abe8123031c017808d070e158c1c28429088a023c55b801501ae055c1f28ded00c2127c55c8abf01ce099a046c08d1ab21a040488abf01c62b0c5678103818a1dac5d78ac881c700b40718245020502460468d590d021aac6cf838f002a043408c8ac30122038a08cc3a102c62b3a082c10500b104360ee8179020b00140e2408d871e023c55b810d158e0464046809702ae038c5698ac3020a2afc0ee80ff028e2b3a07fc08f156e035c22280fe828f005401780291cf2158c0e48cc30da5041612881048233023c55b80d701f504360478ab701ae055407d40e3811e2adc00a80d7005e0434122824704862afc5638ac102aa018c07182971bb504360478ab7002a035c0178021004e00a405c80bb01a62aec0a480fb1b82356403080010d022ae402b80e701d20542082c08f156e00b40ab814f15a62ae426080e704ce0742081cccf15aa161c0e840e5848a00b418140e39b8e37cc0818c930811038614781d281931adc38282951a99023e00a80d7005e038407180e515720184047810502322b541248255049e2b0c5638ac1018a0b440a980c9159613f45698589159a1a941f58dae8193023c08c8ad504a62afc0a3824f1582092456181dd1cde0a3c014810d011e046456a8253157e093c560818d002a006c1248ac303ba038455c8255158e0b4406280e305ce041403080e501ae00b40e6811b0d6e36dc717869503d20fbc1028ad3036e11cc0644147811e046456a80e115720954563824f15820b4408280d7028e1b2a0a9c11915aa03940718ae0823304140708ab900c20394071801502a604641038d531595081e1f882971c51046604781191586091455f80e11572091c563824315820b4407182e7040e2b2c2b388ca840f023c08c8ac301c2091c56380e3016e00bc73c8d5f189d054e0708ab9011e04645618247158e090c56082d1020a035c0a3cdb10235046608c8abf158a038c072802d0556081c0e9411983ba031408c8ad307e6))))) (q (q (q (ReplayFast.packedGroup 6 0xa54087415187c6031c5628307158e1bec14a8c8d1be610220a3c011005201b47308abf159e2b2c01585fd15aa08fc09781db157a2b141348d6d060e008c00b804d158e06dc55b82950b1a0b1c413401180222b2a097c0c70ecd004601585fd15aa2b3c1ca80c707be04bc55f8119157a2b14186830715762b1c008814b17ba2b045fb8def191904be11f8ac5061a0c1c55d8ac7029619c456683f7189d04665df8d8c820b0e54639408d87da0e6418d8c448057041455f8563005217f41328ad5159e08fc2b38acb00a200ac1c783a307422b44564803d023239a405c8ac1011a01b4205830b0a262aea08cc3fb07ea2b4c5668065023500ae014802b07f60462046c38f159e031c1f387f70d26023208dc3a115920ebc11d411995a631ec66c402b80a202e40158386820b158c4dc809b0a35040e00a837c81c30f8c1c88b0680f72b2c55f8231018e0f7c00a802915b22b541fc83ff159a2b4c032831d072a01ec34b87431bb6367c33d8dd506ea32cc147810480f700540148157156e01ec5d687150e2e367c34280e10209040656a83ff15a6031c1ef819103322af4560822f02d61b6c0ab81590569037e0ce80de81ff03a41fd8ac301fe39e4222847118922adc081867b0d46040208bc0c704a2092c1298ac715822b540aa8063106904060e981d1051e09440808155158d03fe07f8ad1073a031c0188317064a0cb45648acd07c2382459b8ac1188a2b5207fc3a319b503ae56280eb1586004456740eb8472078c0318cbb01860a3c02780150052096407581df158a2af435d819107be03fc08d8057022e2b24024811882370f7c0278015006a00f4564811984222ebc56683e9159503fe33d80ff0dfe0b3417d4117871e0e4c1cd822115962b44569857f19b503fe00a80290cf61a0437f86c11a9a05cc6478ab881d732ec1478ac3018a00540148c65158e03fc0758ac505560ab41518ab717de1b646fd40ff958e2b040348ab910920b443fa40eb99760a3c0628015059a09ec17d87010e0a37bc6e78bef05762ada074c51b159e039e5628011851e0aac15382ad05462adc0088ac681cb00ec05d869300b22aec0ef80d31585038e0ee80c51bde016a070c28f020d035e34186ef03ba08c40628260819b2adc0aa8292812f0fc45688235018a0e5c04b8ac100c6032455f81dd0ad9032656883971b7212bc56382ab156e112c0aa8c3c812f08d406280971c12077455f40bf8a7a158204bc3970ada105a049c109020e116c2338b3e8123094c2bc8632811f0c94548407b802a00a403d408d98ee2aea02fc245012d009e0a68dc8802b0234565805f157200541f783e9194e2b4a00acacf002a0a5c0468acb072a009c38b868500b5009e0468acb072a0244569809300be2ae45d68ca6802b038456a80c9157e02445698021004e005455d8b870e25005606680e115aa02fc14b8093011e2adc00a80d716bd038614b8093011a2b2c0478ab7159e038436e8aba81c303845618093011e2adc0648abf052e00540468acb0ace33241858ac681c3023456580c9022e2afa066c09301922afc0488ad300be2ae40478ab7002a035c2618acd00ca0a5c0668ad504aa2b1c0aa8e58819b0a5c02f8ab901222b4c2618acd0126032455f808d1596023c55b80150ace33246f08ac70b5609345604093852e0234565808f156e112c568844501922afc0488ad3019a05240aa8abb158e024c56a8acf15b20c2c56140cd81c2032455f80cd158a038c563808d159600546ed8def01ca039c0ee872481cf032455f805f157200540168af31c7e2b040c482df196e2af46c382051b2e2b0a072c1c106e2016a066c08f156e005406b80cc81c7023c55b80c9157e005406b8295019b03340718ad5017e3702071c0c9157e023456580150ace03846ed8dd51be6072c0098c9906ed03860488ad300be038455c40cd81222b4c02f8ab9019a03860328ca6819b033456180c9157e00546ed8df301c22b541278ac103ba39ba070c08d159600542b381dd039103360648abf011a2b2c00a824904862b54560856700c6366c20440c981222b4c064824b1582094c56a8063002a091456180c5011e2adc1288ac702aa1a6438e805f1572023456584c30ce62b32064c05f157203a4017801b0042009c01681cf03a215cc13e409387fe1a22048c02d01222afc04982510606024455f809304a2023c55b8157011a2b2c228805f157203a4073801501ae00b45d586ad0e2e0a5c6f6806300ca00345608acd06f60b7c2b1877303ae16e415b861881270a5c563808d1596035c0478ab701262eac6e38091157e055c22880151bda3234560824b017e3372049c091157e0a3c0478ab702ae00b40e98707039d02460478ab701260a540488ac681270234565809315aa159c0478ab702ae114400a80d7052e127c6f640918122063a049c0911586092404980bf80be2ae4016806300ca2b0405f8acc81270a5c0494091818a023c55b8157011a2b2c228805f1572005401681dd0122159c56a809300c601945608acd049e02fe2db81250405024e0478ab7002a055c0468acb08a2035c6e2409196362f341bd405f811a2b2c66b80c9158e02fc5618093005203140478ab7029e018400a80d71c5236c41b9806101222afc0478ab7029e02fc56180c500be158c00a81dd1b7d032605f8ac30122) (q (ReplayFast.packedGroup 6 0x1c33d870d19322b0c0338abf046200440ee8db3002a2b3c06a83e306ea004c0e2828f1c21001e00a8029020e2b0c0338abf03ba040c22280110176027c04e8015051e18fc0038ad308d61184568839701ca016455e803d011a06546438ac8800f08c40ee801107de00ac0a68abb05420e54082810d000e0f54369402b802202ec56783950055019e00a802909f2041a015c40300020412008c07b1596019c00883fb075e2b4a008c07b159600440158abf03ba019c04b8ab702aa2b1c01480511a1e2b04035806d0cf636cc73780f91121025e035810280db01ac567807b159600440158abf03ba0314049805b15920e3c192838480d7019c567807b159600440158abf03ba03140358ab702ae2b4c22e8ad1073a035c02d406b959e01b403d8acb00562afc008846508e22b44569839d0a1a038c393875c80cf2b3c036807b15960144008802b157e08c40ee80c5002a00a40648ac100ce2b2401e83990126392c33d8065001636cc56681c507ea0a3c687815880cf0324560806b00da01ec5658051002200ac55f823103ba03140148325012e376c0328acd07ea343c05c8ac7049e037c2b18cc500ce0e3c34840df80f62b2c0328acd07ea0cda04bc0c9158201ac03d8acb00a200a404b80df070e343c05c8385158e093c66240df802203140158abf046201ec56583f5159a07741fd8ad31b921ba413040c9959e01b403d8acb002200ac55f823103ba03140318af31bb6158c6f7809315920c9404b87e10d7e2b5204bc01100562afc1c780e2812700f41cc8c728123052455d408d802a00a408382a5158901b656782af15a600440158abf046203140ee808d019a2b1c03d8acb00a20f9c1f08ad5159a01b4106408d80f62b2c00a8029021211c41578ad280f72b3c1b3801100562afc11881dd018a00a456c807b072a0f8c56a808d158201ac12780b9009a2adc04987a11c6902360158abf0022077411883e3018a0e54207856315b22b541b3807b011a2b1c12a809101262adc08a806d159a0c745bb80e30b3e1c6c1d94093829e055c55c8ad30bf612ec32f409180562afc03183e3072a004411881dd018a38d2046c02b157e063403183e3072a004411881dd018a0054014808d1bb6100c6f98445021e0712046c3e3072a00440158abf0462077400a802902aa2adc04681c50da636cc33d8179000e042422283d4811b05540a9402b8022031400a804f005602a411682530496094456a8ac1158e018c56783e7011a2b2c1ca8151157a064438480930ac615f42f686610b562b145698acd012207642298ac881270044062802b045a094c56a824b15822b3c0468acb072a054455e825901260f9c0318ac50192193c2ce85db0c0102360498acf0056092c560825315aa02dc00880c5175e15fc5648c39011a2b32049c02b04a62b540088acf04962b040318251158e08b4062838f02a22af4049809701d62b2a04bc38f07ce031406f8563095e04bc257803d15920e9404b8d7c81bf037c080409380220314015822d04962b041c78151157a064456780630152013c00a8ac501d62b2c04981470afa0242075c57f023603fc56940939592004456280c50056094c56a824b15820944563838f02a22af456783e7016e0d9c18c83a7012612bc07582ab15762adc08b8dd506ea1114228868915a5024e00a80290ac615cc3b180931baa045c55b41518076077c02c86830dde09720a3c04f002a077c55e8ac5032212bc1568090825f32147254091850a321a015cacf002200ac56580910ac615e42be857315aa08d406f810103be2af45628db90a8e0aac56382a3156e198430c815515a619c425f8acc820303140828035000e00f401d876315922af438a855f03221bbc72081b681bf0f8c1ca80c50cf61a143868729031502460158acb002209640148de7157a00ec0ef81050d061bbc64181d1020218ca015c57f01be15fc01483fd0c650046561801100562afc2bf80e880572b3c561801100a200a40a3802b07ce0f8456a8acd049201b405c402b95860de4561802b01222b0411b8acf018e05440318ddb1be6102414781470022014400a8029025e2b3403680b9048e05665638295196904be561802b01222b0411b8acf018e04bc0a8cac515860c1c37d414781222b0411b8ac5159e031c561801100560f7c1fd83f507fa2b4c5668ad5025e1b5c0ab8ab6825f16ac03185a88123024456281db157a2b3c0638ac3002201440148e6906d60fec1fa83fd061a0c1c5648ad3159a2b5455d8ac70732019411f8e2c81232b3c0638ac3002201440158029158a04bc734809107be0fec1fa83fd157a2b4c5668ad5031201943f5823f1b3e054471f412f958a2b3c0638ac30022014401580291582018c11b8af11be6367c0a3812f01720f7c1fd869715a6054636b87c1156d04be560806d0ffe04bc56641479582018c0638249048e2b5456386fb106904be2b885770b862b542d5880081232b3c561801100a200a4734836b07ea2b24566803d07321f8a008c011159600ac0148acf018e0e541f18147159a39446ea872701222b040358e61157e17f42068ad51aaa08fc097836b03b62af2048cacb00562b3c0a38acd1ca21c546cf8091157e08dc20481510ce2054e1478209156d0246565802b159e051c5668e510e1e1c640088029012219cc56a410f851e) (ReplayFast.packedGroup 6 0x2c5a04cc2ed05d6275204bc05116b9024e30f83648123024404989b0812b0cc41c240939346024419d89a681230eac4d1408d819e022203dc83d0cee2b9203cc5df106101b629f81b1005101ae198838880cf19745528b7280cb175c2dd402d805a006c0db406385d62d1a030c5dd1a6d017e2f986c280b70d0405e4059920623c201ec03d120a23d424288fe807b00f447b88ec807b124c388403b91c2238c24988e8806b09a4187402b883e188c60c844109060cd443440298bc61582013c483183100565b882f502222ea41ab40138912003a008c28b066a2e42007c41506821364218400b90ae2fea004c3b70d39001e0d7828a800b09546d5400381a201140438d431c190006002828f00122afc0038ab7000200440018d8d157a338c67040038006003a002c003002203540048abf0002001c55b801100262b1c0028ac119c62af40c8805e800b004c5638009157e00140038ab70006004405d80150332002c55c8bb900762af46dc821715c5004e0088acf00122afc0028007156e000404c8095017609045d18ad500aa19ec19488228017370c65b84e500f100260048000800b00040028abf001308c411f8b6e800b000404c8005158e08cc5618acf01ce009a002c00101320012001c0010022034c5f98ac28003001c00880bb0002000c00982a100122afc0668c5b1589000e0058ac303ba000c55f40138016003e06a80108007002c561800100060f1a005c001199e0de2004ccd715960f941f38ad315aa161c07f40038322004405181d10fb615e427a8aca800300240008abf000600166328007156e004405d80a3039e07546c78abd03be2b0c069857f159e2aec56580f70db9000e0038ab7000602440088003000e2adc0a78ab90012000455f8005001e2b0c05d801500162b0439d8cac801705fc6e140038012000455f8005000e2adc00880bb1b76000c01d8dc1157a0a3c009400580c601940308ac1159a2ae40cc82df196e1dcc2ec84bd0cbd00060058011017600a45618c110016004405d805500560004002402b8022001c55b814915760a840ab8ad301761dac02d8ac9072a0e74565854f15a100160148ac30016001c55b8011017602943a18ddb1b762c3c33d8df3000a111402d81c7071e0dc42b1838b159500a663d8008801f001c55b801101a62aec0a48acf017602943a18dbb0cf6000c01e805b1ad63714564839515a211145598aca80170a44004c007156e004405d80a5158e05540058ac3159e003c55f8295071a002455e400f80162b0c0078ac7004f363455e803b002203a40038ab7159e055405d8b9917ba066c560857d191a37bc079400b801e002c0ef81dd00522af40c88abe8017004405d8007156e2b1c0aa800b109e2afa005c00f001600ec55e80138322004405181ce8017001c55b8ac702aa004405d8dbb001e2b1c0038ab70022028c031800100162b040098abd032600a4013867b1b6600ac2a38abe80570a540e240298022028c0ee81cf157d009e00880bb00a9004e0078007156e2b1c0ef8013157e0a543f840138cda003e563800f157e004c0308ab900ca2b340318ac11c122b142b9863d0546131430c4013800e2adc0aa80110176028c3a18ddb0cf6375456780e700262b0c564809303be2af43ed8de71596158c0704013800e2adc0aa801101761d0c33d80a5013e027400a80e71586035456282a3055a004c55e8c81175e2b2a009c191190d003e1478007156e2b1c0aa801101760294427838d03ba2af45618acf001300243a18ddb1b8219ec6f98003001e1dac02b81cb15920e542b18337159500260088acf000e2adc05d806300122b0407d836b1ab22b24340876a800f019c55f8027005200ac008800701a62aec05d8ac505522b1c0a5823d0e86018c0098ac080532b3c08183e307ca32c4565401380ce2afc00981db157a004400380d315762b3c05d836b15921dac2fe868515aa1ca4667802906da2b42009c067157e009c147802b1b66004400380d315762b3c05d80130f5639bc6f78ac105a62b1c0a58bf9047a20d42b1874315aa1f441f085b71599009e0038103004e2afc074863b0069009e008800701a62aec0818059159611c4569814d159e0f942328ad10a260e741e6802b0176009c036837f134a285441f806a80db26ec51887cd00d706f43a140278022001c0698abb159e040c02c8acb08ca2b442898471079a2b4c01584450176158c34d8acd004e06fc0e1899480b300ac3868007159e040c22283950d420de201ac02b0e1a00440038acf0206111405180e91b1a158c55e87c5173211b40c38acb0b5e3522015c007020600ac55f80e90c7600d4568845b1b0a2e640158c88806b040c008800700562afc074863b0cf62b3c05d809f013a00541ce80e50ed62af45648d8d03220acc643402b8e661c8c33d8011000e034c55d8acf0206111405d801303b62af4562802915a20e7428986930ed6126401a8ac9085e0dac2af8ac1088e08dc56583e30a32098c37d40298022001c0698abb159e040c232846115962b4c1ca867c8027004400380d315762b3c0818445017635ac568846508c22b2c56983e3029a00ac11e8ac503de2b1a003c103000e2b2c2328ad100260e7456740138206001c565847115a611945688ac300ce2afc00880bb01c61c9c56783e50a1a1042003c103088a))) (q (ReplayFast.packedGroup 6 0x160068004843b00346194217801a0b82104c00d05fd081e0068b4083ff003447941bd801a0bc20abc00d1b45054e0068aec827f00346b640b9801a02e2019c00d006503f60068d2c81db13ac0bb8128818730bc4ef40bd903a1dda058c4db09b22532009c9e513ae004c4ed40af89b6134c4a840ad96b2277204fc5dd1ae9021626c83410212180c302813f017902060808b6a80e71794040822880a30ffc740404f801a152a026c5d71ae901061a286f4801b0034165800d009e01cc02084a310bd0106020800d058a13cc039804f00a2013441d8637185901ce027800d05b21f0a027c5e9009e1fec00684f70589013e00684ad009d015e1c98c94809f0034011c6510c220a22006c00d0f51005e2f08d36801b17a43e9800d002e008c1c78623009e186c3fd84e109c613943df87bd0f4a01cc32283570eee0bbc075831304d21eba011c6230c36003400b87fb09e620ac303802309c2138c27284830f7e1ef43d2864505161ddc07587af02022d4a027c7fb015a027c0b781850ff213bc3df404384460a2a012c28b0c2e20da010c28b0c2e10f2006c00d002e02c4012865f0c6a2be405880ad0a12052a006c017001a12cc006802100a21f4c3d287bf0f86081c19a83a6801b0214010800d00a201343038ba10906111400b87fb071e00e402180c7009e143c28887d30f4a1efc3d9805702e2192433d87770e1a1a8c3958b8502a62f52027c021001a2e840428043013e005c0568185088a013c06180af183d030e010800d1742181c011828b010a010c06381a3090600e41c787d30f3e1e943df87b3102a015c32580ed0376163c33d87770cd21f243a383390a66154a057c051009e01345cd8c1702ae036407e8d590d89010e04f8017015a061402180af03ba215461340af809e306a021c0390c0e120c22280170ff60e3c06187d30f4a1ecc02b84d702e218a433d8def1ace1a8c5c280430f661e7c028804d037a376c1f78bd0810b00840068ba1013e005c05681850ff6013c05780850c762052057cb67169a143c5b1408580a20134616402380a20134592400d977e021400b80ad084a008404f818504ea0034241845f0c321f4c5fd84f306ae0bbc59e8313015e008c32f82170b6207fa042c4f3001a120c3e987b70d8e1eca010c02102de005c3fd87d30f7e0824279882b177e1ecc21280848413188c3fc412998822b72021c04f009a2ed42878bb08043005c5df8129004212cc241804282a7054c112831f0861010e3e980430f650216028804d090218e431d87b718061f2a021c051009a205c21287b718061b1c3e584f306dd008600b87fb0042003600b86070cce18ec31084f3088a1fec1c78051009e1f4c3df87b30f962054269807306ae0ccc17b85eb05f2082464e800d1acd008641587d30f7e010c3e14017804230bc2c985df18d21e9c13480b1015e02b404f801709d613a4042821d0a462efc5ce8305037e17e2010c4df0cbe300400b8023036e00940588635004208dc1458bfb0c2e05aa11bc09f002e1c0c0bb8061010d08d6277802a8467137c620422f89be30ba116c4e117fd08ae26f852a844b0f8c1ba42238c2e1102104c051009e01341048bb284430cd41ec41098b9a042210ec59906c5081e244867509b6081a10dc5cd0a5e204210ac49d183108465d28bc6841b1f7441b41fb83f62cf2006c0c7001908262b38bd2840f122440f41a9883e0d2c0d4420385d20bac49741ef809216120f5c2e905d6248a0f4c24d02e507664de82ed1261075e277844283ab029404341d18b5633020a2c0690f8d003661e800d0289073630e861f1541072e696844083930c641f88dd6838f1864216842b006507161e887968387063411b81ea837f07d473e419f89be149a0cec61b1c0d066e0b282dd1861063e0c78387187216fc32e85068333137426c894e832f109423d41938c1e1834264865d0b79064640484db09b225920c7c5490772170a0b4c2ed139905760b4815d0621062e0c58a930ba2281a0c5c5cf0b9a27c20c4c0950b15006600c8bf482b32d440ac418783e616fa06dca4509ae24fa049cb4b0e7a187c19d84070922024c28e813101b505e627f882882eb13cc40341738c22185c0cf416b898e13320b1c2f51bf904062e68100814f18ac053415989a60cfa0aac4df0a01054e1f186f282a313b458641138bba044a0a7c269044905362ef822a8297138413541478ba61d7a0a0c5df16f904be2e985c0825b174c58e40e981d2121a08dc325065e110208bc0cf0f2d000e10d8002822b0fac1df850f06462c4c3c3410f82ea0e5c47e406b8c1a1854035410d9c16155a084c4d50682124c33f40cd892e033439e873f0e8e1de43f683c8820b139442d40ef8bbe182a021c4150c4e124c26986450ff21ddc3ba877f0e561cbc3a0812d103e115c20d85150086052407780cb0d3e1b32081c4eb1add040626c882e81ff186c3d140fb8c3a14bc2e68197079103e620f88570d5d029e29a80a681ef0bb403884dd1a760852079c4250c3103ae2e88c2081d303a4247849481d3234c24488d481cf050424588ec81cb13446b840e385960a1c308865080b714bc02d40bf8baa02fa070c2710ed1037e16582d881af14b430186650b790026004861315b5034e6b6831281a3152c06040cd89aa256a064c497080a13ec42840bb8af2) (q (ReplayFast.packedGroup 6 0xc6626a8a42859b0b341444317883e2da41ae4303866a0092014c1b1069e00a217fc4b908ed0bee447808111190bc6030888c814f070405341ef851a07bc10642e7834a272a16dca7f09aa2a6a0b9cbfb02e60a2a039c1a3066a01ca036c5cb184100a6055806d0052185400342cd8c2e0b32094c5dd025109ee3f9827a85431fcc150402189de00820e6c61b039907a616d81e885cb18743b6407b8c6201ea11ec23d1991091e123890c80db20cc036407380e62cc435a42e185da27e20b4c2e105d605a2170c94105d2249a085cb9302150b7616e82ed05d2252216fc2eb123d0b764e982eb12590b462ef8c68840f18ec30a82d1040d0b66003881285af18ec1bf841d093a11da160c2c10cd50b4e3f98299804a0a6414542d18702162a112ce25084a0892167c1a315f5054630b8151059b0d5410342c5890614ac01e428392de0a0c26e8a8a85830d4415dc0fd079d099e133891305da25fa15cc97305da27fa15bc2b7128a0bb44e742b785d20bac49442b593ea0bb44b440e1882a03843bb42b38a8a2402156c1ad16a903de07b89b709aa26aa152c537054909ee0128837036a09ea11cc2ad10ca08e2157c2af12da13644b142af89b6137453f4291923613744d8420f943e137449d41f18c4e18a4514411d88322cf408e81f10171048e09182910996185c10742918246133213ec27d168d064e148819284fb1814314862514f228844108a32831b189413e40ad815a06345434193832625a2156c86512d50aae155892b05d62742155c2ed05d2251a154ca310926289a153c031003e06dc14542a5900a11fa151c19b05110a86106828905330d441a18206852f0a5c50e84d914490a5e26a84d314350a4e0ae831102da1202069c61708f9029610382888143028c05080a502fe0c14069428f851e135c26e8a1c8523136c26c895e851f24d426a8938850725bc4ba428195ee27d42e58a9e84bf097c50d84dd126d097e26d84d91269097612f84db04b909fe48e84dd136509f63138629145509ee0d680fc84d717846ba426785d60ba4488400d887e003427384b6828701140a14217842e2a2426c8a9884bf26ac26e891884bb136448b42538bc61cc2125c2291341092649185d1129902c605888f8848f23c424488fa847313644b0421789a6135453e41e78b9a171c54a41cb9202124c47741c38b9a218a0ccc031003e06da0c9c4dd14f5063e20e8480831b136454b4179845a2fac1ae4163858e00d207bc4d309b226ba06bc1cb0171030e2e880f68163122447740af89de2be2056c4d509a629ea01fc427044900ae17780d6802b02bc0b1894e8027082410b400991be004c4598009004e192c3ba801500560bac122402b802a192c3bb8a3f007e08e40158079139100fe325877700f22724015806109ba28da00ac64b0eea24f403c81eb048900264598013002a0f4c45f803f0f0a058c30d80090c36124c6098263177a02b42e68a60807f0f4c45f8483007e066426d8a5d02f203a2004cc1305d61be45de8df905aa17342e3811103c629740048a6a807f186c60980851779005645986290026192c3bb87750df234bc3788015117e0bd413886c705d636245a2829d09e637e416a80f5022202c4061803f02c702bc26b8a66807f06340f181b901ea0fcc27986290c36018c13185cd0b8e070c36486e10ac614bc38e80e10762104c227803f099230e42718b6d14bd030e37c82eb05aa078c6fc81110bce29a45378b4b02c616845368a73084a2a340c9818f090102c632587770df20bac16a81e31bf2044413887750de218a417a829d03721b1c2798d2f0c3602c426f8c630996132434884130c1e184c0708d350a5e14c453b85d301ad02c61758a691696021626f8b5a80570bb442040158c961ddc4a9893d05ea36242f387a7129e1be40f589231bf20b540f388410222078c4ab80090161004e1238013002a235c277848317920a0a00ac0850492030c32587770df213bc620841f00f2005401589e2849328fc2778c4100562902042c64b0eee285c5058a1500f225744df8a0f05d213544204013848e1eec123824b00260212061c64b0eea34bc3bb86f914de058c53684e5084a0054061401391b2139436384f30c961ddc124872b185e197c2ee8aab04c6004c4ec4085848e092c3148a3f147228f4129808505de0972042cb9d1392265c57f808514821b4451b4253947a28e40b787f909e613dc129424b848e285c5058a111432285432584d30eee097c1778263137e2e740b7824a84c70ba4420424b8c46285450887f909e613dc125425f943228541ab879b09e6092e1258a12848f13ac0c08c411166091c12f84830a55091e314818105de0bd45ce8a3f048e290212fc35709e60f7212eca3d06ae1e6c27982539476092e2728249884a318c3e784b90a6e11fc23c83811871091e4e48aff132d091617a8d2f0dee35e427982d702220d72121c61d168504a6136860081df03bc094423b809203f2094c4ef025108e649e84d7147908de2208043084610840d781ab0065087e0a18047043d08a6114823707820efc58f423799d60f145904229964633dc1e18cec8313184c30b81888397060c295400d801a072a0a2c00d0289071e00681c681a30034068406d801a01b2112c00d06a5019e006806681a70034069405f801a017a111c00d190d) (ReplayFast.packedGroup 6 0x18540a0406b803e020c5aa801b0ba609a418685fd026235440718b8f01c1007e0418b550136006c073806b059612d4074811701aa02f42f38bfb003d02f600d808316aa01ac08b831305de0b2c25a80e90136039c06a80e103c60a2c5fd826f112221b444d88890c4e191417580bc822f006c0418b5500d60b2c13485fd01c22fec5c7406b8ba6317418a82871aa217f45c7806a8107006c0418117058e0b2c0998285061a04642f7859d0c8206b40da8559038d045e041801b177e2e241448615022e0c3c0a0c15f025a0c1208bcb890106006c2e985fd1b0e04c401180e08107006c04182cb096a045c18982ef0282179c2f885ef071616742af810f1ce2237a0a0c01b022e04662e98600822f006c04182cb188217f418380e11b0e106408b84bd0b49045e20c859d097a051a070ca8d174e1672041c5d3062a17f45c482891b0e01ae30a85bc807306cc08b8252803f226c4448afd110d006e00d8bfb00d600e400d8b550136080408c80e301d20504186818901aa007c2ed858d1802038410580cf05160714612401f81d20024442820b019e02340418061003e011c6ad83388313074c0e7857f0b1a0d0c00480610421046600d806b096a12c4165852302fa148408c828680d7006c5fd806a81cf2e64686831281ab03540ed81dd18ad035663f81df188501ae0a082cb096a03a406a8c0109a2006c04d8b550b1a074c2ed806b066a2cbc07382610312076c44d889103f2223a070c0e1131e14d44c6418998de0e546364129915a070444e406b896a1584035810f01cd03560a082cb096a03a4099803900362d5404d859d001206541898d0d03120d6c2ee865f0c020f442fa80d50251062618982cb096a03a400d809b021e1a442bb857b0c0219742ee80b7070a0624017801f098e022c19d41958bfe06546ba835a832b050416585ff096a03a432f84d100362d5404d8b99001200e41a58195031a099c44d831f11310656442818d9006076c1cc8c6681c326444c3897f12fa261430d818d01c219120a0c01b0519042e05b83848073006c5aa814f029a00e40678057061230bc3d38b57034e106202bc14f006a07a4143403980362d545fd81408037006c0ca8039036e015c1638285021619742ed85dd054e0d6c109810f01d2237c46c88d311a22fb40404213870a0cb46ad410b8216084c00d86010cbe137c6ad83430bf1084e085860100ae0a141638195007206dc00d858d0aee17dc59987b11aea0024108c35b021d015e00d8195007206dc074810b061e08442ed85dd0bf60a242ce808d06b6185c308861504ea09cc158805700121a445bd888f15be2232108c01b02160c3c0af860104aa2efc104cb89060900e60ca810b0ffa06c40d581af041216743d385750ade2efc01c8285038d00e61878b89007108260ca81b78596008a0cac01b096a12c4165852302fa148414481198c2e1a9c264410b803609a4186830b0bfe046408582bd0262008c07482110cbe13440a4c8bd117621c40ca889c826312c4291865e82530bbc2f38255017205940958e711105005600a81b681cf222c46d88df117e300c459401b81ce0b2c25a813304260c4c6dc825b003604c40248045036a167411581288263039c1658133096a084c1898db904b6006c5df8345029208ac09841498b3a19041568559067d04c61898129013e022a094c0e9096a035410485f50c02177440581b700ab0d2c00080950462015204acc0919bd006e109831301ce0b2c25a80e91b722efc04a801b003e012402281b50012043c348838507ae02d4093833a812b039c16584b501d2084c1898db904b60d1404a806101160cec0b28127181a00b204ac0e705960a1425a80e90426096c1a28bbf012a16742ed8c010c0213446cc810f036d02561a284b50b1a025400480830116043c2bb812881b3052409880d91b49096e1898bbf036206ac2ce8039035e06ac3d385750ade0cfa01cc009058600e408785770f4d084e07382cb050a2efc13483071c1a09942ff825b0cbe2cf426884df096a03a4198801b003e01240da859d0012043c2b8857b070a084c30c4331868a12d40748095036e043c1c48641066106de46e88751142237c0cac2ed063d02561a284b501d2163400481b7005a043c2bd8095032a084e05a8413024e04ac441887910f6056443e40e7851218441378b890622066c17783151c1a31742ff865f09a2039c18a85ff173d039e25880e70ca204ac441888110e6084c437434b992e0e646524115992e30746528ca1022a32a21a2c55f068907460ee8cab03a2331a1a3c1c114c5098664e83951949015606281dd04c238dc02a434596060d82031c06305da227a19dc12b0d6221d443c833b10ed0d0e05180b303090cfe6038275038d042e6be810a86730e140874057977e363a01cc35b1a8e0f443ec4037806e0e641ca8c90806f015c64d4001807200dc000433387320e4c5e8432f80920a32099c2c7180e04ca196c3fb0a490ca6273881881e303c43548846859b0d1416640b7816e37aa114c22914c90c9e49384dd13cd0c8e52384dd12890c8620f8317064e133216dc2db09b2134c54541ff891202020d9c1b10bca0a2c0d98615068d06ce0d88833051607fc30a81b280e714c4421807310b10c7e2e58866854b10d434684ff05490c7654e804306b207fa18dc4d913d1)))) (q (q (ReplayFast.packedGroup 6 0x5c02b82cb0b3a005c1428133001a01540068017050a006c01182cb0b3a020c31d82c7005a38442128c4c8117022c1c983991a11022e681839519fd020e31d85770ae2180422c86190cba11a42924023802e008c02bc01b0aba2e7a023c347141d00be44a82fb1135008e00b800d050a04cc165859d00aa003400d80230a06067a011c01700360b2c0cc800d050a023c041401d8a7600fa00dc01b002e0a1409982cb001a00741a18d5b004612e43dd8047036a06b42ac855d007e00ba023c01700460a1409982cb058e00342ce804700ab06ac0d787a70ade00fa023c35b0a8e023459987b100aa0022011c285001a008c2ac855d086600be2fc86008047003420e82850596167431d802316120b6422040238cba2b84300401d8036005c14281a302660b2c163800d003a06d40d681b10ab2022c023803f095e0c4c17781c7000214dc6ce847312ce00bc61180b71b950006000880b0f7612e400a80570046014c5d98c1d161603645b240238292008c0e0887e80af226c44b87e51131011e00b80470039008e0a481dd0252008c0e0861b0186239a011c90d0382052200ec01b002e0a1416582c7001a167431d8313003a12e412d802d0332367421281971be211da00ec00d0596167431d8017050a04cc1168be3003a088a00dc017058e015c1a185470036202c16587bb09720a14006808f036a06c42af808b00aa234445088df004621d202bc01b002e0a1409982cb058e003404781b5035a06c429e85d500ae157c045803f0cbe0c4c21281c7012a1e3423780c11652308a04ac2ef0f7612e40878039012a03d429b812b12aa25644998d8303821e0414d409588fe12ec19d403f8fce00fc019408f8b3a18ec2a180f28037005c00d80478abe08b201cc98101fa17444d040238ba20bb4433401b802e0034142801b0596167200dc5430865005e00d8039002e00e400d8023001a176c14586170c22185413c8c010ac2180428f8523011e0c4c6ce84808073006c0308b550036008c1458bfb0c2e184430a827902660b2c163800d0b3a01ac01c8309030605f47088523189a30bc2bb857f0706011a01cc2cb0b3a0b1c006831301ce367404a865d0072117429340958cbe180428f8e0281070eec346406b8ba617bc300402380360b1c00680230ba60a92023c20104ae02e2011cb9f0037027c165828b17f609e400d84b900462eec023822c80cf019c18e402380460c4c165801b09720a2c0cd80478872310419040238596006c11684b880370a2c13b827917f60b2c163800d18321eec405802300d60d0c6ad8e1100362f1406a84f302c2054c12981fd041625f44c489831322011c4c0406b801a0b1c165828b04f230643dd880b0626184430b8d9d18162f1406a84f31136221c44688931116011e3148aac80471eec1ad802300360c4c06a8e110122346c6828bcf192e031c06e402386b6184430b83090336302c35880d5012100862ed8560803f34c45eb401980920d6c00c801d004208ec21e400d8046007c02385970046003400f804700d635cc1ad406b80920b2c3f9828d059a30bc5824047801a12d425b87031706011c4ae835f064a2e0c0358177160901ae5c18703008e0d7c1958bbf03020074073828b0c2200e4634404989de13c41ad401f8046003400f8b8300d60084024843c80d700345c180231ae20d6a011c00d003e008c0358083059616441068cd507ba12c2041c691001a12d425b87f3004a046c0c08113046e1c0c0a181d5070901ae011801f001a01ac165820d09622154343406b801a12d425b8b830fe6009441b8181046e183c30981430cbe36b401c40238046020c00f800d0cbe17fc1878c41185e2b74600806b1afa066408540238106007c6178c011882008c006810f15ba2efc004408380d6007c620800d058e0b2c5c181d70b3a03a432f8c2f0bfe17ec2ee819915ba0024087857f070a0d2c1fd80b7012a07740488b0080d7007c620800d004a026c07180e91706197c61785ff0bf6177456e80090087043c2ce85630afe03541a5809118ce348c66987eb047e03146ae401f89ca003200dc0e70686073a006c01f02660b2c00d8043001a01aa024c421009225741af400d835a157c0da800c80d7006c03c801b008601ac116801a8087010c00d801f058e02ac09982cb010612dc21c843706520a2c5fd86110c2a09dc0a880bb01661a440b540b38bf6167425b80391072039c059852102f1020e00d8c51087a138400d4043803e0b2c00d80830036139c02140fd934226044d4891509ba038617680fe817720b400d400d81fa003200fc01b003e174c418405797ba02ec5d3401f803e0a3201cc5fb188d007e01c8bbf00ba006c00f804900ae01ae4ae8b04803f01ac00d84e7003d02fe199878a80bb301c02e40bd9b1626e4187406b851a006c03585db106101ae00d895d00720664035804906bd01ae035801b010712dc1ec406b804600e42cb801b0c9a03e202bc349014900e602b801b05a200e413485df18ba00d40af8b81030900e60d781ab003609a43fe85df18ba00d407e8c6902be177c1a18d5b02a6089c30081e915c1007e3ee84408037006c620808301362d5400f806b017a0b2c25a80e90232179c2f985ef0176167406a853d017e00e45fd81fd025e30ac10584df132226244bb8986817b026c1438d51061e) (q (ReplayFast.packedGroup 6 0xfcc311859f180609c416a829d03c606ec54686c90ba22a3a010ca470ba2273a00cc6231c0206743bb8021108217344c1401780ae300c1554015802e015401a828b119e18541378617003207340c581910f121cb432d86fd0c5e23d445e82f505aa37e46f287951216078c08884f30bce23a402284c9007a197400785bd0029011626f84c8806b015400b828b04ee185c00082c10316006401a861d121500d64308771119e091445e4021931617444d8401785160154022808904de005c01080530472097412f88251806069401a40538c4606740b4808d00ad008615b81930162219a00bc6230cae195400b8085007a19143bb8c4b0b9a173c010805313da011e60189c0808b022414580550002185c13b82c10c46023c0488659056e099c1558825008e069402240918c460674147808b048a2ad2047c5c51061023613382ab00ee2094601834105cd022e4a180da8113164c000408389aa134c4f3407194060ba452b406f8926223a035c5391149019e4c9899f0c52266c4ce81091331008e43380230339018e3148271053d015e0ec82e905bd01562cc800080a7186c0408645135a26cc3bb841515d5012e1a0821a8093001c052404785660694454848d114d0116031886e808702ac16b40398c2615241af8440806f08b460c83a5096d00ce01983b901a100263018008806b248426d89cc8047189431482a8804309f442085cd1395007e26c8a4c803b220c26b8904803718441bf80d2802f005c2e685cf13cd005e4fa85d114f5005652981a113f900362e788a2801318742a8400594b20ba4502400392d60bb44fb4001977e000c006800500021f7c00a8686800b000c0008005185e09a462e803502721f640bd824d041100160018b8300360004187800d00ba000c18a817b17120c14128817f016e00140de80090dca35cc2c8835b0c02174c1468585033201141c380f1002d00260008003001a017400482890c2e184413c81ef0f7612e417f802119dd005e1dd824b002e08a200dc0030bfe203a001cbbf0006000400e830f0036003200ec00300020034134805d003a05f409f8c0d03da128c14486170c2231341c1859c803b000c00680010622006e15184348033080c04c894a802f07440374003800235f400b8001001a18dc2cb8591000609a4144805d0c2e09d400d801903320a3200dc0b71ab62c6200cc265027e0e1c00f4017977e005c1368001003602d43da8001002e006c05a80188037006c00b826900ba09b41328001001a02e40ae8289003a0c4425c8157178900760b684b91789006e00b8001003a02d46ad801a80430cbc04b401f82ba0a4c0ab8480803b005c000826904ca09b402e80b9003a0c440ad815706b9007600b826904ca09b402e80b902ca05b41ae401b862200665c48ca2802f2efc001c001061e0c540af8343060a2e24000c0011ae600045c18017061a00040018049043e197a001c017000204cc0068003002b00541ee4003802e0b1c165800d0002086425c87bb04d20064016828504ca151c099826d060e0c34222859d0bfe17f42b1863b00aa197c00184130c26134409d858b0a6e0e0c08e80230011006600b82c705960034000821909721eec132830d02662fec14580090c2e18443e2834b0b3a17fc2fe865f040e012c09b818d012230d46028cbd16fd005e0008b830002005c024835b001a006424d848305960b1c0778c2f18822c1409e828b0a6e184400e800900360d6a00ec45d100a052a00dc335031e13cc00d801d101a23a448288af119e242c26a82e91459007632587770e8e007c25282f30039007e46486c71171007650080cd13dd006e449888d112a033444d40178002005c165800d043212e40c084eb09fe149a00bc00d000235dc16581030f7604cc163859d0c7601ac00b8a75062605ec00d857f070615dc05c811d0f4e095c0048b8d0085006e08780d300120b8c56e8135185d005e165859d00d600340008d7702061eec1638309002e15dc30087a70cba2b740048043050a00b40a18224802f0b2c2ce806b00020b1c08781050011000600d826b002e0b2c006813300420a1400d81ad036a00742ae865f09a215642af81b1058e36340d1830704b200042418459167600dc01c801f12aa24cc3b08958803f007c32588de803f1ddc3be86e30daa078400f804705da01c45b04037806e022c05f8295116a227445e88710ba2038200fc9e1038226fa000c017001a04cc18680010a5200562828503027d0006010800d0036157c5f28017059604cc14281ad036a00742fe855d0cbe13442ac81b1058e363470681a3060e0c343dd8425038e014c3c6846f08ea36442df8115000200540a48295003d014e5f287bb09a2043c0298537097611fa029c419025624f4124895903d6219a00dc017058e008414282cb001a17fc00d865e80470d2c00f805700a6008c14a823d116e032445e4057912a224c44781591135006e134802d0b3a18ec02b80f90035015e21280558c7618642b8847680430b2c02a813300ce0a2c02b84b90042156c5cf40218c2a008202bc017058e0a2c02a800d0c22034c13c858d00ae0c9419b8b75016a041c5e240578bfe2dca02ac01702660b2c163800d0b3a18ec13482650bfe17f4136828b0c2e1f141038d750112012c418835a8047344c1cc8d048037137c25c4017813e) (ReplayFast.packedGroup 6 0x26023802f001100fe17e81628057166c000401f805601fc00f809f1501007e00f84d1005630040008595042e01bc01f80f70ca602b4164852f0a720a5c3a282710c6219bc60a807509b21054541402b9ae601c200fc071005635cc577801e805700fc1028071150200ac03e407f977e006402a80ac80fb29442698a54805700ac56e401f80fa007c522407d89a60c6203acc1511d900fe2688c2f00e235cc01f407181ca202a019c125006501be06f800080d70b1c5c4406785ea233a032cbbf0031017e2a185ef00c901661a7827a80af21b426d888e80a7174402b40518b2602f2027c61d0385012e4468341111d011e1a6807f03c9011630e84d9009500fe041831b13e500be309804f023e2b6a015c02f0c2600aa00cc003003213ac0c087df01da028401ac09f002a050c381822f010d006601a8483183200d4000809f002a068c00c85cd104a164c02c40358002000c01a82d30c4619143bb874700a613bc20f82ce806b000c0318003013e00540d18001008638043bb87470c462bd416d854d101a2b7463e80ff0b2600d2004c425001100d652d82e9141100be1db8b14805713c41db80650aaa0484091805080470edc2718e2b0bae10941da8e7f16f2059c1ed807d043a017c0c3401797822bf2001c09f000500260328b790bce2112001c02b002a068c0048657104a1964000838f004606bc0d58003008a18743118e011a7e1ddc3bf852d0c1214c43a380170e8221344258a8b14462a542ab8275007e2a143cd897709ee123417b82f90a2a145c02384548057008c00a81a30012195c41286590002000c30e86231c0234fc3bb87751a5e00ac2c98070801300540d18045005e00242688c4100d500be01180030b8e00bc4da86231446022432381e70efa07042978753178215aa017c0010b2600bc03c8022805f00bc0118003116a3804473877d0ea614bc5e08ae4805f00d4311854d0c86000c4d58493005d00d62e28015004606bc0018045135e287454482691806291400c803500cd01ae00a81a30f1e0a0a011c54d0112000c022806b00ea008c00a81a301fe2094037402389c2008a035c0150346195c412806a80eb0114405800d01fd00ae2ec8275169207d40154003808a000c04285df002a17340d186231c02209403a87770a621d1c2ab83411062025c0004085988213442e680150346380407f88250eee1d1c2ab834109c200042c982690bbe023402c8275006a2d22001c003002a00042e680450c86068c3118e0100ea1ddc29685310e8e0a0c2ab80ff066a0d0416e809304ea107c30c84e10876164c3204003988213442e980150346173470080ff104a1ddc3a38557068220c40008593000501c64b08bbd149101ae4f682ed12c101161178015010a000402281a3046601c4004806b094e3062038c0150346188c0388d3f05da14c44f7406b84be0abc12e8b1100d5024612c80c2811b25ac1758a4e808b023431480010b9a00540d1882500ea191c29685310eee1d1c2ab8335068201140488009012a06ac3fe81af0576025e2c98aa2812b00042a0809385c225b2048c541055d011641280010ba631042c9812d18d213444b5800905d6000c5278269008a06fa047c2751ac1023600080150b26068c311808d0b9a01d441285311469023631185d318d217344128647144e1ddc1a08b948117217407f40778c4e07fa038c62312c6245c57f892480df2a2426b896080d70c9c26c84db1249019e0d881fa80bb138418b40418842010202bc4d90125011e06581c8802b00542ef8269008e18040a7824f02e5011e00a82690bbe18040a6814f03e6179c2f885b7060239c427982ef173a033c0a2828b0c2e133a022c7a70bce17c473882ef173a05f40a940438bbe203a01dc59312f10026004819c802b026c00a40198c8600ea00ac0010b260064321800100ba0a6400a40239882203200cc0450c46008c449806f00aa006407b8e010eee011c1318042808f260c04089848033015407b801913160ba4021cbfb00cd008e70087770e8e011402a86430046072c03580588047011470087770046010c5fd8747008e27dc527821704c5011e29c89c318062732021ce010eee04045fd87470086085c4f682631491010e29c80471395008e0228055015a01740218053004638043be875317f601c402b82e9141a029c00280638ba6203a02bc9c51806273a029c5c5101d011602284eb0302149c2798ae705de37fc2ff8b26808b0174021c643002b2fec00a403585de2ac46c4400d98960034231402189be1d5200bc28312c62ef4525401383ee004a00ac01500aa188c03b80011c021dd43788021006a015c021801705ea2bf4138863b06fe2b9c031829d0bce13cc07a81b90902184c2c540439c021ddc3a3804302d2227c17682f3068224fa021c6571c021ddc3a38001093a010c155822110a500d60108e010eee1be43a38623006a0674022805304be1b9c14740538c4606742688e010eee1be417a8df902ea2b9a022c08b00a6109427f84a10dce14e440d8238806b20342e685cf1396270416a8c0303c62a344f640219c021dd431182b7008a06744068021006a27142e88a1e806b0bd401a407784ce0064000865509a20974148843b066a010c03b827e80a7272c26e8920808b0c8c0c98245041d00d670087750de21ddc37c8e7115ce))) (q (q (ReplayFast.packedGroup 6 0xb4406800b00ca0eec05a81270026022a005c009002e00140328643056e301c0008e0103522efc3ba8015006234bc29b801300160ae41b48b3d05de35fc3cd84f302962014007801905da25c2007c49d08fd002600280090022005c007801b003e0194010897b1252007470089450eee1dd413a87591a5e16b4044897880432efc00f806501fe0adc1768275140a271401280891405002600b800880370084000400f977e001400b801100ca003c15a828101fe027c0c9400f80ca000401181f10c8a1df43a9800f006625ea007c06509b622ac176800f01fd005e0328909045e38043be87530022019400d8017007e000451780a7005d005e00d88c7177e019400b8a2e806724ec053803a800b2efc019800509d601640c0803480670014275885a8063023c00a402f8b262a9a002c043000a00262e28d75101900165df8add0002190c0328011005e007c0e580ff0c9600143be87530b260194321803105d200246018a02806328340538a56805f02bc01b4013883e137c00082c10016129c0aa8013045605f406b40138062028c009402983562d5200ec2e9008d003e45585cb1211000e00180891219000e02a890b001e000c008852f0052026c45e8067003a2f0403d401d80aa242c0078003013e23a4457801d05d2011447a402980aa242c04f88e90b9a18740078003034631f43a5801d11ea1364014802f115d00a6007800300520bac021888280530154485809f11d217340d18c7d003a23d426c874905c9003e04f88e9003a23d4019890b005222bc007808911062434176804480532fec13a87d7035606bc0148027121d00a60d1800111d200cc48585cd003a23d413a84010e8a34bc3ab85ad005100ce13a8bfd181a2414474801d11ea22bc5c1888305da014c2cc88de804b029c3a887530eb21e742d6400f8002004445788e90a9a0694031890f004a0074275818111ea10043a6872d165a23fc162800e8053164c486401d8002007460c4025915e009417682e911062b7400140259216243c474802911ea009401b4029920a13542e3861d15d1009e0fa80331785009610a8000803327f400c89fa8047009c321803d0046137c07484831c021dd4697852509e6198c2c982468047120c60c88ea8013271400c89c6800700ac02a80090eee1d1c00188c9004600a444f8025119609cc1638001013618f40168051057d00a646485df0072232400188c5119e231c00d88cd009a01e4014403980062314467865f1a72139c014c8c100ee230a012c5390021008e00c88ce801338044674003800601544644003919e00940018e010eee1d643a386230012227c01180291199008e004889f00460092004c8cf004a000c0088e010eee1d1c3dc8c0f119a00240004025800600444678e010eee1d1c4608039004a227c1798001068202bc4614039919e38043bb87470c46233442c8b2b1086068c18188c2804b000c4678e010eee00644608273004a230c2778007015e00e42d140258b9a1d1c1a0810c8007233c5df800280470184011401b813e006c2e485c700aa239200dcc130e8e006c42c81a30136006200dcc130036009402a88aa804b177c40780551c021dd46978c130c36027c47284d50eb221f45de88c904ea00042d68593120d006e30d85cb00360ba43ad84d500da009430d85cb00360ba43ad84d50a16007c11a8b8312ba239200dc61b00da006c4398b8300ca232200dc06b0035009604f88768037186c03682050b3e006c4388add1161006e2cf8e010efa1d4c00c861b00da08140008011014e006c56e887f0b1e21f200dc0190c3601b44398b831191004602480411136006c0088055112a223401285d3164e224c0278c12804b015444a888d0b9a226c311801b113214c43c1884303460cd4012804a8083010402b8049111a136444784a91831015e00d804109d6166c02a88951882226429885c705e2222c0088055112a0cf412140419126012444684d5008101266b9801a808301042c888968083015444a888d002201ba00dc0410b22010400d80570022015444a889b01fe17342e3888d00be2262020c01b00ae223c0088055112a225c015889b01fe01142e28d751119006e000801b0b36226a00dc01b00aa225416380028037166c44d8041003a015444a800304e6006a020c01d10da137462a888c803738043bb86230022015444a87ad033a21042e68885111a0104024401180aa225432b80010036223c00e802b113638043bb8747002221b400182eb00e1004616982a103ae0a14008401b885e000432b8055112a00ac44d8623013e22340258077010222442418e010eee1d1c02d889700360432038c06b111101be07d859b1115004e0548012807314f401c401b84e6006a02cc09d014100a62e38072803b0e9463a80590956007401488af0b9e01ba014c01d0b8a12ac02c83a50052242c2e685c711d235a4487401d80f2016425584a7003a220c24e88ff120a13dc316889b0faa120c1c788af05da1664485861d034a1e4c3a78de50f320f9c065816f02e20bbc120831301221a3a037c599121501665df8065093a01642cc88f880b30164032806f0906166431386450eee186c43e895d11ca25dc07585e70f4e22aa02cc06500de1274241805911f222e407784f70d8e2322037c4a70b32019448040478b9603fa017c2e90edd) (ReplayFast.packedGroup 2 0x22ac032861b184221f2002c23300030154000800b0012005c07f895d101900060048001002e13440028b09002900164ae8008800300040048017035200540cc805d0046005c00481a9000a0054016800f09e62fa407c88570c420da43228b3d0eea0bbc33c400f8012052c0348017000a00240d480150332)) (q (ReplayFast.packedGroup 1 0x1602a800500021ff40048275000e00a401340098012004403288c900ca300c45c400980ca02244834005813e003403280051c021ddc42e80ff0572) (ReplayFast.packedGroup 0 0x1580030002018c00282c71afa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24990 : (runProg 6 (evenMask 217) (s24990,get4 s24990 0) p24990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h28 h63 h64 h74 h76 h84 h90 h94 h96 h104 h109 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4176 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1074,Z5294,Z1074,Z1074⟩,⟨Z2031,Z7364,Z2031,Z2031⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨⟨Z293,(R (R Z4747 u12 12) u76 76),Z293,Z293⟩,⟨(R u121 Z1279 121),Z5715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z7589 u28 28),Z2241,Z2241⟩,Z3355⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4883 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u96 Z1582 96),Z6955,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 Z2429 109),Z7770,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3609⟩,⟨⟨(R u96 Z800 96),(R Z5061 u84 84),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1805,(R Z7152 u74 74),Z1805,Z1805⟩,Z2651,Z3864⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4342,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,Z5459,Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z7428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3018⟩,⟨⟨(R u71 Z320 71),(R (R Z4772 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1366 u28 28),Z5777,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2273,Z7619,Z2273,Z2273⟩,Z3418⟩,⟨⟨(R u109 Z635 109),Z4923,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1675 1),(R Z6995 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2487,Z7812,Z2487,Z2487⟩,Z3675⟩,⟨⟨(R u65 Z856 65),(R Z5127 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1847 116),(R Z7197 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2723,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z5528,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u74 74) u122 122),Z7495,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z4815 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R Z6889 u74 74),Z1390,Z1390⟩,⟨(R u109 Z2334 109),(R Z7691 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3472⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4969,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1729,(R Z7055 u74 74),Z1729,Z1729⟩,(R u121 Z2542 121),Z3762⟩,⟨⟨Z926,Z5211,Z926,Z926⟩,⟨Z1928,(R Z7250 u28 28),Z1928,Z1928⟩,(R Z2770 u125 125),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4660,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5656,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2222,Z7532,Z2222,Z2222⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z424 65),(R (R Z4849 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6919,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7734 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3525⟩,⟨⟨(R u71 Z740 71),Z5007,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R Z7101 u74 74),Z1762,Z1762⟩,(R Z2611 u122 122),Z3824⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5253,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z7298,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2815 126),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4200,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1078,Z5303,Z1078,Z1078⟩,⟨Z2048,(R Z7378 u104 104),Z2048,Z2048⟩,(R u57 Z2945 57)⟩,⟨⟨Z297,(R (R (R Z4754 u12 12) u76 76) u84 84),Z297,Z297⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5733,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2245,(R Z7593 u28 28),Z2245,Z2245⟩,Z3373⟩,⟨⟨(R Z541 u76 76),(R (R Z4890 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 Z1638 96),(R Z6966 u104 104),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2452 u127 127),(R Z7777 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3620⟩,⟨⟨(R u1 Z814 1),(R Z5066 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,(R Z7157 u74 74),Z1815,Z1815⟩,Z2659,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4356,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),Z5475,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),(R Z7446 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z325 71),(R (R Z4777 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z6029 u74 74),Z1373,Z1373⟩,⟨Z2280,Z7627,Z2280,Z2280⟩,Z3427⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨(R u65 Z1694 65),Z7003,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7827,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3696⟩,⟨⟨(R Z888 u26 26),(R Z5136 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,Z7209,Z1871,Z1871⟩,Z2731,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4532,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5537,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z7505,Z2196,Z2196⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z4820 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1424 90),(R Z6893 u74 74),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7698,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3498⟩,⟨⟨(R u7 Z710 7),Z4975,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z7062 u74 74),Z1746,Z1746⟩,(R u121 Z2550 121),Z3778⟩,⟨⟨(R Z942 u3 3),Z5223,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1950,Z7259,Z1950,Z1950⟩,(R u62 Z2780 62),(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4688,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5666,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2226,Z7546,Z2226,Z2226⟩,Z3317⟩,⟨⟨(R u65 Z431 65),(R (R Z4857 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),Z6923,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2388 126),(R Z7741 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3545⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,(R (R Z7108 u28 28) u74 74),Z1767,Z1767⟩,Z2633,Z3835⟩,⟨⟨Z1044,Z5261,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z7308,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2836 63),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4226,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,Z5444,Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z7385,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1352,Z5739,Z1352,Z1352⟩,⟨Z2253,Z7605,Z2253,Z2253⟩,Z3384⟩,⟨⟨Z599,(R Z4904 u84 84),Z599,Z599⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6975,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2469,Z7786,Z2469,Z2469⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z7163 u74 74) u104 104),Z1819,Z1819⟩,(R u120 (R u116 Z2697 116) 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z5489,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2157,Z7461,Z2157,Z2157⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4799 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,Z6425,Z1378,Z1378⟩,⟨(R Z2290 u76 76),Z7639,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3443⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨(R u65 Z1701 65),Z7012,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2512 57),Z3722⟩,⟨⟨(R u90 Z908 90),(R Z5142 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1895 u45 45),(R Z7222 u104 104),(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2752,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4556,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),Z5549,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7513,Z2207,Z2207⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R Z4838 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R Z6897 u74 74),Z1461,Z1461⟩,⟨Z2348,(R Z7707 u104 104),Z2348,Z2348⟩,Z3505⟩,⟨⟨(R u7 Z719 7),Z4995,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R Z7073 u74 74),Z1753,Z1753⟩,(R Z2582 u52 52),Z3786⟩,⟨⟨(R Z966 u84 84),Z5230,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R Z7273 u104 104),Z1968,Z1968⟩,(R u62 Z2792 62),(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4736 u12 12) u76 76),Z267,Z267⟩,⟨(R u57 Z1248 57),Z5689,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z7558 u104 104),Z2233,Z2233⟩,Z3326⟩,⟨⟨(R Z462 u12 12),(R (R Z4863 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1564,Z6934,Z1564,Z1564⟩,⟨(R u126 Z2394 126),(R (R Z7749 u28 28) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨Z762,Z5023,Z762,Z762⟩,⟨Z1773,(R (R Z7123 u74 74) u104 104),Z1773,Z1773⟩,(R u116 Z2642 116),Z3841⟩,⟨⟨Z1051,Z5266,Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z7320,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2854 120),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z5452,Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z7417,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1361,Z5769,Z1361,Z1361⟩,⟨(R Z2264 u12 12),Z7612,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3390⟩,⟨⟨(R Z623 u45 45),(R Z4911 u84 84),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u1 Z1663 1),Z6985,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),Z7804,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3663⟩,⟨⟨(R u65 Z849 65),(R Z5104 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z7182,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u116 Z2704 116) 120),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4408,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u7 Z1143 7),Z5522,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,(R Z7474 u104 104),Z2173,Z2173⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4807 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1386,(R Z6885 u74 74),Z1386,Z1386⟩,⟨(R Z2294 u76 76),(R Z7668 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3449⟩,⟨⟨Z693,Z4959,Z693,Z693⟩,⟨Z1720,(R Z7037 u74 74),Z1720,Z1720⟩,(R u57 Z2524 57),Z3757⟩,⟨⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨(R u109 Z1914 109),Z7232,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2764,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4584,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1182,Z5573,Z1182,Z1182⟩,⟨Z2217,(R Z7522 u28 28),Z2217,Z2217⟩,(R u62 Z3193 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z4843 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),Z6910,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2365 62),Z7714,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨(R u7 Z725 7),Z5000,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z7088 u74 74),Z1758,Z1758⟩,(R u116 Z2590 116),Z3803⟩,⟨⟨Z971,Z5248,Z971,Z971⟩,⟨(R Z1973 u104 104),(R Z7284 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2807 126),(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z4741 u12 12) u76 76),Z287,Z287⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5710,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2237,(R Z7578 u28 28),Z2237,Z2237⟩,Z3341⟩,⟨⟨Z512,(R (R Z4870 u12 12) u76 76),Z512,Z512⟩,⟨(R u63 Z1572 63),(R Z6941 u104 104),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2408,(R Z7758 u28 28),Z2408,Z2408⟩,Z3591⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5042,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1790 u3 3),(R Z7139 u74 74),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u116 Z2646 116),Z3860⟩,⟨⟨Z1064,Z5273,Z1064,Z1064⟩,⟨(R u71 Z2019 71),Z7334,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2877 u127 127),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4182 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,Z5298,Z1075,Z1075⟩,⟨Z2032,Z7370,Z2032,Z2032⟩,(R u57 Z2939 57)⟩,⟨⟨Z294,(R (R Z4749 u12 12) u76 76),Z294,Z294⟩,⟨(R u121 Z1280 121),Z5718,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z7590 u28 28),Z2242,Z2242⟩,Z3357⟩,⟨⟨(R Z519 u3 3),(R (R Z4884 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1591,(R Z6961 u28 28),Z1591,Z1591⟩,⟨Z2432,(R Z7771 u104 104),Z2432,Z2432⟩,Z3610⟩,⟨⟨(R u96 Z804 96),(R Z5062 u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1808,(R (R Z7153 u74 74) u104 104),Z1808,Z1808⟩,Z2655,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4344,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),Z5460,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z7437,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z321 71),(R (R Z4773 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z5779,Z1369,Z1369⟩,⟨Z2274,Z7620,Z2274,Z2274⟩,Z3422⟩,⟨⟨(R u109 Z641 109),Z4925,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1680,(R (R Z6996 u28 28) u104 104),Z1680,Z1680⟩,⟨Z2493,Z7814,Z2493,Z2493⟩,Z3689⟩,⟨⟨Z864,(R Z5128 u84 84),Z864,Z864⟩,⟨(R u116 Z1852 116),Z7203,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2725,Z3915⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),Z5532,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7497,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3071⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4816 u12 12) u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1391,(R Z6890 u74 74),Z1391,Z1391⟩,⟨(R u109 Z2336 109),(R (R Z7692 u28 28) u104 104),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3473⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4972,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1740,(R Z7056 u74 74),Z1740,Z1740⟩,(R u121 Z2544 121),Z3763⟩,⟨⟨Z935,Z5212,Z935,Z935⟩,⟨Z1931,(R Z7251 u28 28),Z1931,Z1931⟩,(R Z2771 u125 125),(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4666,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),Z5658,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2223,Z7533,Z2223,Z2223⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4852 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6920,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7735 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3528⟩,⟨⟨(R u71 Z742 71),Z5008,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R (R Z7102 u74 74) u104 104),Z1763,Z1763⟩,Z2613,Z3825⟩,⟨⟨Z1023,Z5254,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z7300,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2816 126),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4212,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,Z5419,Z1079,Z1079⟩,⟨Z2052,Z7379,Z2052,Z2052⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z298,(R (R (R Z4756 u12 12) u76 76) u84 84),Z298,Z298⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5734,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2247,(R Z7596 u28 28),Z2247,Z2247⟩,Z3375⟩,⟨⟨(R Z543 u76 76),(R (R Z4892 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1640 96),Z6967,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2454,Z7778,Z2454,Z2454⟩,Z3627⟩,⟨⟨(R u1 Z817 1),(R Z5067 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1816,(R (R Z7158 u74 74) u104 104),Z1816,Z1816⟩,Z2665,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),Z5476,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7447 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z326 71),(R (R Z4778 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,Z6073,Z1375,Z1375⟩,⟨Z2282,(R Z7633 u28 28),Z2282,Z2282⟩,Z3428⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨(R u65 Z1695 65),Z7009,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7843 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3708⟩,⟨⟨(R u90 Z895 90),(R Z5138 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1883,(R Z7210 u104 104),Z1883,Z1883⟩,Z2735,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4539,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u71 Z1167 71),Z5538,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z7506,Z2198,Z2198⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4821 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z6894 u74 74),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7699,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3500⟩,⟨⟨(R u7 Z713 7),Z4977,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,(R Z7064 u74 74),Z1749,Z1749⟩,(R u121 Z2551 121),Z3780⟩,⟨⟨(R Z943 u3 3),Z5224,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1955,Z7265,Z1955,Z1955⟩,(R u62 Z2781 62),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4716,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),Z5668,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2228,(R Z7547 u104 104),Z2228,Z2228⟩,Z3318⟩,⟨⟨(R Z436 u74 74),(R (R Z4859 u12 12) u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u62 Z1510 62),Z6925,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2390 126),(R Z7742 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3546⟩,⟨⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,(R Z7112 u74 74),Z1768,Z1768⟩,(R Z2635 u52 52),Z3837⟩,⟨⟨Z1046,Z5262,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z7309,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2842 63),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4228,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1098,Z5445,Z1098,Z1098⟩,⟨Z2083,Z7405,Z2083,Z2083⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1355,Z5741,Z1355,Z1355⟩,⟨Z2254,Z7606,Z2254,Z2254⟩,Z3385⟩,⟨⟨Z602,(R Z4907 u84 84),Z602,Z602⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6976,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2472,(R Z7787 u104 104),Z2472,Z2472⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R Z5088 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R (R Z7164 u74 74) u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u116 Z2698 116) 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4396,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2159,(R Z7463 u104 104),Z2159,Z2159⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4801 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1381,Z6577,Z1381,Z1381⟩,⟨(R Z2291 u76 76),(R Z7643 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3445⟩,⟨⟨Z665,Z4954,Z665,Z665⟩,⟨(R u65 Z1704 65),Z7016,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2515 57),Z3725⟩,⟨⟨Z909,(R Z5143 u84 84),Z909,Z909⟩,⟨(R Z1897 u45 45),Z7223,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2757,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4564,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u71 Z1174 71),Z5557,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z7515,Z2209,Z2209⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z4839 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,(R Z6898 u74 74),Z1464,Z1464⟩,⟨(R u62 Z2360 62),Z7708,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3506⟩,⟨⟨(R u7 Z720 7),Z4996,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z7076 u74 74),Z1755,Z1755⟩,(R Z2584 u52 52),Z3789⟩,⟨⟨(R Z967 u84 84),Z5231,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z7274,Z1969,Z1969⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R (R Z4737 u12 12) u76 76),Z268,Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5694,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2234,Z7567,Z2234,Z2234⟩,Z3328⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4864 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1565,Z6937,Z1565,Z1565⟩,⟨Z2401,(R Z7750 u28 28),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5036,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1777,(R (R Z7130 u28 28) u74 74),Z1777,Z1777⟩,(R u116 Z2643 116),Z3854⟩,⟨⟨Z1053,Z5270,Z1053,Z1053⟩,⟨(R u7 Z1997 7),Z7326,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2855 120),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5454,Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z7418 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1362 u28 28),Z5770,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2269,(R Z7613 u104 104),Z2269,Z2269⟩,Z3412⟩,⟨⟨(R Z625 u45 45),(R Z4915 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1666 1),Z6986,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2479 u64 64),(R Z7808 u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3665⟩,⟨⟨(R u65 Z851 65),(R Z5105 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),Z7189,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R u116 Z2709 116) 120),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4478,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u7 Z1145 7),Z5523,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u122 122),Z7489,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨Z334,(R (R Z4809 u12 12) u76 76),Z334,Z334⟩,⟨Z1387,(R Z6886 u74 74),Z1387,Z1387⟩,⟨(R u109 Z2325 109),Z7669,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3469⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4960,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1723,(R Z7046 u74 74),Z1723,Z1723⟩,(R u121 Z2535 121),Z3758⟩,⟨⟨Z919,(R Z5173 u84 84),Z919,Z919⟩,⟨Z1920,Z7241,Z1920,Z1920⟩,(R Z2766 u125 125),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z4650,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R Z1203 u32 32),Z5577,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,(R Z7523 u28 28),Z2219,Z2219⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4844 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z6911,Z1484,Z1484⟩,⟨(R u62 Z2367 62),(R Z7718 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3521⟩,⟨⟨(R u71 Z733 71),Z5002,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R Z7089 u74 74),Z1759,Z1759⟩,(R u116 Z2598 116),Z3818⟩,⟨⟨(R u4 Z973 4),Z5249,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1974 u104 104),Z7294,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 (R u120 Z2809 120) 126),Z4056⟩⟩,⟨⟨⟨Z288,(R (R Z4744 u12 12) u76 76),Z288,Z288⟩,⟨(R u121 Z1274 121),Z5711,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z7581,Z2238,Z2238⟩,Z3351⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4871 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1574 u32 32),Z6942,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 Z2409 63),(R (R Z7759 u28 28) u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3593⟩,⟨⟨(R u96 Z787 96),Z5043,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1791 u3 3),(R Z7145 u74 74),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u116 Z2647 116),Z3861⟩,⟨⟨Z1067,Z5279,Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z7337,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4184 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z5299,Z1076,Z1076⟩,⟨Z2035,Z7373,Z2035,Z2035⟩,(R u57 Z2940 57)⟩,⟨⟨Z295,(R (R (R Z4751 u12 12) u76 76) u84 84),Z295,Z295⟩,⟨(R u90 Z1316 90),Z5721,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2243,(R Z7591 u28 28),Z2243,Z2243⟩,Z3359⟩,⟨⟨Z535,(R (R Z4887 u12 12) u76 76),Z535,Z535⟩,⟨(R Z1605 u127 127),Z6964,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2434,Z7772,Z2434,Z2434⟩,Z3611⟩,⟨⟨(R Z806 u76 76),(R Z5063 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1813,(R Z7154 u74 74),Z1813,Z1813⟩,Z2656,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4348,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),Z5466,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7438,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4774 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,Z5812,Z1370,Z1370⟩,⟨Z2276,(R Z7623 u104 104),Z2276,Z2276⟩,Z3424⟩,⟨⟨(R u109 Z644 109),Z4926,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1689 65),Z7001,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7823 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3690⟩,⟨⟨Z877,(R Z5131 u84 84),Z877,Z877⟩,⟨(R u116 Z1858 116),(R Z7205 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2726,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4516,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z5535,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z7501,Z2189,Z2189⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4817 u12 12) u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1392,(R (R Z6891 u28 28) u74 74),Z1392,Z1392⟩,⟨(R u109 Z2339 109),(R Z7693 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3489⟩,⟨⟨Z705,Z4973,Z705,Z705⟩,⟨Z1743,(R (R Z7058 u28 28) u74 74),Z1743,Z1743⟩,(R u121 Z2547 121),Z3775⟩,⟨⟨(R Z938 u3 3),Z5216,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1937,(R (R Z7252 u28 28) u104 104),Z1937,Z1937⟩,Z2772,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4668,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5659,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2224,Z7540,Z2224,Z2224⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4853 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6921,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7737 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3531⟩,⟨⟨(R u71 Z745 71),Z5010,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R Z7103 u74 74),Z1764,Z1764⟩,Z2629,Z3830⟩,⟨⟨Z1028,Z5256,Z1028,Z1028⟩,⟨(R u7 Z1986 7),Z7301,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2818 126),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1080,Z5425,Z1080,Z1080⟩,⟨(R Z2053 u56 56),(R Z7383 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5736,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2248,Z7598,Z2248,Z2248⟩,Z3378⟩,⟨⟨(R Z544 u76 76),(R (R Z4896 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 Z1649 96),(R Z6972 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,(R Z7782 u104 104),Z2459,Z2459⟩,Z3642⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z7160 u74 74),Z1817,Z1817⟩,(R u120 (R u116 Z2693 116) 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z5479,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7454,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z327 71),(R (R Z4779 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,Z6245,Z1376,Z1376⟩,⟨Z2285,Z7636,Z2285,Z2285⟩,Z3430⟩,⟨⟨Z654,Z4933,Z654,Z654⟩,⟨(R u65 Z1698 65),Z7010,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2507,Z3713⟩,⟨⟨(R u90 Z899 90),(R Z5139 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1893 u45 45),Z7220,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2741 u61 61),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4540,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z5544,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,Z7508,Z2200,Z2200⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z344 7),(R (R Z4822 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1447,(R Z6895 u74 74),Z1447,Z1447⟩,⟨(R (R u109 Z2346 109) u125 125),Z7705,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3501⟩,⟨⟨(R u7 Z714 7),Z4991,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1751,(R Z7069 u74 74),Z1751,Z1751⟩,Z2560,Z3782⟩,⟨⟨Z958,Z5225,Z958,Z958⟩,⟨Z1956,(R Z7267 u104 104),Z1956,Z1956⟩,(R u62 Z2789 62),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5674,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2230,Z7548,Z2230,Z2230⟩,Z3319⟩,⟨⟨Z447,(R (R Z4861 u12 12) u76 76),Z447,Z447⟩,⟨(R u62 Z1520 62),Z6926,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),(R (R Z7743 u28 28) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3547⟩,⟨⟨(R u71 Z751 71),Z5017,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R Z7121 u74 74),Z1770,Z1770⟩,(R Z2637 u52 52),Z3839⟩,⟨⟨Z1047,Z5263,Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z7313,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2848 u56 56),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4232,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1102,Z5447,Z1102,Z1102⟩,⟨(R u57 Z2086 57),(R Z7406 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,Z5743,Z1358,Z1358⟩,⟨Z2256,(R Z7607 u104 104),Z2256,Z2256⟩,Z3386⟩,⟨⟨Z620,(R Z4909 u84 84),Z620,Z620⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6978,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2475 u64 64),(R Z7798 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R Z5095 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z7173,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u116 Z2700 116),Z3880⟩⟩,⟨⟨⟨Z35,Z4400,Z35,Z35⟩,⟨(R u7 Z1139 7),Z5499,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,Z7464,Z2162,Z2162⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4802 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R Z6609 u104 104),Z1384,Z1384⟩,⟨(R Z2292 u76 76),(R Z7646 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3446⟩,⟨⟨Z682,Z4955,Z682,Z682⟩,⟨Z1712,(R Z7017 u104 104),Z1712,Z1712⟩,(R u57 Z2518 57),Z3750⟩,⟨⟨(R u90 Z910 90),(R Z5144 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u109 Z1899 109),Z7224,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2758,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z4568,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R u71 Z1175 71),Z5570,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,Z7516,Z2210,Z2210⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4840 u12 12) u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1469 u61 61),(R Z6900 u74 74),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2362 62),Z7712,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3512⟩,⟨⟨(R u7 Z722 7),Z4997,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R (R Z7077 u74 74) u104 104),Z1756,Z1756⟩,Z2585,Z3792⟩,⟨⟨(R Z968 u84 84),Z5233,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u104 104),Z7275,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z2803 126),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z4739 u12 12) u76 76),Z269,Z269⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5696,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2235,(R Z7568 u28 28),Z2235,Z2235⟩,Z3337⟩,⟨⟨Z493,(R (R Z4866 u12 12) u76 76),Z493,Z493⟩,⟨(R u63 Z1566 63),Z6939,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2406,(R Z7751 u28 28),Z2406,Z2406⟩,Z3579⟩,⟨⟨(R Z780 u12 12),Z5038,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1787 u3 3),(R (R Z7131 u28 28) u74 74),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u116 Z2644 116),Z3858⟩,⟨⟨Z1058,Z5271,Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z7332,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 Z2857 120),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,Z5457,Z1115,Z1115⟩,⟨(R u121 Z2112 121),Z7419,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z318 71),(R (R Z4769 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z5772,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2270,Z7614,Z2270,Z2270⟩,Z3413⟩,⟨⟨Z628,(R Z4916 u84 84),Z628,Z628⟩,⟨(R u1 Z1672 1),Z6988,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2480 u64 64),(R Z7809 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3670⟩,⟨⟨(R u65 Z853 65),(R Z5108 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1836 4),Z7195,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u116 (R Z2716 u84 84) 116),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4486,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u7 Z1146 7),Z5525,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7491 u28 28),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4811 u12 12) u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1388,(R Z6887 u74 74),Z1388,Z1388⟩,⟨(R u109 Z2330 109),(R Z7673 u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3470⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4967,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1724,(R Z7047 u74 74),Z1724,Z1724⟩,(R u121 Z2538 121),Z3759⟩,⟨⟨Z922,Z5208,Z922,Z922⟩,⟨Z1924,Z7242,Z1924,Z1924⟩,(R Z2767 u125 125),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4652,Z194,Z194⟩,⟨(R Z1205 u56 56),Z5653,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2220,(R Z7525 u28 28),Z2220,Z2220⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z395 1),(R (R Z4845 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1485,(R Z6912 u104 104),Z1485,Z1485⟩,⟨(R u62 Z2368 62),Z7719,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3522⟩,⟨⟨(R u71 Z736 71),Z5005,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R (R Z7090 u74 74) u104 104),Z1760,Z1760⟩,(R u116 Z2599 116),Z3821⟩,⟨⟨(R u4 Z976 4),Z5251,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1975,Z7295,Z1975,Z1975⟩,(R u126 (R u120 Z2812 120) 126),Z4064⟩⟩,⟨⟨⟨Z289,(R (R Z4745 u12 12) u76 76),Z289,Z289⟩,⟨(R u121 Z1276 121),Z5712,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z7582,Z2239,Z2239⟩,Z3352⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4872 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u96 Z1580 96),Z6950,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2423 u45 45),(R (R Z7760 u28 28) u104 104),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3596⟩,⟨⟨(R u96 Z794 96),(R Z5058 u84 84),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1796,(R (R Z7147 u74 74) u104 104),Z1796,Z1796⟩,(R u116 Z2648 116),Z3862⟩,⟨⟨Z1070,Z5283,Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z7347,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4196,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨Z2041,Z7377,Z2041,Z2041⟩,(R u57 Z2941 57)⟩,⟨⟨Z296,(R (R (R Z4753 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5732,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2244,(R (R Z7592 u28 28) u104 104),Z2244,Z2244⟩,Z3372⟩,⟨⟨(R Z540 u76 76),(R (R Z4889 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1637 96),Z6965,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2438 109),Z7776,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3613⟩,⟨⟨Z811,(R Z5064 u84 84),Z811,Z811⟩,⟨Z1814,(R Z7155 u74 74),Z1814,Z1814⟩,Z2658,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),Z5468,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),(R Z7439 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4775 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5838,Z1372,Z1372⟩,⟨Z2279,(R Z7624 u104 104),Z2279,Z2279⟩,Z3425⟩,⟨⟨Z646,Z4927,Z646,Z646⟩,⟨(R u65 Z1692 65),Z7002,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7824 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3691⟩,⟨⟨Z887,(R Z5132 u84 84),Z887,Z887⟩,⟨(R (R Z1866 u68 68) u104 104),Z7208,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,Z2729,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z5536,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2193,Z7503,Z2193,Z2193⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4819 u12 12) u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z6892 u74 74),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7696 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3495⟩,⟨⟨(R u7 Z707 7),Z4974,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z7059 u74 74),Z1744,Z1744⟩,(R u121 Z2548 121),Z3776⟩,⟨⟨(R Z940 u3 3),Z5220,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1949,(R Z7253 u28 28),Z1949,Z1949⟩,(R u62 Z2777 62),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4680,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1222 96),Z5665,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2225,Z7542,Z2225,Z2225⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4854 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1499 u125 125),(R Z6922 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),(R Z7738 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z7104 u74 74),Z1765,Z1765⟩,Z2632,Z3833⟩,⟨⟨Z1032,Z5258,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z7303,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2825,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4220,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5443,Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z7384,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨Z2250,Z7599,Z2250,Z2250⟩,Z3382⟩,⟨⟨Z545,(R (R Z4899 u12 12) u76 76),Z545,Z545⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6974,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2463,Z7784,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R u1 Z830 1),(R Z5069 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R Z7162 u74 74),Z1818,Z1818⟩,(R u116 Z2695 116),Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z5488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z7455,Z2136,Z2136⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z328 71),(R (R Z4782 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1377,Z6269,Z1377,Z1377⟩,⟨Z2289,Z7637,Z2289,Z2289⟩,Z3441⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z7011 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2509 57),Z3716⟩,⟨⟨(R u90 Z907 90),(R Z5141 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1894,Z7221,Z1894,Z1894⟩,(R Z2744 u61 61),(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4548,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z5546,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,Z7511,Z2202,Z2202⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z362 71),(R (R Z4824 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1455,(R (R Z6896 u74 74) u104 104),Z1455,Z1455⟩,⟨(R (R u109 Z2347 109) u125 125),Z7706,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),Z4992,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R Z7070 u74 74),Z1752,Z1752⟩,(R Z2581 u52 52),Z3783⟩,⟨⟨(R Z964 u84 84),Z5229,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z7268,Z1957,Z1957⟩,(R u62 Z2790 62),(R (R Z4034 u12 12) u76 76)⟩⟩,⟨⟨⟨Z261,(R (R Z4734 u12 12) u76 76),Z261,Z261⟩,⟨Z1235,Z5687,Z1235,Z1235⟩,⟨Z2232,(R Z7557 u104 104),Z2232,Z2232⟩,Z3321⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4862 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1553,Z6928,Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z7744 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3550⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨Z1771,(R Z7122 u74 74),Z1771,Z1771⟩,(R u116 Z2640 116),Z3840⟩,⟨⟨Z1049,Z5264,Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z7314,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2852 120),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4240,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z5448,Z1103,Z1103⟩,⟨(R u57 Z2091 57),Z7416,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,Z5768,Z1359,Z1359⟩,⟨Z2259,Z7608,Z2259,Z2259⟩,Z3388⟩,⟨⟨(R Z621 u45 45),(R Z4910 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1659,Z6983,Z1659,Z1659⟩,⟨(R Z2477 u64 64),Z7799,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R Z5103 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1827 4),Z7176,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 (R u116 Z2703 116) 120),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4404,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u7 Z1141 7),Z5521,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z7468,Z2164,Z2164⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4806 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1385,(R Z6884 u74 74),Z1385,Z1385⟩,⟨(R Z2293 u76 76),Z7654,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3447⟩,⟨⟨Z687,Z4956,Z687,Z687⟩,⟨Z1714,Z7018,Z1714,Z1714⟩,(R u57 Z2521 57),Z3756⟩,⟨⟨(R Z913 u84 84),(R Z5150 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u109 Z1905 109),(R Z7228 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2761,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z4576,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1177,Z5572,Z1177,Z1177⟩,⟨Z2212,Z7518,Z2212,Z2212⟩,(R u62 Z3192 62)⟩,⟨⟨Z387,(R (R Z4842 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1470 u61 61),Z6901,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2364 62),(R Z7713 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3517⟩,⟨⟨(R u7 Z723 7),Z4998,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z7078 u74 74),Z1757,Z1757⟩,(R Z2586 u52 52),Z3801⟩,⟨⟨Z969,Z5247,Z969,Z969⟩,⟨(R Z1972 u104 104),(R Z7283 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z2806 126),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R (R Z4740 u12 12) u76 76),Z270,Z270⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5698,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2236,Z7572,Z2236,Z2236⟩,Z3339⟩,⟨⟨Z506,(R (R Z4869 u12 12) u76 76),Z506,Z506⟩,⟨(R u63 Z1571 63),Z6940,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2407 63),(R (R Z7754 u28 28) u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3589⟩,⟨⟨(R Z782 u32 32),Z5040,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1788 u3 3),(R (R (R Z7132 u28 28) u74 74) u104 104),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u116 Z2645 116),Z3859⟩,⟨⟨Z1060,Z5272,Z1060,Z1060⟩,⟨(R u71 Z2018 71),(R Z7333 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 Z2858 120),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z5458,Z1118,Z1118⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7420,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z319 71),(R (R Z4770 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),Z5775,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2271,Z7615,Z2271,Z2271⟩,Z3415⟩,⟨⟨(R u109 Z632 109),Z4922,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1674 1),(R Z6993 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2481,(R Z7811 u104 104),Z2481,Z2481⟩,Z3671⟩,⟨⟨(R u65 Z854 65),(R Z5109 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z7196,Z1846,Z1846⟩,Z2719,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4487,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),Z5526,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u74 74) u122 122),Z7494,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4814 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R Z6888 u74 74),Z1389,Z1389⟩,⟨(R u109 Z2332 109),(R Z7690 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3471⟩,⟨⟨(R Z702 u94 94),Z4968,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,(R (R Z7048 u74 74) u104 104),Z1726,Z1726⟩,(R u121 Z2541 121),Z3760⟩,⟨⟨Z924,Z5210,Z924,Z924⟩,⟨Z1925,(R Z7243 u104 104),Z1925,Z1925⟩,(R Z2769 u125 125),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4654,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5654,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2221,(R (R Z7526 u28 28) u104 104),Z2221,Z2221⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z4847 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z6918,Z1487,Z1487⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7723 u104 104),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3524⟩,⟨⟨(R u71 Z739 71),Z5006,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R Z7100 u74 74),Z1761,Z1761⟩,(R u116 Z2602 116),Z3823⟩,⟨⟨(R u4 Z982 4),Z5252,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,(R Z7297 u28 28),Z1977,Z1977⟩,(R u126 (R u120 Z2813 120) 126),Z4068⟩⟩,⟨⟨⟨Z291,(R (R Z4746 u12 12) u76 76),Z291,Z291⟩,⟨(R u121 Z1277 121),Z5713,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z7584,Z2240,Z2240⟩,Z3353⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4874 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u96 Z1581 96),(R Z6954 u104 104),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2428 109),Z7769,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3606⟩,⟨⟨(R u96 Z798 96),(R Z5059 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1799,(R Z7148 u74 74),Z1799,Z1799⟩,(R u116 Z2649 116),Z3863⟩,⟨⟨Z1072,Z5292,Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R Z7356 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 (R u116 Z2917 116) 120),(R Z4172 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24990 ok24990)
