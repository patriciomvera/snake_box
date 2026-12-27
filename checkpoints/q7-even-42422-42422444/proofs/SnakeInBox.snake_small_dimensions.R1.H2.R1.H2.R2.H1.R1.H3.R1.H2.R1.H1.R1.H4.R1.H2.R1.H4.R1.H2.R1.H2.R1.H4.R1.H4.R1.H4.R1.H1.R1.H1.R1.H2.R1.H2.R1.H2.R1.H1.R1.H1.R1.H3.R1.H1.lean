import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 828759098794573850) (lf 155653)) (node (lf 1035923583015338118) (lf 1035922479140667432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 131953878499386) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090855) (lf 1507451) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 614411) (lf 100064618528822) (lf 8781442902787499622436) (lf 614411)) (node (lf 11879702699) (lf 125351037157416) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 8265123235300205346880) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161204) (lf 104462731952136) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 1053962168901124186) (lf 8191291226307494019142) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 11543429164) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 131955623329876) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 114358605185036) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 981890277923356696) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 9150485880549023481910) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604257418382180388) (lf 8412724223781565628506) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359063) (lf 7010456384819777716246) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 9060401176) (lf 828753601639006240) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 864793387331960872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 8265123232001670463546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722499121) (lf 6272559592575707807752) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302673) (lf 1053944576446644282) (lf 891813892429758502) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1117018059967332392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726246480931749908) (lf 8855491103254022799424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1933532) (lf 5903633720499123699724) (lf 1933532) (lf 1933532))) (node (node (lf 819742003734659206) (lf 102258474024984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 1116987273641639980) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 131956428636256) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 6051225691885624573972) (lf 3440941) (lf 3440941))) (node (node (lf 6509830169) (lf 14227767320) (lf 6509830169) (lf 6509830169)) (node (lf 15235326147) (lf 1035927976699150390) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 9150612004428334268512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 90170020102166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 109960223064104) (lf 999900283084193824) (lf 13221568645)) (node (lf 33538393350187) (lf 1008911876090232872) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448519) (lf 9150639005135377612858) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 5903651732698609958920) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1008916277022687304) (lf 882806693846089776) (lf 3288473613)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 981894675970048072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 7674539165976971395084) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868947) (lf 11543085080) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124077) (lf 9150638997438796218412) (lf 4094124077) (lf 4094124077)) (node (lf 123710025212065) (lf 8265123246295321624660) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522875) (lf 7231844334202947633172) (lf 3522875) (lf 3522875))) (node (node (lf 6644129827) (lf 125351037157400) (lf 6644129827) (lf 6644129827)) (node (lf 125908377215173) (lf 8855464076158700388406) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288167125515646877738) (lf 9127813128) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 104463671476246) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 136348770959400) (lf 6272640672762163413028) (lf 1630343)) (node (lf 130304007577741) (lf 704552) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 126456722931776) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 7231862342004387381256) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 16643981319) (lf 1071965575314260038) (lf 14027202705)) (node (lf 12349489300) (lf 8265006130714777223212) (lf 12349489300) (lf 12349489300)) (node (lf 104576584825608357357961290) (lf 8855446071655795523656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 7010510422517748121612) (lf 3244303) (lf 3244303))) (node (node (lf 6241394701) (lf 864793387331960856) (lf 6241394701) (lf 6241394701)) (node (lf 12953575583) (lf 864791189785149494) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 9150666041026793046100) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 96766955749396) (lf 3260743) (lf 3260743))) (node (node (lf 125905692565667) (lf 1117018059967332376) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 109963645616186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 1071944680499691552) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 7305631313796454940698) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060024344) (lf 909828290133966874) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 837769590141796392) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 8265096210403906191418) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194343) (lf 5460866824533992112136) (lf 16175194343) (lf 16175194343))) (node (node (lf 1663115) (lf 1026920779659116598) (lf 108862657576996) (lf 1663115)) (node (lf 11745452199) (lf 1008926169741606952) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8412724209487914467392) (lf 14698586323) (lf 14698586323)) (node (lf 16712122552) (lf 114358336749576) (lf 16712122552) (lf 16712122552))) (node (node (lf 5704458261) (lf 1035953267949748324) (lf 8191291228506517274698) (lf 5704458261)) (node (lf 105015642841255) (lf 126455380754476) (lf 105015642841255) (lf 105015642841255)) (node (lf 794717) (lf 15301640278) (lf 794717) (lf 794717)) (node (lf 3162407) (lf 6124994653782087483412) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 1053947873035026456) (lf 12819095707) (lf 12819095707)) (node (lf 106115624206496) (lf 125356540198966) (lf 106115624206496) (lf 106115624206496)) (node (lf 130307497435301) (lf 9150593986731289870426) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 6125039690877872898070) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 123154631229464) (lf 8191120068630932701216) (lf 872488965)) (node (lf 129204227498147) (lf 102260353220648) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 9150566947541339553850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107217) (lf 7305577260705321746440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1433739) (lf 954868683179196480) (lf 104464745218086) (lf 1433739)) (node (lf 132503030849709) (lf 1117021358502264872) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916693) (lf 13422477384) (lf 14295916693) (lf 14295916693)) (node (lf 16040845503) (lf 6493929530858903093260) (lf 16040845503) (lf 16040845503))) (node (node (lf 819742003734659206) (lf 116553870016536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558541550665770) (lf 8412724198492798189612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070879) (lf 131956697071716) (lf 14967070879) (lf 14967070879)) (node (lf 3211569) (lf 7010456383720266088468) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 15301640216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 8855491120846208843872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 91269531746326) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 116557561364520) (lf 104464342564896) (lf 11074183301)) (node (lf 59926403964941) (lf 1116998268757737512) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 8043681241621995257920) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 6051252706886319079432) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 1080973871060746312) (lf 1071957878195994672) (lf 5435957257)) (node (lf 1466531) (lf 837764094462738476) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 1053952271081717832) (lf 16711852233) (lf 16711852233)) (node (lf 3178761) (lf 6493974566855176880140) (lf 3178761) (lf 3178761))) (node (node (lf 981886983751221386) (lf 1026915279751708696) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 499757) (lf 102266795671606) (lf 499757) (lf 499757)) (node (lf 15101305041) (lf 9150566961834990714964) (lf 15101305041) (lf 15101305041)) (node (lf 3408193) (lf 8191075026037589147668) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 1026940568519524376) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276696404162) (lf 9150639002936354357302) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407411962059) (lf 720658411603361814) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342703) (lf 107762206408726) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926082057) (lf 11543863340) (lf 7453232293481722200100) (lf 40134926082057)) (node (lf 1062946280693907596) (lf 15435874344) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085524113) (lf 8043735284817523802176) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 981901276328181844) (lf 13960151120) (lf 3422740499)) (node (lf 1499191) (lf 8855301941074556616748) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 9150611991234194735176) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 93467883945996) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 102260353220632) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8486367065097252634678) (lf 12819292335) (lf 12819292335)) (node (lf 15772475619) (lf 1053962166686400598) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 7305793440084505690132) (lf 3178833) (lf 3178833))) (node (node (lf 15369281669) (lf 1080992560946429976) (lf 15369281669) (lf 15369281669)) (node (lf 127007486189767) (lf 8412616119798322495546) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177963) (lf 855775196920397862) (lf 16175177963) (lf 16175177963)) (node (lf 3449251) (lf 6272631660065350516762) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 100064886702104) (lf 114359544709146) (lf 1335429)) (node (lf 1333091880732508196) (lf 954863182198259752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 8855392020763685584954) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 6124949611188743929864) (lf 16040943847) (lf 16040943847))) (node (node (lf 95117487743109) (lf 1080963975187660854) (lf 130852890460196) (lf 95117487743109)) (node (lf 16040452263) (lf 1026943867054456872) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9150593972437638709312) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 6051198665889813790732) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 1053968765970890854) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 954857684774584364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 123159932829786) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 7010438369321756573716) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 109956934729752) (lf 14966841503) (lf 14966841503)) (node (lf 5570601027) (lf 8043735279319965663286) (lf 5570601027) (lf 5570601027)) (node (lf 1062975421309026468) (lf 9150612001129799385178) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162463) (lf 7010483406417541988374) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 128652189450264) (lf 7453277327278972731424) (lf 1409392645)) (node (lf 129205167022243) (lf 1053944574500093992) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 8855446063959214129210) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990160) (lf 8781316786604770230280) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1695879) (lf 1116998270033264704) (lf 122056931524646) (lf 1695879)) (node (lf 132503030833297) (lf 7379517379178834346028) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804037) (lf 126457259802696) (lf 14832804037) (lf 14832804037)) (node (lf 15973728446) (lf 6125012663782550487052) (lf 15973728446) (lf 15973728446))) (node (node (lf 18143619751945) (lf 126450682626072) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 9150593961442522431532) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555735073) (lf 136354877866086) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424567) (lf 7674539170375017906196) (lf 3424567) (lf 3424567))) (node (node (lf 123156108132496) (lf 16643981336) (lf 123156108132496) (lf 123156108132496)) (node (lf 55530236715075) (lf 9150566945342316298294) (lf 55530236715075) (lf 55530236715075)) (node (lf 1071983720075411622) (lf 8855491123045232099428) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 96767089967126) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 107762877497376) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 981894675969933352) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 8633977051981774651456) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 828750301493461000) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1106006) (lf 114361021104176) (lf 10805715085)) (node (lf 12282388627) (lf 8486340038001930223660) (lf 12282388627) (lf 12282388627)) (node (lf 16644833492) (lf 8412697192288196706376) (lf 16644833492) (lf 16644833492)) (node (lf 3293449) (lf 7305631306099873546252) (lf 3293449) (lf 3293449))) (node (node (lf 4093911067) (lf 1116987273641295896) (lf 4093911067) (lf 4093911067)) (node (lf 35738356211743) (lf 8264979114614571089974) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714698912) (lf 9150593983432754987092) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522881) (lf 90169885884436) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 1026943867054456856) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071986469458690250) (lf 720660610626617370) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3457393) (lf 130851950936086) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79174032212100) (lf 1116987274916986924) (lf 7010528450110397169700) (lf 79174032212100)) (node (lf 3288719403) (lf 116554004594728) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 8855392024062220468288) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040055) (lf 6494019600652427411464) (lf 2040055) (lf 2040055))) (node (node (lf 10403094675) (lf 119855827861590) (lf 8191246189211708604484) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 8043681230626878980140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 8855491107652069310536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 96766418878476) (lf 3408153) (lf 3408153))) (node (node (lf 6375612447) (lf 1035930175722176536) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 109963377180726) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 1117015860944044118) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 114359142055956) (lf 3342673) (lf 3342673))) (node (node (lf 56628540153895) (lf 837764092583575592) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 9150485882748046737466) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 1071947979034574886) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 90170288537626) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 109960223064088) (lf 828752502127362080) (lf 1597575)) (node (lf 1400875) (lf 1026920777309929512) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1026922976333447226) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911023) (lf 5534689829625983565832) (lf 16040911023) (lf 16040911023))) (node (node (lf 94567463469188) (lf 12483387450) (lf 7231916401692590342182) (lf 94567463469188)) (node (lf 62125695672361) (lf 1117015860944044072) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 9150611986836148224064) (lf 46734814781461) (lf 46734814781461)) (node (lf 892989) (lf 7010429357724455305228) (lf 892989) (lf 892989))) (node (node (lf 84022336846697872777953286) (lf 1117021359777448042) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 981879282807259180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 136354072559706) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 7674521155976508391444) (lf 3195179) (lf 3195179))) (node (node (lf 4362346527) (lf 1035937872303685656) (lf 4362346527) (lf 4362346527)) (node (lf 6644359235) (lf 9150539923744552026166) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219142) (lf 9150639022727563657306) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 87970996813846) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 94567328481320) (lf 882806692772347936) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 12885426216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 8855464078357723643962) (lf 6375989319) (lf 6375989319)) (node (lf 132506990543024) (lf 7305586267904576503816) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7600842271574581133446) (lf 981894675969933319) (lf 12349423658) (lf 7600842271574581133446)) (node (lf 1080961229026328720) (lf 8043600165833586163756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990909030104334484) (lf 8043735289215570313288) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527668744) (lf 819749693805658136) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 104466155454618) (lf 8634112148975479734316) (lf 104466155454618) (lf 104466155454618)) (node (lf 1585320401457250336) (lf 1026937269984608340) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 6272613642368306118676) (lf 3391803) (lf 3391803))) (node (node (lf 123158188531856) (lf 1053958868151468056) (lf 123158188531856) (lf 123158188531856)) (node (lf 11953940559313576148996) (lf 8855446061760190873654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 9150666050922397696102) (lf 1925227) (lf 1925227)) (node (lf 3539303) (lf 12349259798) (lf 3539303) (lf 3539303)))) (node (node (node (lf 581639) (lf 126453166161960) (lf 7674755349754201849888) (lf 581639)) (node (lf 95119232770189) (lf 1053952271081603112) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540187664) (lf 12885606464) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 6125057697579801018376) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 15301959780) (lf 936856486981271620) (lf 11879456905)) (node (lf 12416606357) (lf 7379562415175108132908) (lf 12416606357) (lf 12416606357)) (node (lf 51133398278219) (lf 9150566955237920948296) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301))) (node (node (lf 2214764557) (lf 1008906378532012056) (lf 2214764557) (lf 2214764557)) (node (lf 106115691405471) (lf 9150422830154240180278) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806339) (lf 8634112170965712289876) (lf 6778806339) (lf 6778806339)) (node (lf 3293509) (lf 7010528441314304147476) (lf 3293509) (lf 3293509))) (node (node (lf 55528088969251) (lf 1117015860944044056) (lf 55528088969251) (lf 55528088969251)) (node (lf 47834058006599) (lf 8486367067296275890234) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071985919098699946) (lf 792721503602212896) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3424627) (lf 6493974574551758274586) (lf 3424627) (lf 3424627)))) (node (node (node (lf 109960827576454) (lf 12214919222) (lf 7231916400593078714404) (lf 109960827576454)) (node (lf 3154468903) (lf 1080980466318344232) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898621072) (lf 1035933474257289280) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023607) (lf 891813890416492552) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 131950455947350) (lf 122058944790596) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8633977040986658373676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253801626) (lf 123159530176596) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 7674701295563557027852) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 900825483422728216) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 8412616117599299239990) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382426180) (lf 1117018059967332438) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424597) (lf 6125012669280108625942) (lf 3424597) (lf 3424597))) (node (node (lf 88859811084653856798556166) (lf 954857684640038952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 123157785346106) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 11812118576) (lf 62129856929895) (lf 62129856929895)) (node (lf 3416479) (lf 6494019610548032061466) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 7305703371390492999706) (lf 286725)) (node (lf 1035927981061849222) (lf 1053936877918584872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 136351925076026) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194347) (lf 130854232744046) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155211) (lf 981884783385329718) (lf 12349374500) (lf 1155211)) (node (lf 11879702695) (lf 128649974693928) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 8412697187890150195264) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 107761266884616) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 1117012563415990362) (lf 114362497499206) (lf 1220629)) (node (lf 105015777091735) (lf 119858310889516) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869909) (lf 136353669906516) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 122055186694156) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 1008911876090232856) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 116560447045686) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681093) (lf 8486511200076538052698) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408215) (lf 8191048005539336503318) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 119855827861528) (lf 91270202834976) (lf 1597587)) (node (lf 102816082665643) (lf 900822184887795752) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053955576127045770) (lf 8412697184591615311930) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171728) (lf 6493920521460625080328) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1433745) (lf 1116994971498381370) (lf 936849888703545382) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 1053968763756265512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308438262509764628) (lf 9150639008433912496192) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577847519) (lf 6051207673089068548108) (lf 16577847519) (lf 16577847519))) (node (node (lf 86871553228934) (lf 105557411561496) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261814) (lf 8265123224305089069100) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 136354475212896) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 6125012668180596998164) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 704536) (lf 6510092321) (lf 6510092321)) (node (lf 13624729795) (lf 1053942375477067830) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 8634112177562782056544) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539297) (lf 6272640665065582018582) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 1105960) (lf 12349341728) (lf 10000375941)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 9150666026733141884986) (lf 14966989007) (lf 14966989007)) (node (lf 1007715) (lf 6272586614173472079880) (lf 1007715) (lf 1007715))) (node (node (lf 5435957261) (lf 1026930675263766600) (lf 891813893100847152) (lf 5435957261)) (node (lf 3959873587) (lf 7379535393577343860780) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 1008916274136924232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 6051252709085342334988) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 954857684640038936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 499771) (lf 9150666019036560490540) (lf 499771) (lf 499771)) (node (lf 15101321425) (lf 8412697198885266473044) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 7305631310497920057364) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 128649974693912) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 9150611981338590085174) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407546245323) (lf 675621316220600340) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539307) (lf 7305793441184017317910) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122313) (lf 864785695783780396) (lf 6494001601647080685604) (lf 1122313)) (node (lf 130303739076749) (lf 14630469672) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595529) (lf 128655746220096) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 90169080578056) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 16644137080) (lf 936859785516154954) (lf 7674638256168252833928)) (node (lf 101167016476820) (lf 8412580083304722071596) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825608357357961242) (lf 8486529204579442917448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 91268860657676) (lf 3260687) (lf 3260687))) (node (node (lf 10478164998020239933460) (lf 900822184887795736) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12819325111) (lf 8043645207327418089526) (lf 12819325111) (lf 12819325111)) (node (lf 15772459235) (lf 1008926169741606998) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 999900282278887444) (lf 3342663) (lf 3342663))) (node (node (lf 15369281699) (lf 1053968763756265496) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 900822185827434554) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 101166076616740) (lf 7584194661) (lf 7584194661)) (node (lf 3375481) (lf 7674566195271317061658) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 9328459800) (lf 8191210137324945391642) (lf 1106053)) (node (lf 22542605918217) (lf 864791188308672552) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 8412670162993851039802) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058063) (lf 5682227753418909384712) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 1026920779927552054) (lf 111061680865316) (lf 1155085)) (node (lf 12819226795) (lf 1026940568519524392) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8486511185782886891584) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 122054918258696) (lf 1007723) (lf 1007723))) (node (node (lf 14295408787) (lf 1053967666459263076) (lf 122059750096976) (lf 14295408787)) (node (lf 105015642841239) (lf 128654404042796) (lf 105015642841239) (lf 105015642841239)) (node (lf 761941) (lf 15435874390) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 6272568606372032331796) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 1080969471201902616) (lf 14966579355) (lf 14966579355)) (node (lf 106115221553312) (lf 128655075131446) (lf 106115221553312) (lf 106115221553312)) (node (lf 129757741859012) (lf 8486529214475047567450) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440987) (lf 6272613643467817746454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 125353386082328) (lf 93469226123296) (lf 1409359877)) (node (lf 129205167038635) (lf 981886979388424232) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 8412724206189379584058) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 7674512142180183867400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 105562176667712) (lf 107763280150566) (lf 1695883)) (node (lf 132504104607919) (lf 1117024657037197352) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785989) (lf 119860189937736) (lf 121510330785989) (lf 121510330785989)) (node (lf 16510730462) (lf 7231799293808627335180) (lf 16510730462) (lf 16510730462))) (node (node (lf 18143619768341) (lf 5771690008) (lf 18143619768341) (lf 18143619768341)) (node (lf 94905178124558541550665754) (lf 8486511174787770613804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008928926708908190) (lf 136354743648356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 7231817312605183361044) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454623) (lf 15435874328) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 9150639026026098540640) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 6494019608349008805910) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 9060401192) (lf 7305793446681575456800) (lf 13221666949)) (node (lf 33538393350181) (lf 13422362664) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714443) (lf 8265042170506912530496) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 6125039683181291503624) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1117002667811340360) (lf 104465416306736) (lf 5436088337)) (node (lf 1466515) (lf 8043618180232095678508) (lf 1466515) (lf 1466515)) (node (lf 16711950537) (lf 1080973869248593992) (lf 16711950537) (lf 16711950537)) (node (lf 3211529) (lf 828750301761896460) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 1035922479140667416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 8412724220483030745172) (lf 15101304993) (lf 15101304993)) (node (lf 3440961) (lf 87970862596116) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 1053962166686400536) (lf 11476983971) (lf 11476983971)) (node (lf 954873085387358340) (lf 9150666024534118629430) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407411962027) (lf 720658412006014998) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375473) (lf 7674737329858134196246) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79790579942186610048679940) (lf 1053936880133685292) (lf 7674593222366639472676) (lf 79790579942186610048679940)) (node (lf 1062944631225090188) (lf 15704342568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 8265096213702441074752) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798679) (lf 7453232278088559411208) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 1008922873824018516) (lf 14899675230) (lf 5570224147)) (node (lf 30239992635415) (lf 9150449846254446313516) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 8634112164368642523208) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 828759097855049740) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 981886979388424216) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 8633941017687197483062) (lf 12819292319) (lf 12819292319)) (node (lf 15504007363) (lf 1080983764853276758) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 107762072190996) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 1117021358502264856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927851487757353094) (lf 8486403096093294919738) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906726117) (lf 891803993939427366) (lf 15906726117) (lf 15906726117)) (node (lf 3473785) (lf 6493992588950267789338) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 102263641554968) (lf 6125057710773940551712) (lf 1597573)) (node (lf 1333088032240467976) (lf 100061329932328) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 58829979639883) (lf 9150539925943575281722) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 6272523563778688778248) (lf 16040943823) (lf 16040943823))) (node (node (lf 774698310208405636) (lf 1080963975456096310) (lf 6494019617145101828134) (lf 774698310208405636)) (node (lf 16040583343) (lf 1035951066443415592) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 8486529200181396406336) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007709) (lf 6124985642184786214924) (lf 1007709) (lf 1007709))) (node (node (lf 30238650343447) (lf 1080990363735162982) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 8043735273822407524396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160135155924) (lf 125358956118106) (lf 123160135155924) (lf 123160135155924)) (node (lf 3457321) (lf 7231799298206673846292) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843104918) (lf 981894675969933336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644342851) (lf 8412670160794827784246) (lf 6644342851) (lf 6644342851)) (node (lf 129757741613220) (lf 8634112174264247173210) (lf 129757741613220) (lf 129757741613220)) (node (lf 3244383) (lf 7231844335302459260950) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483134469) (lf 131950455947288) (lf 8191147090228696973344) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 1080966172666970152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 9150593969139103825978) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990128) (lf 5903633718300100444168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433759) (lf 13422878792) (lf 130853024677926) (lf 1433759)) (node (lf 132504104607889) (lf 100067101294636) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832803989) (lf 128656283091016) (lf 14832803989) (lf 14832803989)) (node (lf 135255903944894) (lf 6272586616372495335436) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1261025489527685140) (lf 128649974317080) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911211163) (lf 8634103141776224976940) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348688) (lf 131957099724906) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506487) (lf 84672327663636) (lf 3506487) (lf 3506487))) (node (node (lf 123158188531870) (lf 981901273039798296) (lf 123158188531870) (lf 123158188531870)) (node (lf 55531042054213) (lf 8412724203990356328502) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 9150639028225121796196) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408231) (lf 891813891356016662) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 123154631229480) (lf 7453376406470775062560) (lf 73735)) (node (lf 90673421238059478307602444) (lf 1008916274136809512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 8855337980866691924032) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7231844327605877866504) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 14630871130) (lf 122057602613296) (lf 11879456909)) (node (lf 12550824099) (lf 8633913990591875072044) (lf 12550824099) (lf 12550824099)) (node (lf 16644735176) (lf 8486484168583169130568) (lf 16644735176) (lf 16644735176)) (node (lf 3326217) (lf 7674566187574735667212) (lf 3326217) (lf 3326217))) (node (node (lf 6241394715) (lf 837769590141796376) (lf 6241394715) (lf 6241394715)) (node (lf 34638576148527) (lf 8412553067204515938358) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 8486529211176512684116) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 6272640663966070390804) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 1035951066443415576) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276696404100) (lf 864793388808405050) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1071986469458690218) (lf 765696606900404250) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3482023) (lf 6051252716781923729434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 837769595309211702) (lf 93469494558756) (lf 900799099506311300)) (node (lf 3288719399) (lf 981901273039798312) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 9150539929242110165056) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130791) (lf 93467615510536) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 119856096297046) (lf 108864805060676) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8265042159511796252716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 9150639012831959007304) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 936849886958714892) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 1053944574500093976) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047702576) (lf 900819986804178998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8634112179769926238370) (lf 1035953265466703958) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342675) (lf 122055723565076) (lf 3342675) (lf 3342675))) (node (node (lf 30239724199971) (lf 864785690750451752) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 116560715481146) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 101166881873968) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 6272640667264605274138) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 1105944) (lf 90170691190816) (lf 1204363)) (node (lf 58827831877675) (lf 1053942375476805672) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 1053944574500323386) (lf 129206509461699) (lf 129206509461699)) (node (lf 8855513644349823500462) (lf 5682263782215928414216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590002182) (lf 954865384644313146) (lf 7453277330577507614758) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 1035953265466703912) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308438262509879364) (lf 8634112159970596012096) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 761917) (lf 7305577262904345001996) (lf 761917) (lf 761917))) (node (node (lf 84023517438318590189256710) (lf 1117024658312331376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1008900880974135340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393488019486) (lf 125359358771296) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309867) (lf 8191029990041315360788) (lf 3309867) (lf 3309867))) (node (node (lf 6509830175) (lf 1053952271081603096) (lf 6509830175) (lf 6509830175)) (node (lf 13356277955) (lf 981884780365398070) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 9150666044325327929434) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 6125057705276382412822) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 100064618266664) (lf 891813892027105312) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 954868679756480552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 9150611983537613340730) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 7674521149379438624776) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 981894675969933323) (lf 108863060230186) (lf 1187857)) (node (lf 8855301943827497320592) (lf 8264961094718503436332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470487) (lf 8265096218100487585864) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 7231817308207136849932) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 837764092583575576) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 8855473077860397006892) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401323032608) (lf 1053958868151484500) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440955) (lf 6493974571253223391252) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 1080980466318344216) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 9150593966940080570422) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 9150666053121420951658) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 1071957876451164182) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 128652189450280) (lf 114359947362336) (lf 1122439)) (node (lf 130303739125925) (lf 1080973869248479272) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078771728) (lf 119859653066816) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 135255098540210) (lf 6272631650169745866760) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940553) (lf 15436177510) (lf 13154844740) (lf 14026940553)) (node (lf 12013838485) (lf 105564659515436) (lf 12013838485) (lf 12013838485)) (node (lf 51133398278171) (lf 8412724213885960978504) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326221) (lf 7010501415318493364236) (lf 3326221) (lf 3326221))) (node (node (lf 4093911061) (lf 1053942375476805656) (lf 4093911061) (lf 4093911061)) (node (lf 12953575611) (lf 7379562420672666271798) (lf 12953575611) (lf 12953575611)) (node (lf 7181492323) (lf 8855473099850629562452) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 828759098391920660) (lf 3162439) (lf 3162439))) (node (node (lf 55528357437477) (lf 1035953265466703896) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 8633941019886220738618) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941613) (lf 936836691678330912) (lf 1941613) (lf 1941613)) (node (lf 3473779) (lf 828750302701420570) (lf 3473779) (lf 3473779)))) (node (node (node (lf 106507) (lf 12214951990) (lf 7305703376888051138596) (lf 106507)) (node (lf 4228243495) (lf 1117009263874179112) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1053947873035206720) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 999900281473581064) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 136348502523990) (lf 7674755370644922777670) (lf 14161207443)) (node (lf 105015777091763) (lf 8855337969871575646252) (lf 105015777091763) (lf 105015777091763)) (node (lf 990912328639266970) (lf 125358553464916) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 104463000387596) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 12885426200) (lf 6375596055) (lf 6375596055)) (node (lf 1441187618913386528) (lf 8486403093894271664182) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13134604257418382426148) (lf 1117019159478976598) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473749) (lf 6272586621870053474326) (lf 3473749) (lf 3473749))) (node (node (lf 127005875298467) (lf 94563771711528) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 125356808634426) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 11812167728) (lf 62129856897103) (lf 62129856897103)) (node (lf 3441021) (lf 828755800259641370) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286739) (lf 9059893259) (lf 8191147086930162090010) (lf 286739)) (node (lf 1035927981531652230) (lf 1080958476085461032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 954865381355978810) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090831) (lf 13288562758) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269899) (lf 981884783653765174) (lf 104464611000356) (lf 1269899)) (node (lf 12819243183) (lf 131948912230440) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 8855419045659984740416) (lf 5839151123) (lf 5839151123)) (node (lf 25233924212) (lf 108860778528776) (lf 25233924212) (lf 25233924212))) (node (node (lf 5704425491) (lf 1035951068658057312) (lf 122059079008326) (lf 5704425491)) (node (lf 101717107859607) (lf 123156845821996) (lf 101717107859607) (lf 101717107859607)) (node (lf 761947) (lf 14630469718) (lf 761947) (lf 761947)) (node (lf 3244321) (lf 5682272796012252938260) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 1026926274868150296) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272048) (lf 119858981978166) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497681061) (lf 8634085152666482901082) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424599) (lf 84672461881366) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 119856096296984) (lf 6494019613846566944800) (lf 1597603)) (node (lf 129204361732267) (lf 12482723880) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398212746) (lf 8634058113476532584506) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792662171696) (lf 828743704423596040) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695889) (lf 900825487650652224) (lf 999900283486847014) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 1117019159478976552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832804051) (lf 9150666030031676768320) (lf 14832804051) (lf 14832804051)) (node (lf 16577847487) (lf 6124994649384040972300) (lf 16577847487) (lf 16577847487))) (node (node (lf 100065692762246) (lf 109955994943512) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576050203) (lf 8486484153190006341676) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 126459138850916) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 6272586620770541846548) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293657) (lf 14630469656) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 1080963973643943990) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 8855473106447699329120) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 828753600967917590) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 1138728) (lf 1071957877122252832) (lf 11074117765)) (node (lf 33538124898341) (lf 1053947873035026472) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040730831) (lf 109964048269376) (lf 16040730831) (lf 16040730831)) (node (lf 1007699) (lf 828747002958528520) (lf 1007699) (lf 1007699))) (node (node (lf 2214731785) (lf 1035937874518523976) (lf 936849889374634032) (lf 2214731785)) (node (lf 1499315) (lf 102266124582956) (lf 1499315) (lf 1499315)) (node (lf 15101239497) (lf 1026930672914841672) (lf 15101239497) (lf 15101239497)) (node (lf 3547567) (lf 6125039685380314759180) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 94563771711512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362575917) (lf 7084387493895012302902) (lf 4362575917) (lf 4362575917)) (node (lf 15101321377) (lf 8634058127770183745620) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 7453205263087864905748) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 131948912230424) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8855473083357955145782) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245291) (lf 693635714730115092) (lf 131407546245291) (lf 131407546245291)) (node (lf 3285391) (lf 7674728322658879438870) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666164741) (lf 900814492534374444) (lf 828753601907441700) (lf 22541666164741)) (node (lf 792728653582860428) (lf 15033172008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353743) (lf 131954281152576) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 6272640657369000624136) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 116557292945492) (lf 13557497930) (lf 1204243)) (node (lf 11946721428) (lf 8486367059599694495788) (lf 11946721428) (lf 11946721428)) (node (lf 104576584816600607743361050) (lf 8634103157169387765832) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 7010528436916257636364) (lf 3293455) (lf 3293455))) (node (node (lf 10478164998019837231116) (lf 12482723864) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12819325103) (lf 8265006136212335362102) (lf 12819325103) (lf 12819325103)) (node (lf 15369789635) (lf 1026940568519524438) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 12349243412) (lf 3195211) (lf 3195211))) (node (node (lf 11611185285) (lf 1080990361923141656) (lf 11611185285) (lf 11611185285)) (node (lf 113812943986883) (lf 8043681238323460374586) (lf 113812943986883) (lf 113812943986883)) (node (lf 7584194605) (lf 792724802137096230) (lf 7584194605) (lf 7584194605)) (node (lf 3408249) (lf 87971265249306) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 94560952975371) (lf 107762474844186) (lf 1138821)) (node (lf 26940786663433) (lf 900819985864507432) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 8486457139288823463994) (lf 14027399305) (lf 14027399305)) (node (lf 16175194319) (lf 5903588682303826657288) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020038157) (lf 1035927979182309430) (lf 114360215797796) (lf 3020038157)) (node (lf 16040452267) (lf 1080983764853276712) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8634085138372831739968) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 130851011411976) (lf 1007707) (lf 1007707))) (node (node (lf 14295408773) (lf 1080989264223535204) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 131952938975276) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 16107044950) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 6493929535256949604372) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 1116998268757737496) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 131953610063926) (lf 4765294659) (lf 4765294659)) (node (lf 129757741858980) (lf 8634103167064992415834) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473755) (lf 6493974572352735019030) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 126452897726488) (lf 828759099197227040) (lf 2483101701)) (node (lf 129204361715875) (lf 1008908577555300392) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 8486511182484352008250) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 8191020976244990836744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302663) (lf 1008911878707740736) (lf 108862791794726) (lf 1302663)) (node (lf 106114751766673) (lf 6863008545114027376684) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330785941) (lf 123158724870216) (lf 121510330785941) (lf 121510330785941)) (node (lf 16510730430) (lf 82472767504396) (lf 16510730430) (lf 16510730430))) (node (node (lf 13745439023113) (lf 123151745089560) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178115550791936065562) (lf 8634085127377715462188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843297) (lf 128658296356966) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 7305604288900155785236) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454609) (lf 15704342552) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 8634058111277509328950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 9150666047623862812768) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506533) (lf 828759098526138390) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 9328836648) (lf 7674728328156437577760) (lf 13221798021)) (node (lf 26941055082509) (lf 954873077803057192) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 8412616123096857378880) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 6272613635771236352008) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 1117002668079775816) (lf 108863462883376) (lf 5436219409)) (node (lf 12550856883) (lf 8264979109117012951084) (lf 12550856883) (lf 12550856883)) (node (lf 136354475966664) (lf 1117002666804428872) (lf 136354475966664) (lf 136354475966664)) (node (lf 3227913) (lf 7010483400919983849484) (lf 3227913) (lf 3227913))) (node (node (lf 2214813717) (lf 1053936877918584856) (lf 2214813717) (lf 2214813717)) (node (lf 35738356244535) (lf 837769592020877366) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890896033) (lf 8634085149367948017748) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473729) (lf 6272631656766815633428) (lf 3473729) (lf 3473729))) (node (node (lf 12013854883) (lf 1080983764853276696) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 7379562422871689527354) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411765419) (lf 882787998591647766) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408241) (lf 108861718052886) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 1080958477897957420) (lf 91270471270436) (lf 79791760533807327459983364)) (node (lf 1062946280693858444) (lf 16107044904) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 8412670166292385923136) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 7674593206973476683784) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 1008922874092453972) (lf 15973417070) (lf 5570256915)) (node (lf 34638307581975) (lf 109962706092076) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 8855473093253559795784) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7010555458514021908492) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1008908577555300376) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 8855301946572114755638) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007331) (lf 1117012562409111638) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 108861583835156) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 1117024657037197336) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8633977048683239768122) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726061) (lf 936839990213214246) (lf 15906726061) (lf 15906726061)) (node (lf 3506553) (lf 828752501724708890) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 102263909990424) (lf 6272631663363885400096) (lf 1204359)) (node (lf 1333091880732508168) (lf 981884780365135912) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12175256455500754599946) (lf 981886979388653626) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 6493884492663606050824) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 1116992772206690358) (lf 93469628776486) (lf 79174300680324)) (node (lf 1450033) (lf 1053965465221333032) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8634103152771341254720) (lf 1744981) (lf 1744981)) (node (lf 1007677) (lf 6272559594774731063308) (lf 1007677) (lf 1007677))) (node (node (lf 47832447000599) (lf 1117019160754192486) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 8855392013067104190508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 126458467762266) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 7305586274501646270484) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 1008916274136809496) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8634031089679745056822) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 9150621008329054142554) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 136348502523928) (lf 96767761055776) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 1116994970222805032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 8486529196882861523002) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 6493929528659879837704) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695903) (lf 13422911560) (lf 828759099868315690) (lf 1695903)) (node (lf 864788446912544912) (lf 7822239236948668891180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 131954818023496) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 6493947545257412608012) (lf 3162371) (lf 3162371))) (node (node (lf 1261021641035644936) (lf 131948911853592) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 102816351084699) (lf 8855464070661142249516) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348640) (lf 136355146301546) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522871) (lf 6051252713483388846100) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453079184) (lf 1008922871206674456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042021381) (lf 8486511180285328752694) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720617126) (lf 9150666049822886068324) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424615) (lf 936849887629803542) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 125353654517800) (lf 7674737335355692335136) (lf 188423)) (node (lf 97318390292645) (lf 1026930672914726952) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 9150485886046581620800) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 8191075019440519381000) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 15033491552) (lf 891817192172601406) (lf 14026940557)) (node (lf 12550824083) (lf 8855274919476792344620) (lf 12550824083) (lf 12550824083)) (node (lf 16644833480) (lf 8634058121173113978952) (lf 16644833480) (lf 16644833480)) (node (lf 3178765) (lf 8191075021639542636556) (lf 3178765) (lf 3178765))) (node (node (lf 1812111373) (lf 12214255640) (lf 1812111373) (lf 1812111373)) (node (lf 11732412989545260630046) (lf 8633913996089433210934) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 8855464092651374805076) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 91269397528596) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 1053965465221333016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 8043645209526441345082) (lf 1630279) (lf 1630279)) (node (lf 1071986469458493610) (lf 747685507328426016) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359091) (lf 6125039693076896153626) (lf 3359091) (lf 3359091)))) (node (node (node (lf 900799099506311300) (lf 864791193073483830) (lf 828759099465662500) (lf 900799099506311300)) (node (lf 4228259887) (lf 1026937269984591912) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 1008911876090413120) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130743) (lf 828759097586614280) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 123154362794070) (lf 8191291225207982391364) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8412616112101741101100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 9150666034429723279432) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490073) (lf 12349177868) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 1080966172666970136) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047702560) (lf 8043681236124437119030) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876069) (lf 1053967664244621398) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 5903651740395191353366) (lf 3375445) (lf 3375445))) (node (node (lf 56628540203047) (lf 900814488306286632) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 12482953274) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080994218402152620) (lf 101166881923120) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375485) (lf 828753601236353050) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335435) (lf 1138712) (lf 6272640670563140157472) (lf 1335435)) (node (lf 58827831894059) (lf 1080963973643681832) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 1080966172667199546) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 5903624711100845686792) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 102263641784378) (lf 7674638259462424887334) (lf 1187979)) (node (lf 62126769446957) (lf 1053967664244621352) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879316) (lf 8855473088855513284672) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020074998952721350716) (lf 81373255860236) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 84023517546408279848181766) (lf 94560953106456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526455) (lf 1035922479141011500) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 126458870415456) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 82473304375316) (lf 3375405) (lf 3375405))) (node (node (lf 2214797329) (lf 1080973869248479256) (lf 2214797329) (lf 2214797329)) (node (lf 13624713411) (lf 1008906378532274230) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 8486529217773582450784) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440993) (lf 6272631657866327261206) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 100064886702120) (lf 909828290536620064) (lf 10000343173)) (node (lf 1417261) (lf 105558888153128) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 9150620990736868098106) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 981894679258415176) (lf 114360618450986) (lf 1140957193)) (node (lf 1080969475564880016) (lf 8855256905078282829868) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232641372183) (lf 8412670170690432434248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 864785690750451736) (lf 6107389979) (lf 6107389979)) (node (lf 102816283967642) (lf 9150620983040286703660) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321437) (lf 1080980466318360660) (lf 15101321437) (lf 15101321437)) (node (lf 3473723) (lf 828750302298767380) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 119852807929880) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 8486529194683838267446) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133265261609034) (lf 666607519896076296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 7305766419586253045782) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 131950724382760) (lf 122056528871456) (lf 1237127)) (node (lf 130303739125901) (lf 1117002666804314152) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298454544) (lf 123158187999296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 991349) (lf 6493992579054663139336) (lf 991349) (lf 991349))) (node (node (lf 11879587985) (lf 15704612970) (lf 1071964475802632260) (lf 11879587985)) (node (lf 12416491669) (lf 7822284272944942678060) (lf 12416491669) (lf 12416491669)) (node (lf 52232909905995) (lf 8486511190180933402696) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 90169349013516) (lf 3162383) (lf 3162383))) (node (node (lf 6241394709) (lf 1080963973643681816) (lf 6241394709) (lf 6241394709)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 6913024067) (lf 9150621005030519259220) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 7231916391796985692180) (lf 3211591) (lf 3211591))) (node (node (lf 55528088969221) (lf 1053967664244621336) (lf 55528088969221) (lf 55528088969221)) (node (lf 56630687899719) (lf 8855301948771138011194) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194667) (lf 10738376736) (lf 7584194667) (lf 7584194667)) (node (lf 3506547) (lf 7010483408616565243930) (lf 3506547) (lf 3506547)))) (node (node (node (lf 221195) (lf 954863185621057590) (lf 7453277329477995986980) (lf 221195)) (node (lf 7449468967) (lf 119852807929896) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1080969471202082880) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 12349145096) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 8191264204709729747014) (lf 12013756563)) (node (lf 101717107957927) (lf 9150485875051465343020) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 126458065109076) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 107761535320076) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 954868679756480536) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 8633977046484216512566) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604253569890156580) (lf 1117021358502264918) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490133) (lf 6493947550754970746902) (lf 3490133) (lf 3490133))) (node (node (lf 127005875364007) (lf 1008900880973791272) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 126456320278586) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503521126143398363182) (lf 108864000188486) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3473789) (lf 7010528444612839030810) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548883) (lf 9060401163) (lf 96767358402586) (lf 548883)) (node (lf 8486322024707295297670) (lf 1116987273641295912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 8043735281518988918842) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090799) (lf 15972917358) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1400971) (lf 1008906381149601846) (lf 107763145932836) (lf 1400971)) (node (lf 16040468655) (lf 136347495612456) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 9150566950839874437184) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130745) (lf 111059801817096) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677893637) (lf 1053965467436007520) (lf 130855172161606) (lf 1677893637)) (node (lf 135802102669479) (lf 125355869110316) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 15033172054) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 5903633724897170210836) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 1035933474257109016) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272032) (lf 123157516910646) (lf 106115624272032) (lf 106115624272032)) (node (lf 125909316706469) (lf 8855446081551400173658) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 6051252714582900473878) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794008) (lf 7305676353091263610912) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 954865381221548072) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173196812426) (lf 8855419042361449857082) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792527724592) (lf 7231790284410349322248) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1302667) (lf 12886007872) (lf 12349390886) (lf 1302667)) (node (lf 106114751783085) (lf 1080992560946429992) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 116561655005256) (lf 14295916741) (lf 14295916741)) (node (lf 16577716415) (lf 6272568601973985820684) (lf 16577716415) (lf 16577716415))) (node (node (lf 100066162565254) (lf 327704) (lf 100066162565254) (lf 100066162565254)) (node (lf 32439015923739) (lf 9150566939844758159404) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070927) (lf 128658162139236) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 828747003763834900) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293649) (lf 15033171992) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1116992771199778870) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 9150621011627589025888) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 8191102048734865047574) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 116557292929064) (lf 7453340377673756033056) (lf 13221601413)) (node (lf 24741897609229) (lf 1080969471201902632) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 900825484362317888) (lf 13893198023) (lf 13893198023)) (node (lf 1007667) (lf 84671522357256) (lf 1007667) (lf 1007667))) (node (node (lf 3288473609) (lf 1053952271081603083) (lf 12349472816) (lf 3288473609)) (node (lf 1532083) (lf 7822257251347178405932) (lf 1532083) (lf 1532083)) (node (lf 16711950549) (lf 1035937872303800392) (lf 16711950549) (lf 16711950549)) (node (lf 3383707) (lf 6272613637970259607564) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952621706) (lf 1008900880973791256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 532541) (lf 7379535399074901999670) (lf 532541) (lf 532541)) (node (lf 123710025113761) (lf 8855419056655101018196) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 7674566191972782178324) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 136347495612440) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 9150620988537844842550) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307900137643) (lf 720657312091734036) (lf 130307900137643) (lf 130307900137643)) (node (lf 3309935) (lf 8191237156723686408214) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134926016521) (lf 11543830572) (lf 7231871364596804927524) (lf 40134926016521)) (node (lf 1062946280693907620) (lf 15301640232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353737) (lf 136352327729216) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147479) (lf 828753600028393480) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 981901276059746388) (lf 1071967774337515594) (lf 1543675923)) (node (lf 12349374612) (lf 8633941012189639344172) (lf 12349374612) (lf 12349374612)) (node (lf 122610379350219) (lf 8855464086054305038408) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 10478164998020239884300) (lf 954865381221548056) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 12819325087) (lf 8412580088802280210486) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 1035947767908483158) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 104463537258516) (lf 3244363) (lf 3244363))) (node (node (lf 15369347237) (lf 1117019159478976536) (lf 15369347237) (lf 15369347237)) (node (lf 127007083520195) (lf 8265042167208377647162) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693613) (lf 101166210834470) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 6125057707475405668378) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 100064618266648) (lf 108861986488346) (lf 1204357)) (node (lf 26940786647049) (lf 12214255656) (lf 26940786647049) (lf 26940786647049)) (node (lf 936859236700815496) (lf 8634031091878768312378) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194287) (lf 6051162634893771505672) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 1053942377691824182) (lf 122056797306916) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 1117012562409111592) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8855446067257749012544) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 5534689831825006821388) (lf 1007675) (lf 1007675))) (node (node (lf 116558232961156) (lf 1117018060974129252) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 136350985551916) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 16643981398) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 828744804740546580) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 13422362648) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 136351656640566) (lf 5033730115) (lf 5033730115)) (node (lf 125909249589412) (lf 8855464095949909688410) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490139) (lf 828750302432985110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 128651921014808) (lf 7305703374689027883040) (lf 4630585349)) (node (lf 129205167055019) (lf 1026922976333217832) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 8634085135074296856634) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 81372987424776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 1035933476472012864) (lf 114360350015526) (lf 1433735)) (node (lf 132504104607917) (lf 7084369473998944649260) (lf 132504104607917) (lf 132504104607917)) (node (lf 117112149942421) (lf 125357748158536) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510599358) (lf 6051225687487578062860) (lf 16510599358) (lf 16510599358))) (node (node (lf 18143619768329) (lf 125351036780568) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 8855446056262632734764) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 131956831289446) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 7453178241490100633620) (lf 3408183) (lf 3408183))) (node (node (lf 105563922088080) (lf 16107044888) (lf 105563922088080) (lf 105563922088080)) (node (lf 1613893) (lf 8855419040162426601526) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 9150621013826612281444) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 8191147084731138834454) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7231862348606289805445) (lf 119856096297000) (lf 8191237162221244547104) (lf 7231862348606289805445)) (node (lf 90673421238059478307651620) (lf 109956934729768) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714439) (lf 8486403099391829803072) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 6493974564656153624584) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 14228217940) (lf 111062486171696) (lf 9731940489)) (node (lf 12282388643) (lf 8412553061706957799468) (lf 12282388643) (lf 12282388643)) (node (lf 15034122440) (lf 8265123239698251857992) (lf 15034122440) (lf 15034122440)) (node (lf 3260681) (lf 7231844329804901122060) (lf 3260681) (lf 3260681))) (node (node (lf 2214813709) (lf 1080958476085461016) (lf 2214813709) (lf 2214813709)) (node (lf 35738356211759) (lf 8043618185729653817398) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101206689) (lf 8855446078252865290324) (lf 15101206689) (lf 15101206689)) (node (lf 3506497) (lf 6493992585651732906004) (lf 3506497) (lf 3506497))) (node (node (lf 15235080355) (lf 1117012562409111576) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 105565599039546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129207851638955) (lf 10067337238) (lf 129207851638955) (lf 129207851638955)) (node (lf 3441009) (lf 114359276273686) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605864921497911300) (lf 1116987273641295879) (lf 6494019616045590200356) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 16643981352) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 8634031095177303195712) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986667575) (lf 91268592222216) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1117009264881107028) (lf 108864402407486) (lf 10134659219)) (node (lf 65424633159703) (lf 900814489246040108) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 9150620998433449492552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 7674638245168773726220) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 1026922976333217816) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 1035951066443415638) (lf 15772442819) (lf 15772442819)) (node (lf 3293521) (lf 111060607123476) (lf 3293521) (lf 3293521))) (node (node (lf 30239724216359) (lf 819749693805658152) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177416278150) (lf 8855337977568157040698) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175177957) (lf 11141079078) (lf 16175177957) (lf 16175177957)) (node (lf 3539321) (lf 7010501423015074758682) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335431) (lf 105562176487448) (lf 6493992592248802672672) (lf 1335431)) (node (lf 1333091880732491784) (lf 1008906378532012072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12175328513094792527882) (lf 1008908577555529786) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 76974940848136) (lf 16040911055) (lf 16040911055))) (node (node (lf 94567664820362) (lf 1116992772475125814) (lf 828759099599880230) (lf 94567664820362)) (node (lf 35737416605737) (lf 1080987063388209192) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 8855464081656258527296) (lf 51132995625029) (lf 51132995625029)) (node (lf 893021) (lf 828743704692031500) (lf 893021) (lf 893021))) (node (node (lf 47832447049751) (lf 1080992562758418538) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 9150539918246993887276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 131956025983066) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7453160227091591118868) (lf 3162411) (lf 3162411))) (node (node (lf 2214846489) (lf 1026930672914726936) (lf 2214846489) (lf 2214846489)) (node (lf 5570617411) (lf 8855392018564662329398) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 8855491117547673960538) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 8191075027137100775446) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630683653) (lf 136348770959384) (lf 8781442900588476366880) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 900825483422728232) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 8634103149472806371386) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 828744803935240200) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 109960223178824) (lf 96768432144426) (lf 1695919)) (node (lf 1080969475564880044) (lf 819749695953223724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510330671253) (lf 136352864600136) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 828747003226963980) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685128) (lf 136347495235608) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 104466155454634) (lf 9150611975841031946284) (lf 104466155454634) (lf 104466155454634)) (node (lf 12986944728738600452128) (lf 136355548954736) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359035) (lf 6125039689778361270292) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079184) (lf 1026937269984591896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953868501719538221060) (lf 8634085132875273601078) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 9150639029324633423974) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 999900282413105174) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 126452897726504) (lf 108862389141536) (lf 319495)) (node (lf 130304007577771) (lf 1035937872303685672) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502259728) (lf 116561118134336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 87970057289736) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 15033524320) (lf 12752191550) (lf 10805715081)) (node (lf 12416606373) (lf 9150422824656682041388) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 8855419050058031251528) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 87970325725196) (lf 3195149) (lf 3195149))) (node (node (lf 4093861909) (lf 100061329932312) (lf 4093861909) (lf 4093861909)) (node (lf 106115691405487) (lf 8855274924974350483510) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 9150611997831264501844) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 6494019607249497178132) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 1080987063388209176) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 8412580091001303466042) (lf 47833655337027) (lf 47833655337027)) (node (lf 1062978719843958954) (lf 792721503199559712) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3391859) (lf 6272613645666841002010) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960357789828) (lf 900819990092513334) (lf 7010555471708161441828) (lf 109960357789828)) (node (lf 7449485359) (lf 1053958868151468072) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906933904) (lf 1026926274868330560) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023655) (lf 96766150443016) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 128652189450326) (lf 114362363281476) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8486403088396713525292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 119860995244116) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522841) (lf 1071957875780075532) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 1116994970222805016) (lf 6375596059) (lf 6375596059)) (node (lf 11806208975238779502624) (lf 8265042165009354391606) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 59930162520133) (lf 1080989262411497558) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391829) (lf 6051225692985136201750) (lf 3391829) (lf 3391829))) (node (node (lf 88858040197222780681601030) (lf 11543085096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 119859250413626) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 882802292242808880) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 91269800181786) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597579) (lf 116557292929048) (lf 6494001599448057430048) (lf 1597579)) (node (lf 58827831861283) (lf 1116992771199516712) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 1116994970223034426) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 6124985639985762959368) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187975) (lf 981886982677020730) (lf 96768163708966) (lf 1187975)) (node (lf 62126769446953) (lf 1080989262411497512) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308434414017740820) (lf 9150620994035402981440) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941725) (lf 5682272791614206427148) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546408279781031942) (lf 100059182333976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 1080958476085805100) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 128657893703776) (lf 15101321435) (lf 15101321435)) (node (lf 3391789) (lf 5903651739295679725588) (lf 3391789) (lf 3391789))) (node (node (lf 4362346521) (lf 1117002666804314136) (lf 4362346521) (lf 4362346521)) (node (lf 14161584323) (lf 1026920777310191670) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 8855464099248444571744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 6493992586751244533782) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 105562176487464) (lf 936849888300892192) (lf 11074084997)) (node (lf 26941055131685) (lf 981890277923356712) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8855491099955487916090) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 82472499068936) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1008916276754251848) (lf 855785096081817648) (lf 2214731789)) (node (lf 1080969475564863632) (lf 9150404810258172526636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12618104422856248672326) (lf 8634031099575349706824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 120409073901723) (lf 900814488306286616) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362575931) (lf 8855491092258906521644) (lf 4362575931) (lf 4362575931)) (node (lf 123710025212113) (lf 1117009263874195540) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 7010483405318030360596) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 123151745466392) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8634103147273783115830) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609002) (lf 9127763976) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 8191210135125922136086) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 130852622024736) (lf 1368199)) (node (lf 130304007577765) (lf 14227767336) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078722576) (lf 125357211287616) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 958565) (lf 828752500516749320) (lf 958565) (lf 958565))) (node (node (lf 14027071633) (lf 16107266160) (lf 13289062470) (lf 14027071633)) (node (lf 12349489316) (lf 864785692227010604) (lf 12349489316) (lf 12349489316)) (node (lf 52232909840411) (lf 8634085142770878251080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 6272640659568023879692) (lf 3211535) (lf 3211535))) (node (node (lf 4093911053) (lf 1116992771199516696) (lf 4093911053) (lf 4093911053)) (node (lf 12953575599) (lf 7822284278442500816950) (lf 12953575599) (lf 12953575599)) (node (lf 6913024035) (lf 9150639019429028773972) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 7453277320681902964756) (lf 3227975) (lf 3227975))) (node (node (lf 11611185315) (lf 1080989262411497496) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 9150449853951027707962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742821) (lf 10738425888) (lf 7315742821) (lf 7315742821)) (node (lf 3539315) (lf 7231844337501482516506) (lf 3539315) (lf 3539315)))) (node (node (node (lf 352267) (lf 954863185889493046) (lf 96768029491236) (lf 352267)) (node (lf 7449600047) (lf 123151745466408) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1116998268757917760) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 1071957875511640072) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 1026940568519524363) (lf 111063962566726) (lf 14161240211)) (node (lf 101717107957911) (lf 116559775957036) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 128657088397396) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 108861046964236) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 105558888153112) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 8855337975369133785142) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076771388835266596) (lf 1117024657037197398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539285) (lf 828747003898052630) (lf 3539285) (lf 3539285))) (node (node (lf 819750800901554310) (lf 1026915279751708712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 128655343566906) (lf 13490512069) (lf 13490512069)) (node (lf 13503516619794991923246) (lf 1507445) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506557) (lf 93468823470106) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p36414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c11a4237810e08da897c087225d08e60438238a267021c899412980ba04a203cc05b00f1024e0418092812f020c04b412380ba048a03ac05b00e944860429120828b02140a24143810a050a0a4c08502910fb603083ec87df01841f7515d874645728a4c03f229145460209150a223017c88842a18542088290dc56f004d479e077812580ba0492391c7d30e45456606391e68dc70604093c05d024d151e068809581060252067c54722b100ee01d80cf22a50d563718354a433152c35043f180c20fc290bc5ed04d1485630186b0a39b19443575171807e45c28b7d1cd043645ba909c0e702560462908c4050b59483e0e181eaa263021c898520d80b600fc03a51e5807e45528f0c0e1088602e23b6d1e5011d1b7e029808123c21db204dc09b0eca1b7a8fbd1f70351482e13c91cca4131d743b2c7f30ec9481e0438281017110960448424a40b0ac405c472b81361cac08d4429811210a28eec3fb08ad000e1768002a3a7029415e47d78052023a3b6c42b00a60e541fc83e08dc31b8404d47438ed21162370c6e10d9a01ba373c6e701351c3e366876c8dbb1b7404d46e38dc6026a377c7f90fae1932368c053041600b40354005825e031410682730007014c36887950e1e07dc002800323a51b4602986d10dde4772371c6e30f8a1d0a8ebc0090136475c35b471b8f2a1c6a3f0c05d031e048a3abc7e10ead1d8e3a28762a3cb479404d51458136115c8a286dca4070a1c3185201a3e60dea8ffc0d30569476e0e191daa3fb1404241851709c51f9e02f87e6a3f71c4c3f551f9868a0a5c1bd47398ff21ce28fbc6eb0e0947d63b887450db547ce3bb874a8d7b1af43b851f183ae0b928e3c28303fd1a06340916d8d3a1f943fc87f68e271f4c3894071814202b403846838cba11fc28186828d871b0c3be47e78506471a3c4c4790a691d1e3fc87888e6f1cdc40187468eef1fa43f346e58dca026a38bc7f90eed0a8638b916d054147be1b986c78d8e1cda8f6c4450171478e06791e2824301740c6830302411c363f0870c8d9b1f8436651e780ae08348f351eb80aa026c395811e8e53200c39b471981be153c0db42a38e321ca415151e9807a01ca8f3c02b00d51b5e3f986d6a26b193434e91350fa9474632691d10f491c2e38587f30e31479636e87f10da9478e041803b012547863b186bd81361af437351df8dc2026a3afc7e10ebd4776035800102311ca63f9872880e300f403846ed8dda026a375c7e10dd51cae37587e10dc11bb637186ed02311ae635c872a8dd31fc437451cb80d6026c8e586c8a3b70a3c02f830103fd476618082dea2df45bc15047098fe21c223adc7f10eb5475e3f986de828f02140a351d581420ad28e9c11900d61ba43f886c8a3a3200c3ea51cf810e473a3dec7f90f79473e1458236a39b06fc0fb47278542026c39391cb8fe21b728e4c05f051e471e0e181fe80ef016c03b51c580be0a3c0e182008fa31894360c6c10fa110260208408829702140a547358c121ab2362c6c50e69470e0e681cf0cb51a0e24e877d0d061b0e36187eca38314240d085348e8f1d1c1ba51bf8cca19fa8dec13d02c5465e8cb87368d7f1f9c35f874b06e546ee8db8538a3730b1417051b78f3e1b0c3a78374a36b1a6c1ba51b3a2be009a363c6c70e8d46c629a866108fa1e743bc849ca35f07c480f51ad853e2cd28d5c1c5008a07aa8d4c7470e5b200c39651a78eee1fe43cd51a588fa46028d1c11505e946860f882f28fb31f64326519f8dfa1de63f48778a33b19c4356519b81be0e2a37ac6c30de91cfe3c787a10e7d46663ba878790061e1a8cbc8030fc5465606e82b4a327138c8c8c64d0f161fa43ec518f897e46363ba878190061e028c5c33906760b4c11a5189a30a196a8c3c2b3055602e28c2c021004615ca8c1c1d3051a08d28c0c66f022a13028bfc28b046545f61448234a2f70edc00487550fe21ad223cc7e70fd21e72237c46f014a11e28bcc66108fa126a8bbc00f00460f2a0e3c1c7038a0cf28bac339067a021c0e2828b046945ce1ad8338a2e3016c06c8070a2870e8c8a1516f8e1245b63f88726a2d7029405a81b087d701841f5407380b6035c03947618ec21bb63e286eca2d30b1c16f5167815602c401351658bc6458e32f858122c31a743d487e90ff5457e0e381c90cb54576030844707d5456e07a8492a2b3110c8abc1850a55455606b915380b601c28a8c0d700b6102c03947918fe21e428a7c0ef021d06e604f80ad036906ce0dc80a10365453615e914b816606d28a4c05b01b201d28a3c0dd057545163f88768a28702242238420a2831534350453f8a7e1a822a0c18503621504350513f81120e7489f440980b6036c2048072a27f10fc21044038882100c1f5513d8d3a0dcc3fb87f90e9144ee0f481e3004d44e627091378d3a1e1c89ac8030fe944ce2e29131851a08da897c1cb046544b632e86810af644ae3f287a78ff21e9a894c24f0d3a1c8c3e987fca24f1404271512588c211a405c51238cba199c341512181fe051288fc6550ca216cc2d6829103fd1a1632e8684a23b19743348682a2370d1c1a18bdca2330d1c1a48ae8a22f122c2468026954f178455351158bca0a7431351138d1e0b0c1a6833f065144460e58289040d443e280868d0a2e120c270510d83e2084233fc65d0cfd) (ReplayFast.packedGroup 6 0x1ca419441d183a2074c32d53438cb6074c19e53418386080299fc0e108e94cf606e838305694cee0c180b8a67303740c280b8a66f113c1f7533585020954999c1c504654cc6011930b265f445c087532d9dea00c47b2532b8bc64bfa994c55722594c9e2c09325a25619fa991c04d24794c4698880b9010a0cf28b6c65d223a0d148b65321868a0a7489e531fa54a16fa98ec62526371b043f546418ef21efa17cc4210bb10bc6178864105f14c662d48206a62f0a141b65315850a0ad2989c79f0fed4c46043828b01714c3e14781fe8e570154395530d809a009a985c56b261319ec32d53078b2217cc04c5305830e03dc094530383120ccc145836c857f09840698092856f0afc05182b6a6030d1c5e851b18d3646c297fc5550af54bf623e849ca5f71d143d252f98a221a8297bc6750d114bd60788142a5e7467c0b252f1863e0c52977c32107154bb62f486a0a5d71e843df43d38bde18e21e4c3c900260f4a974c6570b214b9e3be87f6a5cb140429a52a98bbe4aa2971c48909714b860f382e4a5bf0b1c17252dd84560cf296dc7790e754b662b185d0a5af1bfc3fb52d588f219fa969c77d0fda19fa968c77909394b3e3f2867ea59b159c2b28026a5971ec43ef52c9891213d2963c65109e94b1628686a0a40b0aa490252958a064a52961c60f017147ce8f98374a58317ac35052bf8bb61a8295ec61b0b861a8295dc2af07111be639486f8a57308ac2e952b78dfa1c043bb92b58d3a18ec33f52b38ac61632958c2c7066d4abe1578634a55b0a34955c1c504694aa6040807f252d4a9e33f92a58eee1efa951c19507114a868fe929fa5361e2a94ec73b25371ddc33f5299888611b405c52978aae170294ac47f09c94a4e04084370db9402e04180d101713efe1cd83ff07d53e0e2cd87738f6e1dca0bec047012905de0be817302ed05f60be8f8102f6402a0bec17902ea05f47c1417782ee05d47df52918dae1d72947c0c9017a031c77746d58dd21b52946c5690ba149e60609278a51700d43b65289850e18b4222861aa50f061c07b8142a50b13bc890528381fa0b1c0a1528181e249fe0bf8142a4fb07ac16482e0a4f7030c93cc035011d48de2f59236a4ef050c0a380ff09e9486e15c80b708e544260c68122a1fb15c490d50fba1fa10bc21c90faa1fb442421690fc8b4b008c07980f507e2167e2cf85a50cb549d631682bca4e715cc32d527181ba06ba937c3f1081d49b62068078a4d719e435543a7874e0e9432d522b808648aa934c3a10795499e3da878b09c1499630686aaa4c71c340fb5261858a0b7a92fc6c9085e1b7292ec18f0251496e8d48372a4b3184c355525781b21fa292ac00b0129494e0069152a4a3158c2c5524f8bd2493630185d4a49702cc0d752498c5e1a82923c25f0d4149160c8836c86b30d6405c51e1850a06448f05243821e03cc16f52418ad2175a91fc38d07bd48f61d083cea47711341f85239889a0fba91bc5630bad48d60778122a467102c03b47998f0e1e64299523188820faa917c2d70cb548b613186a0a457035404a52298e521f7a913c39b0795489601283cca447457c0f547438dba1d0a910c7410c9945368a6836ca43f0b1c19e5213808602528eec03f22a545be2169052a29b0a4c3555127871a0f82401c7510d3920062338638854709c415182208fff0c0c3fec18d024d1fee216876c8ff3035404941bd80fe08fc0de82a08feb037c0d847f38d3a1d441ba43a187420e7c32d47f181ae1fa601e91528a8f037c23843198086151a188c3110ca60c623ecc05722dd0a8613882a08edb01ec3b646df88661b7a3ebc0c923b91f4e06e914c8f9305b4909400582da00123e3c07b0fad01be029806e80d7014c035406d80a601b22e0c68b0b8116fe34585be8b7b1a2c2de44e18d1a13822bec65f0af915fe32f857e83ef015c0fb408f80f6023a110c07f04410f8602c83e0882f020420b43df80b20f7a1f1c05907c507e602b81f8823f015408f411b80aa046a08ec0550239046602a8118882b020420a449f8cc2127a251c6610945128633084a0893b198424e43298d1e0ca2272c68d09c9138e34684e28f831a34893432d8d1e0cb2195c68f0655126e330849a8b03197c2c045798cbe15e22bdc65f0af51ed63f487d88f531fa43da47858fd21e12398c7e90e611bce3f486f28f431fa43d447538ff21fd238fc7f90e3d1bee3fc86fa8dbb1fc436e46b58fe21ad23a8c7530ea11d063a987408e4b1d4c39247158ea61c52380c7530e011bde3a986f68f3f1e843cf478f8f421e3a3bec7a10ef91bfe3d086fe8f771f4c3e047b78fa61eda3d5c7d30f551aee40186ba8f63200c3dd474590061ec2243c745090d1f163a287c88f2f1d143cb47718e8a1dc23cac7950f8d1c1e3e287068d6f1fcc35b469d90021a723fbc7ff0d391fd63fb869c8fbf1fd434e47dd8ffa1a723edc7fb0d3919363ef864c8fab1f7432647738fb6193235dc7d50c99121e3b9848680131aec00446b78d6e002235ac6b500114876145860306b608ea905c0572415471e02f91c6a3fb1a348fe5183810e460a8bec08722f945fe043917e8807018420144218112108204cc083013107fe02f81fe8847022421144278112109a103c05f040d080e02f82028403017c100420580be081211dc087047508ce0438232846b)) (q (ReplayFast.packedGroup 6 0x237243fc089010e48dc447821b217121ae2fb834b0d59212679e8f27029e3a5a193d34f0642238c1938899109221a2426c50b0cd21a3c7eb48498106021c424829506fa213446c886b0d1e222c2f1834311be142c282887f1e22221246fc65d1fae1d4c33187cd0c4a17dc35648d9909202a400e81ff07060df4334868f0cba23642ed8343064a4ddc788868111b7141446948d98106021c13582dd06492236041808710d717cc9b543259d2a3ca4192886a909b211446f48498106021c13482650bb617b42f981d7109219a443d48498cfe1f943d388dd26c62362422c083010e0abc9b847958d3e09a2193c32711311b962868ec68bfb10dc2fe87950dc920f679a814f1d210c9e9a78327107a2114053809d10920b7446d8e9507060dfc0d8884d0a1a4df2424c88d015200740ff823d001a021c0428fe920c223dc424906e91ef02140438fe901524cf476c488d815200740ff823d0106021c44688db11ee399476f820f21264cf40a7901c91ef02a4041808704163c2c709933d029e393246dc09d24a5223604380851ffd21261068e5b22aa3b6241ed34f003a08f40448083001a021c10d884906fa237491b81eb107a0c9477d8247210920f611e801d001a07ac05481ff01060214446883d1116076c7f8488d911a091c7bb8fee911b3a7c75882ed1d7121ae041808524523ca2424c21b064e0c84471801d068208f4044800d010e21241c4834b10d63c947f581eb246e223c33482c3253a0caa435c8490712086c34f8089010e021446e85d50bae1aa432a84fd26f9213e33486651119212610d869f047a029c04e808306fe212419288db1db60b749b289010a1a06c2424c69f047a3c947f582dd26ca2372193d34f047a0034193838306fe4554424884d04363c944358fea909b02a400e81ff010e02147bd8ff31ff23ff472182ed1dc92126006915506fe0e0c054801d03fe021c47b89071dda21247858e65041e424a424c089010a20f4405813d109e13ec27c8f11109a11ec28a937910913c2e10582091ce13bb6054801d03fe021c830906f1fce396c772c20d1079241e47b837f015200740ff8083010e0b744838ee90106021c04281551e164da47a949078106021c7ac81551dc923de1bf8383047a020c10d832511b621ac76d48db848e08fc776486b81120034043801d03d648dc46e4327a69e0c8447188db120e0c9c79c8907064e0d04347823d11ee3c7c4358e95027a4ddc78888fd110a142480a4f1f920e0c9c35085ef1e3e3b640ed88449e3f4d9c44548f7847a02a404e88f6864f08f4054809d064e23de97682b926f50c9e11e821b064a0c9c47b8f1ea6f74dec9bec13d11a54dee0448087010a13ec27c86550bb21aa41c44f1f8112021448084fb1e2219649bb82e491ef02240068087003a07ac91b8831111e3b3408a88f6920f08f404e8089001a021c00e808526f6086c9be8f251fd607ac16e923722a620c448381a11eea3c7c0968e40a6fb08f4054809d05721a842f488dca6f702a400e81ff0106021c0428eb31ef63fcc79c8fe9049a3fe41be8ffd26d30bb443d4f3985ba3a52792c083010a091c11f8eb49db73b6c121907691b70c8447183410d1e1a842ed88db1e4a3a54282821b1e72223c80ac6691faf19743404f39827a08f4054809d01120034043801d246e17a40f582b91fd621140ed88d89e4b234c763c089010a147c27c4e95810e3c9474a814f02aa3ce274acf250106021c74a814d1d8d3b6604180871db2053c80a48db803a02a40ff887b26ee3c4416e936711b62114469813d03b63faa46dc23d013a4ddc78880a9010a0df415c862b0d5a19dc42288d311b604f47eb5367847a02740549367057217bc46c53678112021c1c4834b26ce4da410d88dca6d30b0c3348341253a0ca29b2c089001a021c00e9364a0e3022404385e10bce4da27f3d0711f3a0bb48304f11811202142878fe69e173c2c747837f1e213a3e7828e8f029e3c1a785cf0b064a3c128d1c66f23454de6285866f022a0424260918d09394dde00d800d021d4dd623f849ca5cf1a3c9734feb8106021c0428eaf1fd2090c7f54fe7891213ea7bbcfe705da3dda914d22905da3c147ba81591d3d48a604180851faa3c8c0ac8eb09ba71a3c0438085065a374c91453738bda1a829b8c5f104d14dbe2f0821b065a16fc39ec7bb0e791f463e887dc9faf07c47fb4f258106021c0428eb31fae0564792536d8f7616fa9b5c1e704d54b2e96585bea68b1a3c1a09344a6d323749b3d23711b1240609e8900a49b0224043924ca6cb48dc2eb81eb122f195c172486ba6ca245c2f2886aa6cb17742f0886ca6c7155c2bd5361a6c2178c2ef8916a6c3242c2ee890ca6bf0dcc3a593598eee1a12794c083010a3a6674c8f289e7f0d2c3574ecd8cd24d6274cce991e7e0554766535d8e721cba794cf291fb94d6e12f82b8a6b30bd433f93578d8a1fba9aac49d0efa1fb488e53538112021c2f085e7111e48dc44553518d8612729a7c01b014e04a2760c159029a3b02968d2d10fb54d36973849aa697197433f87e526931e9c3a986430af53ca679481591d713a660a6814f1d314d1e14481cb040112ae06e93470386471c33d828303d60ad415c85ef0ac2162c1c082c50d42196c17083150956453a9a3c2832681192631e8649097d4d162f0821b0fbe) (q (ReplayFast.packedGroup 6 0x1b72926c675063e424a456c809115a203a79ecf0f1e7a389402e805b248304ac71b4f3d80ba3c3c02d8e509e1f3cf409781311e1d3cf679e812d1f1d38ee71d812b1c5548ce0968fb4a45312cc3505041825e410272ac05d00b638f472a812b1c59214642881a5107d475e1048e7690eb221c0d28874a327016c72b48bf825e04c478e48a5917e20640d288a49e3304bc0988f18a1a723d40d288aa9077018402f86090b6914e643d883b064214e2456c1f1105914e68698539115a067c0d18826915b22b40d088168a7302b404f81b70162016c82d8477232614e445291d7102d464e91488268a73416c29c87a30ea2464a914c05b117e475e0348e56a327017c02d8e57204648a410683790c5a46361a5919ca1a702b404f81b71012214441f81a520b623ae04f80b108e120ee43d84c911d620244258851108e11f4190883f034a14e43ce878523020c7c41d48eb91d60c8418f918d23ae434a8c6c671016202bc056919d0d560db48c6852aa1a70c8418f923300be017402d90d31c7e3a2c73b8e6f0d523a041b882ed10e9434e02f91930d52434c10690b0a3270174920820d1f62432c0979192a483017c02e8fa9213e42a40978371102d48ce056809f036e02c4057905d0a5646341b6919d23ae48a602f805b1fd9475e057809f24e93fb67f68e56a31b005400582c7231a043c172518d8ce202c4057809f00c2017c8c686a90b6a475c35084e908ea0cf431982550569475e005801723ae196c277833d04b607ac2f59174a3af006400580170b0a07ac2f68572a31b19c48ce8337067213a427786a10cb6096c2e2918291d7018402d840f063e4632454c81f11d60694454518d875e475c4258851108e20ec861866f0a0e11f4260918d0935475e057809f23ae48a491985ef0c720c840f382b4a467006400583d0a45302bc04f805f00b63a24857820d21a20c8415e51d780be016c74490af041642328c9c2ed101d39e6030805d00b63ecc73c812f20754556416881907ba2082861c8091096045441d5075841a082c83a50bf8be6079c97482dea127017c02e82c5062d42161058e88a0df018402f90618ac216ca7ffc06100b639e410690c29ffb017c02e835d06213fee8d483749fe7061c0914ff1808248ca3b3c42b082a0edc3abc7570ecd3fbe2b485d89fdb40d410690229fd70e742104fe98cf21ab27f3d1c303fd3dde1d5865a9eb3012c25a83d09ea703ec0944f3982f2047a794d1f30d093c9622585c90756108a78fc7dd0f7616f2785c6671a193bb602e8123003602e2772c05f0402007405c4edf8a0a1a34161813d23253b6e2ab855b1a493b663048eb98cee1aaa73fc03d00ed244e1d989118aae15e2484c67906ba1aba449c5610b15223e165810b05c9222e2fc855b0b790ef61de83c5004d2186023809890bb0224043924090b7437473f83f721c1216608a8fb8909f0c9c43d884e90ab1ebc38a8210909f02a400e81ff00e62114193884f112621747638912909f01cc42283270112020c0438861109e216491b85ed0bae2154134826b0baa154c2f1829503ae17dc31289150af5216642c80ab0152216c30d85f921d9213e4278073108a0c9c05580a90112021c44590b921ca19fc3f287a7111e186c48885bb21d9223e0448083010e48dc2f685d7121209ac2a985e303ae15ea445c0a9003a07fc0398845064e02ac04480871d8e223c30d92371d72178c445488f815200740ff8ec7111e43b275cc88f0112020c04392370bda222c134826b052a075c312932b122b1e843e7488f8112021c2fb85f91d72223a430c0a9003a07fc1938915112e2184763c1f1214d3ae62f685d491333eb484b82ed217d01ce03988989d3f182431845378a2a14da74bc65d0a121a0274ac7750f021302748c1091d1d374e2a286ae921b142c485c10925f921fe336855b22691cd633b873480e701cc43f88e291fb155432f913491e7186c35548ed8ce61a22474c39523ad237600e81fe90ff0c9c43dc6710d11213615c838a904b19641704249a62614d2039c87b269e0c9c434887f109a3c44039824925f223f2124c65d0152020c043801d010a141409e82c306821a3c7fd8eb71efe092434e874106560bb40ff8ff480e721a49a7832705860d0432e868f0106003404285db00e6141409e869d1ba63adc7bf87410486091c19590011fda0d2c176838709563fd2039d34f064e21fc4268f11058602ac00f800d11fa237441284c50a9e23cc45e83eb00e604547d98e3707f23ed246ec327070e0d2c7888ecd104a0454479484d90d221fc48688dd109a23b4485850511d1242e10d85e105860d044858dd2909b0d042f0884c91bb2374467490b827a23a676388e891bb2374434890d0a1619a41a0865d0d1e242c2ed86809217022404380850bae195427d890a9c9b17dc3584e438bd24932486c86910fe235c286890d0586086c2f084ff06824df46e9490d90d221fc46b850d09fe1a7c485c2c306821a3c46e86690cba022404385d70aa641c4467913508fe234a3eac7d5120f1df424d49018efa1f5247bc67d09a1237e2f786a090ff142443483410cba1a3c193887f11be19a433f87e50ea6176c2f285e10bce2434926890a91bf142432e935311b31d4c3f28684910b15a430885d890ff022404392370a120d0432e868f10fe44743f287530bc2) (ReplayFast.packedGroup 6 0xfcc1cc46cba62614ea35bc4f1028916d60ac8efc87b3124c32d41f38f3e1d3a033c0070206019c79e805b00060fcc02e81f31c6e0fe445b923283e7019c003812d102d019e02d8e7d03e6019c40441f380060fe40f990e887af491c0f541f387e607cc00180070162027c030805f214e456486384730c5a16c48aa41f380060fe41f980b1013e018470690e903e6153c23841f38b6a001c02e88050d921ba4365800307f200ac02f8051207e3ed485187c902da039c08d83d707b207cc35b45b587e602c404f86d11f9611c20f9c1f30db9000e03090df000e16d439588f911ea38ac096880500060dfc0dc8545025a018402f8051215a440c866910504e603248ac817b24bd000e715806100be42b488190cd21de09cc064820d000538ae030805d1f99389e056809f035d36fe14e834506f523e6056809f0a9e06c247ac8f907060fcc03088b711ea241687983fb220523d6057809f0032002c47a82bb0be60f3247cc383243206e2475c09f0016024a395c72b00c2415a1edc54907b51cae03080070d7a056477f46bd813e49521f1c7eb0cfd001e00383e307e623aa1f1c3e30d7a018402d8e8505d73a0c1fa8e88800f1af41f1806100b6001c742805b1d06016c175854f1cad0bae1fa8904800f1af4030805b1d0a0fcc35e83e30e560bac28a81950aa20f6c0b8805d00b638fc70b80bf000d0f6e058809f07b611ca395c01500161524288810f00b6389c715400780f60f8c35e82eb097a413421c872b00b601446df8e2f1b823a0c7e383f51d121a842ed88fb000e3a3431488f90d0a4c6c311504d80b6005400584c7021e38ba395c6bd00be016c73746bd80c2017c35e872b21593f2e2a486a08e571cac35e80611eda48a475e4fc7802a002c259810e8e571cac1fd86bd07e6018402e8fcd220622dc82b812f015e027c0308809041a082c86690890c5e4d6a7e2c24d011d22de2a788ea8e570f8c35e806121e51c363f586848d7b22dc03483f907ee0bac1f1805d0d7a1c347e246bd87ee0f8c35e83f707c61cac2a788b7025e4142395c8b707ee0f8c02e872b1f8704bc7e4472b8e56414245bc2eb07c60fdc35e8807897a208235ec05d1f910f8e17583f30162027c02e801900160f8c1e584b50d7a0fe478e8f71097a11c42a78821025e3d2a35ec05b07e6006400583cb096a38ba22dc6bd08b5146e28d86e687c701841f18f6c83ef06ec0fb47978436444a28dc7970a351cae056809f0361000621c805102f612f440380c7041a09cc36e872b0d920004035470d897a212a368c0b1013e23d4239400382f2000a1edc00b05de1fe20fcc273037609343b6808f07b61b6438681f8872f05b40d442eb916e016c1cb82eb0a863a2a175c2eb072e1b441f98fc307ea016c74184b507313f0e1cb890580b63a22368c3970b6b016c0308e84897f140c9ba4397916e0bac030805d072e0fec1fb8ebd098e16d48808fcb0a8a415409788351042199c33f87e30f0212fc241851f104516d6030854322090e5e17588b7072e206a1f1c4b51d790e6600c800b07950e5e00a800b072e12d4087439780c201741cb83f921e23f0c2a28904872f0e5c87a8fc50a8a04bc82643978a86153c7e3812f209d0bbe2f886a085d716d41f980b1013e1b441fc8f711ee6150c23840078b2e09f48ef875f07c6001c1cc839723d60bbc17591a78cfe434e35d87e2a097155c2ef857a9fc315842c64f69a3ae39ba75ec0150016043a74ac5550af116d60308f6c8b6316d432785b09c8300a48e54e0da1b6382e1fb90de9c1338247f081551da138260ac814d1d792416097904a91eb006400585ef079920ee33b883a8137026c20a48b787e614e426a48af8162006442b48ab872a1052454c50f0d41221e43a8e1d1c12053c70d487590ea38340aa8e4090eb05640a68e0a90af17a4211482789621a8240bc05b1cf91b4602d8e2e8a731b4440b882710ea045429c84c91ed114e641386d110ea045442b812d025e14e4229806100b6133c20783af110e22a4926887c915311f424f87170f362292443d24d110d2296283853490eb215c3688827025a04bc40b853908a6018402d88b711ea132420788e5075e141c29a91a70945209e42b8817015a49d404f86d1036e14e4229806100b6209c43a88a50262132420788a9075e434c337847d1d2a127a43ac05d1f31209e0569275013e1b440db805d104e3e6242bc83f015a49d404f86d1036e016c42b811521a6395a42bc0ad24ea027c0db919324ea1b44413d24d10e9205e0569275013e1b440db853900c2017c02e933d0ce2209c8c990d3107e045443a88170b6616d432b86a9063520fe02e805b1c7d209e030805d07f23f340979056902f02b404f81b700c2209c40b884b10ae21441ee9056902f02b404f81b700d2464c0d290d3120a018402d8816904f018402d883f115622bc034881787ba3a12368c53926ce19c493a80ad013e209c0db86d11076205c02f924d115a068c8115367a4ea14e4229806100b6209c40b88190992103c410881f075e11f4283849b0e2e1e6c0d18534a6cb17bc2c54f69a49a21da713c0611c4e0fe41fd8f689c4f018402d8e2907ea389a79ec05d00b63cf29a9c47d26f14d3e2f18248a67b018402d9105253b0fe47455275864221ea929c5f30d411b464138455106507d636886c903ea)))) (q (q (ReplayFast.packedGroup 6 0x1a823ccd1fd0a2e1e62a20c44908964f42a1fc55b0bf216faa1ec05b00c2027c0588475081d50ee0428087067550e6052852aa86f0b4c16a8026a3170cec19c80870ca6462aa1ac0b7014a0ae29d9d3b3284950ce1ad8386a8631a343458d98a56b1fbc95a542f853e2dbaa16c2810469462e1ad918b06760a343564b9d8cce19a45ce542b8a5611443565429816e14aaa13c3372306196aa12c35b0d5d508e16985670cb534ce69985e10bba2c325a0cb410bc217745a154219a6a1784587541f8bba1784597541d8b6616bca0dc44f07d5506616683630671505e1668363066d50563a9874906f549ae2fb8624968336ec2f28b408d7b19dc35e4d33a4d634caa09c1a104914f8e3c58785230149ae2f28b0a9b631e143c54b3fa4d64f8a599cb3f0bca178c5994b3f9b62179c59f52d98a124b62a08c297205948ce9198162a81f120c270540d8cf6502e2b6865aa81314242828d88a80f0cf419c828b046950161d784b8a80717bc44953e78bbe4f9aa00c5091a454ffe2848d1aa7fb142462e53fb8a1e1224026804909714fe62f78630a7ef177c67d4b1189062c42957c5f1255d350628285091a811afe35f867ea64b177c99289109227179c3a949078766244c48387aca7eb051419e53f388fe4fc623e8d6ca7df19b48c853ed876632ca9e1d3c308494fae0ed912ca7d30d143fb53e78bc22b8a9f2c4670c6d4f8e1ad9100a7c318dc2d8856d238d4f6e1ee93daa7bf04fc1b391cd09ed4f6e9ed867ea7bb1d143f153db8fd61edc2cc53d98aaa199489653d78fca46fa901d2030c7113ce279865aa69b19849a653d58efe1bdc09953d3833e47e29e8c6710d554f3e02280989eef0ea47bb53c98bbe4f229e1c0b7014a4f0a9e6c4670c614f2e69385e716154f262f08b06a78f11ec24e53c58ca213da9e1c2b5276d4f06285850919f14efe0228094a77b068c3f953bb84120dca9dcc5f706961ac29dbc43f089618d29dac491028213da9d9c65322e54ec621f8422a75f022c13653ad86c619e435753ab8746111c2115101a2021aba9d4c47f08fa35929d3c68b0aae177c9d2d1610af53c7e34585570bbe3c7a9d1c6730b6d4e860d1819f13a14b5628b824883f34b5429a40c1818207e29cfc34d23e54e7600188ca8d03199c340539b850208ea9ccc1f306f54e5e2f188d8a403480433f52978bbe4a5a9cac3ab08514e3e1b1938ea727481431a53918d16156c33291a6a71f19e4359538b88960a349c5538d8cee16da94ac13d25294e2e11d802508514a9e33292a71115061e18a818701ee0512935c35b24d54e262b09380a70f068c0b3538580b21db29c1c0e105794e0633985aca6ff456c32d537d8ce249929bdd153081d4de62ef8c888d070424341537598624cac616447988f21a129b8c3dd0b314dbe1d99178a6d715544805369834647ce8f9911ca6cf05fc05c535b8bc63f5a99ec74106594bae975857aa63317746da531383422612980c28d0c6d4b660d18162a56f199c94d52b3851a18ca942c1cb051208ea935c6b10d5e19dc7155263880216c292fc6710d5d49560d18ca4a49b36ec2f18db2a467197495b42a180fe0a823b3c38f0ecd47ae1a0936e8b4b113c2d246df81921b7a45bc453116d1b461a186d080a317b402849138bbe244a827c1cd209d0f6e21583da8d6f062c35b41818302048a7f9c0f71fe5222e2ee888aa3bf0a4498c51d78a0e4bf28e5c5ef25651f1e05e87c6a37b17ac96c519383164a128c1c5cb230544be144912ea2fb10942118489073a12e28acc0a3014a08d40128422a2ab11347df51018ca60cda87ac29507111b0e3619122a1e71a242d785ad051e0c042268fbf0b1e43c60e181fea1db0d747f450a38f9a1892844c1db0bce4bfa837c28304091c460ed85e704264bfc3d38710a09f0bf4101504d8386080a7e3c6570b653f162b185eb0b193bf6313931b0d093aae16383389c6f035404b4e2b88960a342e6861a9c1b0d0c9804905a1ca43b42dd90b891f323e448285e31a4d241669988f98bba177c69448f591ea140c4d248f58a0a26ca45bc3f9120920fe33d85610b59205e06c82bc900f0cf412a9174900b0ecc52547c9922a1892395c1c503d51ba624484f68db3062c97a46d18a0a46f235ec65b074216d62b68026882b0e6c91843db871e10521ccc1cb22f906ee935836c81870ad42f882bc80a308ac133400780f201dc052801307d5000e0038051000606ec1f983f900ba02c404f84711f9d001e0288003000e0fcc06181bb07ee15242a7805d0d420f6c3688f9302b23aaa0ddc051107d030e028883f0006014402e83f91f9d014600180c307ee0fe402881bb21ed0bae29e86a0837723e400380c300060fdc02890510d7a16d2061c003000e030c095805100b60bac22983988187000c1f980c303761352061c0510006016c17588210a8612f474540678a0611fc24d405180a2001c0618067025a0e6602d8e8911f2395a0ddc8070a71030e003812b00cf000c1f9801900160f348aa867720dd014600380510256206a028c05100060fe402d86bd1c2d014600183f9000e019c018839900a2464c2a2805b253a12f4468405189620fcc00c800b0db206e41c186a110360f3406183f900be016c02885891cde39dc0dd8e628db30fe48c941bb837609cc1048fc503f21b6408992628733) (ReplayFast.packedGroup 6 0xd34179557d8bbe1e9c3de92ff2af752ac0eb821904cd55e62f882af0c6555de08a8fa8aaeb196c25482e4aae719ec8495571853e3ec295cc5ed257155be18e8ffcaadb17bcab5c3c1112555a62d494fca5b30d1c96c44358a2a10d2a90c5e92a4153962ef94e4a957177ca554d418a1635029c5c5cd271524462ef891083c317cc0f0418181de0602998c025266107d602b81f481830164060487f8d1621fa9a7c65f269d17f604085fc8ddb015437647d9843a1f62879c67321e500be1fd802f00d9559e01f91b29227197c48953498cbe4d22153c2ad054e02e2361c6c30939550e2869542aacb012c8bb810eaac716c42d7856b07d555860cf919eaabf19c4355829324bd557601e8074aab719dc30c86aca6374c6c33f5559853e44f2aabd2890d61555676c86090e6a47843195553a9761cd2aa8c2cb05c1553e0d69546aa9b0d1414e8376a587183496152d3a5a64bf28cfc50508fe042424e919f0da1552e1c29549850e4ce2aa3c36106be02e2aa2c1ad0711550e28f8550aa83068c2848534aa7f34d42ee8d36aa7b09b413582a7047554ee0208076aa73174c89785b6aa6f546415c5535810a022427d5533869a0dcaa98c565077e162a787cf0f18b538d6098812b1c6954be32b864f0629169e2d3865aaa5b19ec2d941e18ace07842c6552b8ace547aa94c26b04da0aa411d5527858a4c2a920c21b049d3c3e2818c569c4b3c3c72892411c49549611f8372aa470efc24584b8aa4318042e9551f8bde1632a85c0892a1554760c88338aa37027405482b4aa2702dca89551985020a1c2e95517850208caa46c0a129195456026858aa3ab02cc8ea5513814a0ad2a88c1c50471543e16382e0aa1b06240a5550b873a009aa84c0b7046543ee157826c886b10d487d5507851608eaa82c3a90841442618b91090625511e1a29446aa070a3c10055018ac617bc8de85d7038a53da9a2c50726894fc6a3284faa53b535c9f88d48a0eb0b4432d50658f6216fa73ac39b05a1397e73a8e5f20ea419207dc0fb0cb5442e882929d221553de2eb860704650b4616482cb004d0b3e16782d0a723011c3fc50cb8cba4e4273ad4f71ce90b46168802688e3110c23850a9a1963a0410690a8a9ff38fc25e8e849083000c42054fd85220802a7dc2e705ca0b1419154f9911e0b9416480269ac7126c033847d1ac553de10782091ccd53d61a6833f23e553ce73e90c7041a429a84bc1e704d939d684b90751ce90d6623e8c1481e703cc07a865a86af0d5c1ac54f1891e108aa77c47f0a0651d2a6ed4dd0f4953b66238b5b022a25e25b5cb6b1312045463d54eb8c521aaaa74c39b07d9539e232846d262153962ab85bca9c70d6c19b54e188fe11f46b54a7d88fa29f2a6fc65f272d537624186baa6e317e49b85475a8ea1f7a3b2c7650ed546668cc84e2a3a3474499554db86ca183c35654d98a461ac2588c47f1621535e23f84831a7d53562fc82408d03197434054d3a30e0e2a2dac56b0b695036a068026a9a319a49f554cf8a2a1ac2a66c1d72991532e02683cd004a07aa9f5c5570bbe4faaa64c70d0af5531e02684b8a98b04547c754c38bbe4ca2a60c6670cd22e6aa5cc483297152fe38f8748a97b0a7435f54bb8c123b6431991e10c614e9e3c387c0a6c7075c895470d8f561c32122d3510d0909062f3865f04821d4c3ef93a70f9a1ec4312823f2955090612087cd0f4e1ef49b18245295544ae342912b26c54bae3d3871726c64bac24e54b98cde045428b8db0a96f0c8c8b454b5876632d26d8cdb109c51f262ef829f0f924d8a8c6c7af0f4e1d443e68373231a1892a59d25f294214aaa58c7a12655245634c81db26c6245412054af8aaa1bbaa2ac675063e1a22975c10323e1092e0eb82de8483155c312824104964baca554b35853a0d14a2a4b33966617742f085df166952b601c8766a957155c2df5343a686501aa54c68b22c2244288ac345053a4454a4783729b2f1a343458d96a4d70d2c3e6926b23391c460f88710a6db1f742ab936ca94f0a7c81a54a58ab619b42fc94a383e2166aa50d19d08a2497a6d8cdb10981527e224852aa9370d948ce828d25611286a4d84a08f171e2c3e0549d809a4f2e1d083cc9673155459c53c9a7924f2a9f1c48327c5526e3bd87ab12215266a4a840ea7c7145c9f191fca92f18e48b8840ea92b0e9c1f854938cbe4e9aa48c2911fcd4fa634585e127d1236632e88d8a91f1b043a652a18cce4a82a46c0b508e1522e14b910ca1e7158487954898bee14549e85487816e0a34a424efd853e3bf2a42c52b0d61520e33b86aca31b17dc8c65481853a0a6451d547f869651f610c92b0a6374c6c313547b85323bf2a3cc29d0fa151de18f91b8a8eb1e1c2715473834a09223c5c78b0ef2019aa38c51528df0d2c92f51818906145c8c0546d853a1892a35c3af26990f161e2858e8f971d143e55467853a519aa34c1c30b65519e14c8a40a3170d6c8c554658892108aa31c60d08c618c2a30c1c52859517e35a8755077151762b0858ea8b7145435754598bde3f82a2bc5ef0b2551560d2837aa8a733fc2f08afe8f8311fc3e05451802200941e553098ac24c2298fd31f0cfd513e346868b1a89513686991bea8970a6412754498a0e140c6c45447852e0dca40cc003103151162808d488f3314043cc54438b12)) (q (ReplayFast.packedGroup 6 0x180ca508630a7f317bc9fc94a18eae18caa13d0a71f720bb486b531f8ab617e498f52a386424a8a9cac18502fe4eca951c35b2942497c951919c866b0cd48c99426a547552ca195241869a47da912c347227947de347833f227947be347959e839b0a3c8e481ff039a0b7a8c7c1db209543ce1478fe6a0db03cc0134fe58d1a56827efc35b07093f6e0eb91689f030d04920486b90d60dca7b4c65b0b6e0c268e183089e8753344474f378bee188a799c68f1e5f0d0c7eb4f2d8c2216b2795c01124490c26147830903fd3c9e02180988e1b076c386904a9e47471c3f38f1b85920b7a78ac2b71d9f17cc0f38fe09d7717cc2c64eb7a33a43cc9e84eb1867e54ca74dc6090bde55543184e9388a2552271cc18b2a3938c633b86110b5d38b60f8958c9c5338a47b48e629c5338a4106820b20fd38a6836820f213d38961e884c50799388e0298e22962b27e414f8b149c47015402c8e389c4308247374757a7a247848ce44178a1a05121c7c38f082e1d5c1dc4e1ba2f211f48c744f389e60cf235bc5ed04560cec19b865701fa1adc2eb44158ad254821cbce1b072e105270fc0f101ea13da300c6012519386e0ac84149c3305640a68eb09b8b186c22886ae9b870a3411d4dbd8cda07c4abf4db188820fba46ed113069a47ba3c8d083218e08248534705aa8e1aba381c6610a161d4a375c6eb02aa053476746eb9d7605647ef451d8a3a3a6a28dc51b1d251b36795814f1e8114767a1814f1e59146e791814f1e6d1056765814d1d6d0e5e0aa8fda86af05640aa8fe484df237405c41a9841a3b8a08ec20504020c1c8e1411b803e0f32074c1d1046502fe2248fea80d709bc1ab8397096a14740a781590a5a131c2a18f3302b23fcc035817102da3c6a035c15900d60fcc20a81591ee610e47b6406b9fe60fcc20a806b1e3a3dcc25e8f6c80d73fcc1a5836f1e3a00a402980bf00f604bc0d489c70e0a1c0c36686eb0dba01ac08d811d03de03a4334867f26ae0bca137c357072e0fcc25a8415017e56fc28e814f02b20dbc2968e291c363fcc0c48e1902da150c7168439097a09bc71281a90e0a1c0c37587910236146407284d7028909be1f984151c52150c716843900b201ec296837d1f96388c28d826f04e209cc13b8e211c3e38c419981cb0b8a08ea465c1d122fd14761cb83f306ae144446584a7096a36c495186a10a3a02dc05a843f09ea49dc0a28021001e008cae280fd079a0cdc2f982349b63053c0ac8f32919706542888357072e0fcc221851d07111c1e0b78f80872f12d41cb451da492038423943fd85ba09921f0c3fd08290e561ca843307c101b6014806c872f144435083570a861314adf8397131e176c0ac815f02c2053c28e89091fae1b7e334866716e5160e05080b508e50e5e2638cb686af05640a795bf011606542888551098a131c25384b5072e1a8436f899f11960654aa1852306ae160a36fd5bf032a14442a89155096a131c1cb89b1029e05647938ff31c5e04bc78c83f91e290e5e28886a1032a144425a84a7098a15448aa8159029e56fc04583972a8614942918583028a00541ab45839c4a065c8aa81951e5a3cc470d95c10fc23c34010802301f257141ae8679060a196c9ca8e991e46160c2b98f2f04f6165436f46cf801e47da28ecdbd1b8a04bc7f98dc2872f206428a815902c2053c05f808b032a0dbc296954306ae386c7938029132201b44c986670d9e120c6d88707072d0d5e29185252a86051c0a2835b0a3a008416a83372b8a0214a168356ab8b008c00785eb07993c9e7968f3107f2386a195c2c3065538967128ff31e4d14760c580850be657141e6801900461472ae2c18b010a002c007851d828a1474153835781c60d5c1c455c38316050a786c18f024d38d67868e351c455706782812f1c3538960ca8e24ab7f010426280769d6701fc03e8eb2ab7b26c4addcd0f022a2e3a8fbc023079904660b691f70231435685082ed21a949b606d926c8513072c14481feab7343c401f95b78146454aadac0d905060af2223c0d7036d01d609381250142003c03a43a3888e0e8c1f84533834606844bf443d887a10c429955978bd6565aad9c05500ae0bdaad8c5f104cd56be286851f09ed56b61488204a40f0d5c958920707094b9628b92e4ab5714241244e9f88ce3a7aad4c5e30cbe4d2c31e863b2749569e32a84f709f60eaca3253b7889210823b9c7730b3118169db86050ba1569620f84f4ab470c748dc55a18a0a567e1a18752ab3b0c74930557b8aae1eac3dd957b0af5566e026950a8e7f1cfc271546f8ea609243a4851528de0dd29b6c65f26d91b2e34781a106861b2aaccc5dd14d91b8602986e0a067470c1014839810e020c1328838a00b543c8bf500388660e541ef4237846e08cc0e985d09efb400c7be84bd20093c36098812f1e1940be819902f097a3e32acbc5630ba556563018632a083180c2e946e98a1e1ba2037c0c700dd3e5e28a85349e9315a495c4e5580ba39547cb8f49025e3c6a7cbc12d02623e5a73dcfb7208239eaac9c5cd08452286347868b1141564609e91fc81d703ac073849cab1f02c405785c30c35563616182f2a1ef0fdc87b558b87824d92ac4c06100be428425e90a4ab0f04b40958e56ab0b142c7eb558385821aea7c4c19f1f11560602e8f1ca6a34d4433f557f8586) (q (ReplayFast.packedGroup 6 0x142c08486c2a7f712249fd92229c831794a25405380f6014c05e8e40acd7177c2f38ae6acd314a4b3484f909ea062432886b2a71f4e3cb34c69f2c054e3e27c84f524ee194432a9425271e1acc98185d8accf184494685d90bda44baaf0c679221114fe29f95e104d932f632f8661197959962b4856d04753e76268846709a53a9e0f394fa879f012c1e74ea39f3a3a8c753566383e2045417b54138a12504ab05c315062e0a3cb055661a0423e940978e66acbf0c7c930565d86864b42b2dc32105be194c34446f9827a0d0c0cf834d0da21be41955659895a1a82b04c5eb0cb2122c246913b2c1212bc1724dc9822a3722b2bc13d065559563c787470fee1e6c0ad853489570d7425556539d261aba8d4d1a905e559461ad8e932849593e2f59608ac9b1a3c16186eeac9701540298136ac9347e451754b5a96a3402361c47d0d85591e31586a0ac8b1554335864cac8719dc29186170d553a4e1c383851d261ab2324c66b0c921672b20c349068e2b82b1fc34906862b5a73ac0611ce93eae0a18149031613d2402c80514cd3e760458ea31f3a09347d5563d805200cc01a8e60ac770e9c1f55639802200840875637851e4912925c0a3249520164028a5e812f034404b514d8c0643b280ec6770d5d404e8a686ae9d8b404c7628247203958d621f8420819309ec10580c891d3020447441b5813a029c0da5633843650fab18c7db0c8615e2243ce2d090e528aa06c2c52a4e5032b17c5f11151585e96681e72c294ba60f394f8a45f03c40a2417f81e205fc0a25113874e0fb280fc1e70d3e585c80bd2e905c9392e91786888d8f1244247913a86ef0d3488986c706ed39267248e4b1c9e082c80f4e4b841e08247254e49a02e39241069012ac5b008400781eaac5700fc03b536da59a163a859c5ed045609aa848c4170d41423e0f492dea10b177c9b64e8da16642441058e8c8a5f421480d908f0a5e4232842d0852c56082c811852f216158ae72b852f1d15421684290aeac53180c3565627869a067c8f956258be20abc31c51fb8cfe47ec10952d38cde4b4a48bc9170b1d588e321912c878b15841e25621833e3ca2b0fc68502661bd43f6561d8b4e0c5aaa6c0691cf912ae162959d063a568c1c283870626012425550738a1641caa47c29d2a9a523c312507382124b42774d0731de23b7411f8ee8a93f062ca4f561b81660802b0cc5f108e5585e1df83c7096e53e2a1fc5dd287d58562f98590ac2717b42e854ef821a4fec96f503783ca04341725025833e0a7481890370b764092a24c50b0a123542a22d449288a354299dc68d0cc253ba85bc6570c9e0c4a38ec5e50bf2156c38e507f85264cea839d073216e091c83f5073849a090c8395611850e18b415d560f8aa21342b06c4e902894c3616b930cabf30a04afc560ba3860802893c42d07ea449ab04c5630b21581e2f6826ca3db03848f647618886150c29545ab81fa03fc2d185ab0cb5047e08f87612005169e2d085a6ac0b1a942e5865aac071aac32785d080df083403751ed850e47b2b00c3f5247d57fe19f88dcabfb074411d55fb8a2212e2afcc2550571032606486e0abef113c1f855f5831a04a207dc0f901f557ce02d80d90171100e1d38402a61b0e8498640f781ee1f82af8c28d089617347158423084a009427582ef046957be05c92c324ca110c31a55eb8d1657aaaf6c049021d21264d48d1319f6317cab08bfa872f0e5c4244ea39d46091c11f8ea89d473a8c1218f9eabd71a343478c24abd3148c93255e7809a0f4209fc13f1d55420e84190a7041639f22a6c33d03120cda2a3c54d0a8d06a677881a91c2d57960c584e9028d578e9368e28abc3035423855dfabbe06840cf8a40abbf24b40d18922abbb3d84717820d1ea9557607e8142aa33036caae46078bd254643038632abb70c846225399834a4e6429a55d987f20fd474154a189ce02fa29cc5e91c86180ca5093d10c6214542a1853899fb142c67e50658bde1584304867720ca16b2aebc65d227942d610d90b4a6c311fc084849ca32f44748cb911291af17bc97c48cf91b63c4428588ce90bb176c42e9360913f1a34347889e91a7235c28088d2abab0c741ae8314aba73c449bb55d18106021c90b53218152029c1b68734a43f02a404e80c30d413d3e12382431e9d4196055801f0c1218c423383ea9fdf17b442e4f1f8cbe3c7a7ecc089010e3fba79ac6530cae16b238ecf810436419438e4f218bca4c82764c72922253b0e79d8ec902aa3f6241ec83d1e4139767618fd302aa3cd270ac0ab014e3c44263852a91d310cc4744e138a120d0c34781a3282938260aa8ec48a3b382428e4e0f9c263974707823f1c29397612182471cb93f1e05480a700e60db2738c6531f8d0f3e25a83ce9cb7021c042921e9c27384c72d824d1ce13cb633b85691e59573e712840ea81719dca0555cd8a1231aaae5c5050a16301aae4c5050a123082ae3c5090a0a3202ae2c087011248da028c22b00a2570613580d30129361628485051b0956fe34585dd1fad567e32e87d0ab1b0d242848752aaab178c312554ba2e20e2a422c84500e54c9e2f19326890f1b143dc4009890e00223adc75b0ea900be064802eaa93178c68454a98bbe52a2a99c46b0c71548610d832caa3b17b42b485d2a99b08ac11881eaa94719b4a5154a18bd2) (ReplayFast.packedGroup 6 0x4d0433d80db013a45c420581c303ae016c16e831d1d2204ec07f84c5222e12e432d85a72612143c2a985690c6e23e41d491fb1a4234dc68692a11a2d0ea641f8a6e81ff00fc8a980db00b645c4adc809d014602949a0816b05fa3a440e183a90142075c2d58a6f107e03fc013848f028920fe33d865b0b4e4c242a9863714ce5a9ca6443a9838619ec41f83a92a4d20fe013842301fe15a432d45ab9d2256e40b5831d05ba0bf48ed803f22a6028c9a080db0142027401d917123ca070c031805b0b5620fa8fdd1fb2ae2319a8fdd5712992317a41fc67b03ae07b4268883f25624e1490891fb18ce26c414f819f1f194e1631b8801270a17c419a5211935e34046328109033e3c1a41fc4d12422051c28f883ea3f755c48fd45ab87ce16ac013483f8cf616b441f9665241e1e5493b52118b4e03fc0a14e91ab7205ac18e82dd05fa476c01f915301464d0433d809d007645c48f281c303ae07b4031805b1d5648442d485a7222e5574013848f1d21557601f915301464d0490885a9013a070c02d91712b7205ac17e85a7222e0b7401d91e523b63aac18e867b03ae07b4031955d1d233a443574f1d9d5a3e140aa8f1ca70b200434f85509d23134429e86a11e5a1cd42ed95eb11ea4e14b5c8e911a055ae6b5c91fb98b2199c8fd56b9aae24cba9c2ce9114bd4cbe88d8d011e16561247ac97b11ea26c44d183470d01484602d803f22a6027405193412b7205ac17e82dd20ea19ec90850758caa5ae27e8c02301fe41d20b5c16b0b4756e4162803f22a6028c9a0809d00b6168c2da80f105c1168e01f91532b72028c9a0867b013a070c02d865b05c203fc997416bab7200fc8a980a3268219ec04e81c300b605ac2d082c50b4e445c17082cf81e6043a0b5c2cf2b7200fc8a980a32682102c41f920f047a00fc8a980db017600ec8b891e51f923f3c7d88ead1f323e147e88fcd006a05ac218827727090b3eadc803f22a6028c9a0867b013a070c02d85a307ce0b3c83682e0addf142c68056ed9556281c14e8a4888bb10c430f845cab6f56dc10056eb81de01c40914305860a56e2b74c67b107e15841d3906cadcf417c82b859720455b96257915aa63f199498f54ff816a10827eec46d0c693e461ee851c8e0f314c0d18ce08ae306fc13c8220845353fc74541758bda15c411485d282e705d40b9816d02f23f720bac70702d605d47c847078e0e3dd2b71c54308dd485e1159216a7eb4fd42a84053825a014ab70c5091a41564e2259592ac030504aaec49102014a46b00929124f50cc60c483312ab911de05080b508ed4a968df92a5287d5b7e0b8817b1f31015e02a80571f5141b602d803d20d95b76328864f09ee1a7c2e956db8a16340a96cc349158d48269a98d7ea0071224248810e9e9f3d3c74e48ab915648248014e9392120d7418e8e92a5af4b6428492d6adb3194c32b85aeadaf34ac2f38b0eadab19e4b69c51f0d5d5b46b1d85b688531954244848b05f210a28d4d1a906e95b3e2f188fcad9b068c09e8736ad97197c2f191eead935accb63d35d1b7952a632f94a88e6f0d3439b96b2a6b31454aa046d183421b449ac86fca51b1844946411b801a046ab62c55b29455b0eab3826cad83060c80956bf869a5aea141c201268e0a0c13256bd8a0a321ab5dc50b027a11fc39fc73f06554ef628493bcad7304042da56b78a1230cab5ac2bd04c95ace1a6832aad633d2cb57d5871f314626aae918902855ab60d195aaab9b142cae656ab99fe177468056a984ca4d1c71456a794ce178c53656a593a2177c4ea5379a6f23232b4fd69f13be177c4f456a38d5e5a860c49012ad3f178c2ee89dcad3b26a42f189aead371b3c25c5699ad1232340cf89d4ad2f275c0d1898aa4ab49546d64f259e4a13d2b4ac6530cb257f207cc0f92be95a4e32b86530cb207449428dc30b5d0be630882f8ace33eac27d40fd81fa0522a36c5e528d9599e2b49666ac23037cb3853618a064d8290fc321243d575633c95d49f0317847c052a39cb64a8a710c20f1c4118162f48604907720ec39a54878166521a455c433115558062169600a35709648d555b1807e483a718c0e12c2102f62b48e3080db02f4036558f855e56c2457c8af2b1d41062f49040a1f717c487d52c98a1e4b22b48c40d2a3149462f592508c0317a43004eb380f63acaab3c0d502f94cc600f9330aa53016cab347d58cc21f52060c209018153de2f494f6a9ab17c4a9442418d160902250c5df09414ad632e92b4a7b7199c9ed54bb8d16535241dc83b2975521e1af9486a8f71794a3d53f58a1a4fd29efc52927bd527e1cd83a5097113c6278949ea36701248d9568f808e0e741e6560d831603c4b06568d851e0812b45ced92c6e1cd2b44c1a103462622b43c65f1c2511e623c91c0a8bf0d34b3d54158cbe0a7ca0a44ef8cb21944a1284ef22e5157e2aa855f28bd5a1608a961eaa670acc2f79532ad07179c7eb47898f12448a932c52724c95a06339938920c23f8414890f08e471c8c129567fa3fa0544972567d83e20852822c61f208914fe29f92ae914b0694452567b8586468ab3cc66125a1061e33c9419059a0d8c0c354758a0a04f4a3a531da63a19fa839c66120e559de0849350aceb1554a515673869217943ed5671888a41faaacc3472ab159be1a387daacdb468c3968774a897))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c188880f069a3afc4094005892a02b402f805d00b600540058821224606e43f287ef0e721c5c3a8810f2a1e0d1c285881302860dcc97e814d1c8a5acc7fa80051efd06e689187ef0ea206e41ba8103067e543c40941b9a2461f943f787170ea246d497e400190ca229c030805f00ba016c0dc8f8f20764084728834700024802063d5891f49031606280c7240121de0878f3c90cb21947138ebd1e79219640c80ad013e219426281b690cb206443d88a700be017402d8e79098a23540d28f8f10ca23ec08a84bd112a39ec18886a72125219602e88d5034a3e3c02d8e7900be59844328eaf121619fc3f6879f110212f48e0486585da0d1c8f9481990f6229c02f805d00b6000c9ce8e2710320d1c0cf96611f1e219443b82ed23e52196001805f00ba0c441a58f290d320d14432957324c2079c46281d727b2230a75ac06100be017475a4ebf821e543a75ad0d51f7938ce71983f71f293abe33c90929d23177c975455f80c2017c2b48611271915762ae855e9cbb19e41914e2d86b650ecb28490b8cce19a44404799827a1e6247bc69f0ec522de29386e8907f551cb29483d8bb61d8c9e447fb8ec6108422580b70466174a3e5c6dd1d1243dc88145b38cae194c32c85b329223cd23b4c04d24f91d8e2e885d7051a03a23adc28b2d291b7645b95d91d091b6e3088eb68cf73c343fe925e8b4752942d0c7cb0c4913b61a68e2d26ae46fa205c40b1079117622e8155029e3d1a22ece9d029a3b4a22bd051201a05347b5440d810a4d9a205ce5d02b205347574395a0b63c040ac8f70871b14342888492860f1c947c04277a0ba3c0c0ac8f7283fb4944a66416d890651d201ac03507ea0e34893875b077100c6018962a810301ec0408ebe823f196c07fc4ed0892541202ad0351de2053c8034031807e070c20580310fe256e48a980a326820b6c16e840522e219ec07f8111062a047c907823d0b2a02ec052809d007610341f981fd0a5a168c22b83070bee16b42b584230ff601540b686db218249ec775416d8ec643341ca90ce80ab10c413b845d0ed2015436e816d0b4240f236ed2930dba01f480447fb80aa431413b903f21c64364779816d086e4a2a2d0d0391d961fec81f44578cf6016c2b48456860f03fc08880310386102c01f915301464d0416e95b90cf61fc416d840522e20c5408f920f007608f4052809d07e6016c18385a108af4cc483643078b2a16b42b5842321ce43841ca875d0dae437486492791ded07f601f81c3006256e48a980a326820b6c16e867b013a016c3449331004e042c268411f8cf6027420688932dd24c2434f86a909521a24b074031838600c401f95b6823312f408f40318062568cadc4031907e070c16b91db007e016c018943b25620ce4144915301420464144867b0d59046633d85a10b4e0ea48904031ab7219ec41f91db28b600fc33d883f03860b5c748865b08f6016c8a9809d075200ec18f81fd11ee0c1c018898d18e62f7c64396bd26c204f48cc4031807e19ec41f81c3081645c422b82d71d22196c02d9153013a0ea405080a51216479401d831f03fa23dc26880bb060e00c4ad8889324a2500c2ed81192dda23d614b829f16850466a188ec3033e23d2018c83f23b603fc8f2852d081645c408c83f3047a54140184e91907e479407f811100760c7c08c84530cf607f401f9153013a23dc26880a105ae016c83a9543028d2c5632f86611aad23de41f81c3081645c416b803f00b6445c77c865b2cca3bba22bc83f23b6070c33d95690d590c1e01f88f7241e08f4183867d023220fc0e1840b05ae476c8f280ff02220fcc02d840522e256e48a9803b0cf6027405280bb162a41d41d4865b2a0a445c268852d006300c474e8f6708ae3d747af87fb806a023a22bc3711e9500c6088817300623bec76b8371029a3ad2018c0550062056404787fb208d023e215845723ea023a3fdd03120a609d43fd4b1580b600fc0e1883f23b60b5cadc9153013a028433d890b0b421ab203fc07f00f60204773490b87523a4247bc40b112620fc8f281c303ce478ca0195b50bb6494418382d7007e016cadc915326120274050847b061a448488b95eb265e57ac33e834711ea067c8398ec329022c52183c83f05ae00fc0eb81ed00c6016c18384c52b72454c04e88f72b624c243638f0f121523de01f8307080a56e433d883f23ca131408c845305ae476c07f811103ae079caa191530142027402d814720ea196c23d88f70d5d242e34287e50fd61c5c3898213124628f44858a3a91ef3c3c29e86a11e5a176caf588f72256318a47bc65d130a31b45eb81092cb90c1e41f81c308160b5c01f805b1fa249442b4920f1fde23dc88b865b060e56e27e8c1c3081600fc02d928522e2454c01d809d1dde23dc77cd11709713bbe205869f0f2a224cad84119807e454c06d80bb0142027441f81c32b720c7c01d917105ae476c8f280ff00b6101408c84d1222e169c7f441198cf60ba40e1852d1dde16842d383a9224204647a38ed302aa3f8a08ccf7101ce0462777c67b05d216b42da80e520b63dc408cc12b02b2046477c83711ddd3a467e8814a907f0b8416295b88b57199c99443a98cb60c36248848f004d0c16822902c82d72f2c652834d188503fe07f95b9061a0c14b7582e081ff56e4a2a95b902d60bf401f91530146) (ReplayFast.packedGroup 6 0x3ec624868b19aa032c31d86950cfe1fbc3a883d70bee1aac356834b06e6157e14e8af10bda08ac95c85d509b715bc9db43d78c761a3407d8c490d224c741c6c29f14a103ee00080cb0d1618ec348868d06b650ec07d838d0a3e14942918cd507ae336426d86ad2c5217dc30a8cd701724c740d690f489b703ec1c6851f0d1a032c32986790cee538c5ba8cd32222294420bc1f11bdd0f5e00092a301950e3600080cb254613521aac001254505be2f4959481f7032c1ad925f0d261a340b780fb022632e466c80170212264a0b7c0cb06b6497c26a4113a84a19441ad901d0d6244049d9850d2be213d207dc0cb06b64074358910127661a2c34685110d42171466a95f12591032e3478be0816304546e540afa36e14ea056c677203a1aac1a585f70652192c2df409f8c223ae2030c16f263a4c6c13f843101960d5202ec68d2271016e25e9290800703ec09140018002000c190887b000500662ad9370802f18ec3229350802b11f4b3c400bac320ae2001c843000622cc40d805b015e006446a884122461fb437a801700be134446a80ad013e017400a800b0a1e02540d881451106068408a81331d4205547ba405fa2461fb43cf85172381016e0578841002e006446a8001016202b402f805d00b620d444a811500c2240c29585171c7a3edc7d3820d09a212cc7d783831ca902be47d88210032235400080b1015a027c02e805b002a002c057809503620514478852b2766068444e86d1027a21d40968f74815f005c00c80618a1e134200bc06100be016ca7990830016005c1eb88df00c2044c1e090bf015e027c02f805b057253ca095c4db05c901860898019000202b404f805f00b60c740308e2903ae0b74aee838d082e50f41d7855f025606c47f6455f906a20ac419890b264d0e361e088df28790186000806100b6002c00b838306fa1a841c6840f096a0f04253884711aa02c4056806100be016c00a852f05ca4b7c29586531ce21ab44579670882f002c00b83df85de07aa1c6c0b1013e18bc23a4353868651d20f7c3432d75044e00c84d0818f0b0c0f7835305e50066063801905de119c00092af055e027c0058017012a1e542a5921d257500660638467000202b4030805f00b6006400a800b07be13fc28684170a22043c2a5853d071a157c364840f075e1fec2c395a30226204c1708f3d1ce220b4763880e902702c400c842100020df416b8eab0cb65404331867f0fca1c5c40f94531025207e033917911e1204e799889a8227225441a88fb022a044a3fdc00100be016ca8f90830c9e0df4357455f803200541ef8511071a152c005810f0162143421088eb015a105c27f869f002e07ac17292df0ca6195c41e87fb1142102c433834903b6236448743df818e237c233806100b6006400595ce818f0f7c063887887bf0f7c0008ffd1026075c2af80c7002a002c448889503ce2224262810f10fa543c2858873068656a2409c01500160b9c262810e8abf031c057809f0572157c02f805b29e5157e000831d10f10f7e18e8000818f206c0638515098a0f7c334911d0fca1f8c38b87810a3e157c472936111e1157e08a84c1090611f447343df8a2a23ec9a988ee818f031c46881150002018402f805d00b63ea4114820d04163ec47d0838305ba3e64095958082e30424784411391de02b404f805d002a002c2a8810f082e042404a8e8e818f017426280c702e2044c42c88fa82e30054005854510ed044e88e84c507e6017442c87ed0dea1f9438b852d00c20174472855f0212044c1ef8fb305da204a089c1131f6e05c409943df8a5a005400583df021e3d8a409c0011cf23ad41c08ffe8abf018402f805d00b63e948508e67214a044c09683df88720f7a063c2e900be01744198835104244743f288230abe22b4063455f898a207c000855f0cee509441788a110261774425c3430e05208e41a8833223a1f942a2884b0cba000428f855f2866208c41788a110261774ad0484b80be3b1c416484784be07aa3eac47d0fa92106ab7800090130b1ca7147938a261a82364c05b00c2119c207801900160f4c712449f8a1e4b8a000ce2700b6027c0578809093e0ad402f80011c520b74aee881b02563fb224fc81b093e202405692710d921e4c4208f4b00ba016cb57484185ba00023c9c05f00b61d7e80d8e570416408a364c8a7033e206a24fc6c90be2206c40488a700be016c24f863922821c260cf8fec8d93206c4048001015e02b404f805f00b60af471482dd2bba04ac0d78fec8257017402d812b026238fa28ccfed02b206a224fc81b1012229c056809f00be016c46a81b7034a3fb2240c79f2a8101be38486c900dd0f7e25f85190f261d7c91f83df0902127a404c0150016214408780ad013e06bc4208e4511aa132c404884b10be512c4234e458002229c02e852d0346134418f90c31012211c462c1091e0d21464538841098a1324000805f00ba2024425885110be0c8c8918347058a1fbc3a88375069619e418d44db8cb212e2004c4db0011230e2ee9134910319942ee85f9263921961a585f72905200e6ec88029033075c96f431186964852002c50b22f1000640c8865000a207c262800083730cfcb59400190f6219441a88d51042448c3f6879f0cce229c0d180012a810016432887b106a125443288a700be017400a800b000a)) (q (ReplayFast.packedGroup 6 0x1adc19a4431820e066492f41078d16041c0588061086210e467586770c12045c26644398d16041c67980fb18a2018431d84390a2a147c66f929b0f3a550221cc68b020e33cc0588cbf01f6314406586930c8a4eb45be911d0fca1fac38b8713093a040c21c8ce5058e4b7c97081d715f2522c52c44398206032c348881927b110c605880610862147c2664431887219dc2184439820e1a2c67980fb18a2018467591bf0fda1e7c21c85150a3e550466f44398162066426680610196143435786b10ca2194c27a8e2b066d041e0588107099910c60cc86ae882f000418695a5004d0f5e286851f0caa193c27a85c9022d041e030850d0a3e032c97686a103324ac4062c5c50d6102c6030855f00c20f5c065868b082e02c40628cf30ce210c2062c0b10d16266c07d8c51118e01841eb86930c8e191431d86910d2a4ad433f86f70d8a1f8c24087810cf219dc5be8cc919d604548d18351033e04cc26082f7098604dc1a78107087207c406286e081631a2c672868b13360184244850f07ae12e41d780fb019618ec348864325be075c2bf87ab0fd619fc67984c728ee4f7c21d8cc916fa049c0d980b0882f018428792c101960184244850f07ae12e41e6839d2592147c26a8671082d157ea7780ca8a6f116c32d4481819610c600084890a1e12e47889523078e508ca1b80270cb60504ad343d780c2032ca77806107ae131c065850f27be19c47888489058e196c08580fb0366032c345812308b6266c664843b1b9604545be8363063e54ba1ebc10300c2122407d843109aa56bc09d84810d261a2c348869507ad1206030850f0d42147c97685c303321ac2218c06108624b2222dc00121f910eeb448cde8863147c26a4417858e0e821ebcc5119e6266c0cf92328333032c1b3836301f60664a7681271b9d06660cc80cb06c603ec33e83231c0106660cc80cb06ca0d8c07d83d70c9e19dc33886a5040a33bc5c08cf514ba4ae40f8829f056e37921ebc19901960d8c1a586470c761a541eb8b8119ea297414f83730e961cc417981ed03e202f467743d78332032c163806101f6105c52d83d70c2215a475b8f490cb6339c15b8afb091252d414b83c91bed0f5e52d80cb06c62dfc0cc82c706ce0d2c323863b0d2a33b40f882f323521cbc398899d0df61d2c0d2944707ae2bea20bc98f14961a541a5829f06e61d2c39880cb06c6191c5b891a319510f5e03080cb0d261a542f692dd115204ec0a090911976067c084816286e318447a4419981960d8c1a580fb0d16191c34a8c5116fa33c46648a59053e0dcc3a587312346266a08bc51f0d550186346868b19aa018466b85e90332045c66780fb18921a4c20b874b0f3a0f5c14a863508a610c41a583710a6e4852218c4170e961a3408b8ccf01f6312434a81a306e9105e000868d0d1633540308cd70bd2066445e80cb0c8e18ec3bb87310cfe33648ce955306960d8c5288cd323422dd21ebc68d0d1633540308cd70bd2066408b80fb1892032c34a837306960e36b1492150ca6193c19c84f10ba1018634680fb1892066403093d1071a1a343458cd50abe032a1c6c68d033201848ce834b27a2145408b8ccf01f6312434a837309021d3a030c68d00c2336219dc1a31b7d018631d867f0fde1d4434680fb189222ec45c868f0d221a5419d8cd314a20a7c1b9837b1bf6018417481f120de37ba19dc61d03321a3407d8c490d1633540658f4915e20a7415b8dfa83331a3407d8c490d16335406585f70c22180c6698cd7067633640cc836307190cee346868b082e33520ccc1990d1a1a2c66a860319ae185408b8ccf01f6312406583d7014206140c5833b04562bc415d829d0346376219dc33b01950f5e08b94b283331a343458cd50c06335c2fb925f07ae336208bc68d0d16335408b867119b2066420bc5f70c060f5c66b4199822e194c346868b19aa032c0cc8365045e0cda0ccc0010d1a1a2c66a80cb022e193c95c8af101f631243388cd90cf22dd433b8cd30a5a22ec45c88bd0c761a4421885a10d62149405c80bb03320a7420b83d7263609fc1a885fb2289066600084310d1a22f42d086b10a4a02e405d81170cee0fbc3458cd50c9e334c33c8b750a5a03ec62488bb1172335c2f4904125323f74888933914a207c46f88deb1baa37a46f6843b033209fc22d45a1800210c4346868b19aa032c08b864f25722bc407d8c490ce2336445e863b0d2a0d2c1b384170172335c23685e90d7e18d2218c68d0d16335406581170c9e4ae457880fb189219c466c80a50a461ac41a5841719ae0ad430244178c761a54a5e41178d1a1a2c66a80cb082e045c2919258882f0d9413ec6150d59045e34686c919b209f408b438d96ea29443488643053e1684a51427d8d1a1a2c66a861119a621ec18f8b7514a256b420b411780021a343688cd70d92336445e93d1233a149405c80bb0d1a032c1b18b750696330407d8c49071a1a3407d8c49117622e434586470c761a4434a83730e961d3439886c105ea0bcc3128627022e09f421886e714a21f140f885fe8da3000434680fb18921a2c66a88bd0196191c31d86950c0617a4b14955314a20d2c1b1836719a62dd405c81f11fba0bcc14a925a8d93000434680fb18921a2c66a88bd019618ec34a86c919ae180c2f4962906960d9c05c8fdd0d7f0a5435f46c98d1a) (q (ReplayFast.packedGroup 6 0xa7c40cc347033e0dea409c3232a1d203e28b87888ff7068c3e2d2e5256e1e723e0c5e319691e561a3834915b11e1e030966f1889017602e8ca6875714240d1946e80bb01741d5850d099d1d3667582ef21122be21d5c05d0756134c3a684cf0ce2499428f86af1db21db40c48143092246223b6c51f2b5e53c427c474d800232bc5f083ab0bd2390caa9874d05de1c123a6c50b068632f403082ef15da1f6c3d08cb12112201474a4729851658a2382c5e715d91b9e30192150d561944327867909ee4c0c82046e18bbe32ca368d2c7022d1b26301851f022e0f5c90a86510cf2410498195ae8c87076c72044138aaa19ac8e843ab899e0eac2698be100ba104c6534439a4ee13e2209c50b0ce2147c357834b121232a44c7841316e20424b3692fc875732d41d5850b194d0eae6538c4517c232bc02e83ab0a3e145465e80610bc6190c3a9879b087232b21d5cc4517c2134c65793d10bee32f432180610bc61d4c3e683aa8197178c06546bfad660d340a983748c870cfc6224627800219dcb2187048c0b0b14b1d4601868e1c0a2afc5550abd17fe2aa82c30cda07c476f94891f0517ee00093212aa5168666e96cd16f5157e161866d24425aca29fc1c52081140e3298657059258a48bf904089c7156c480423b8476370c14586ac89c3179c2ef8af889b7140c9b0810925e5130e2b4953889574b6c195415785820b7a0a8c51702ae12fc8d8877502a24e9a0abc1572caa1f02183c307209512065ba83b5869a4ef210ec679095502c614f8a5480bb02c493a80b100ba32f46558be1194e32bc622847f0a060ed465985df043a515424044a1a112076c14b8307860e1eba240cc4517c219c45b8848119621824b4596d90b621134b1d421d8002177c2ab833f0a0611fc45a806127a2497c76c937d0bee32c42408b7106d64b2ca4982190436075c10e8aec89030cfc218c2c310fd0ed633886032c524f440c8819705160db40008671116a180c2f493d12c5206440cb828b046e0c2429580a52bde4cd4b2f4309800257a494c9392846f0a2c11b80fb119508762f8920504cd065e92784db208102c602e8cbd00c232ac65b8be1194e32bc281847f032e311420980b10c123b6439a821d21da14541a58cb316e2155c33492670aae018435d87a50f6a1cec1da904b0b76075c194834115da17c4157853e8163104c23f8caf196e32c42aa8665061232cc1da85f721da02c45b84413916a0b0c0838b70876b01843da86bb0f7e1e94a55904b0432086c0eb958f15d90c2665b8cb10cca32bc2aa847f229a2dc4b2693d6832f32ac2818caf17c232dc19f8197043a32cc2ef80cb8196199c654421d8e6a182433b8569043a18020cbccb7067e140c6578cb10cca065c65985df0195065e0308cb7195e11fc658830916e222d430185e902de065c31843098cca1554161944c843b450c07d8f68833b00042f486030c6205bc72196030ba247843279628832f000433c8fe923c21aaa02eccbd00ba23e41848cab17c232cc6538caf0a0611fc2188c45087612020b2c47f0a06042425083b5027a155c25f919f0ef61dd43bf819d032e1eac3dd87870e521c042bd84e509c605940ed84130a2a1db410e80ac89030184a4981d706420b9c08192d088770d0c5f04431997a10c221cc8a5131d10c6653833f00c211fc28192d10212263a1d5c3ab0c490c2602e88f9197a32ac65b8be11966329c1848cae87570a7c525430980c2140c23f88d90aae22d419f8c45020e2dc4334964d259d041e00086791d2502c616190ca80bb017465e8cab17c232d46538caf0a060c2202ec05d1e5a02f48a1966680bb017423d8cbd00c232ac65b8be1196a329c6578cb10cca140c2f18555016201840838fd681f71944a8280ff24b1017607d805d09fe32f45f08cb5195e0c26525887b2bb60c242f18061053e44f41a6831f16e10c2619f95da81f7017434f80fb0cee15a4308928d0d5a06668a18f6881f7017427f8cbd00c232ac65b8be1196a329c6578cb108fe19942f1855501633f5c33284ff067e31148df93510fca040cb2695a316e1017665e8061016210448a180fb0ce2510421083ab0cb60b040cc8cab17c232d46538caf196211fc28185e30aaa4dcc576834100ba311435085c327a243b428a8b7127de138202ed479291201720ccc6710cb618449d18309233903ee0589143195632dc5f08cb5194e32bc2f180fb0cca3cb465840fb81f6041e1a0937315d903ee28180cb80c23f5a058ccbd016222149b98cab17c232d46538aed195e32c42f285030682032c65785e5197a01843ee87ab21122012065c06100ce1dec3bc87ab1d2a2fac57b83410fb502c605880cb233a171435040cb8162032c0309373195632dc5f08ca715da32bc65886650a060d04b4140cb8cee184435640b185161a842f680e90ce2134a030c0cb00c2041c33881990162467492f92b11d5613a4177833481631a5434580fb086231441a580b119be041c0d183750e9e1e7c21c935927a110e6065868b086202c466f836316fa0d2c0cc80fb18a2191c31d86950c1233ac0d191a903e22962058c68b0862032c1b18b7d06ce06640588cbf00c2147c28693b5024633244cd88df022a33941e493ed1b990666058810700c2066492f851f099d10c608385390862041c33880cb058e066419c8337233a) (ReplayFast.packedGroup 6 0x7c47d4811515dd2bce3e084d491e3371435647c186b63aac40485110d42044c12b825b071205fc96f470784322dec558931f04562df235bc7a50f6252aa1fec505195501ee622805d00f632bc5f187c1098e197c030834707fa1c1c4788ce087fb0d1c03083fd132a10a40cf85e3068e197c03087530fe61d241a58dbf233a497c57985f70d6e337ca3e908497c7135465a807b195e2f8c62a805c997b067c6df4c558a0a0d1c65b898f1956588428f84892b5e4b241a5901d220257c43584be3868e197c0309397196d2dd633b85b50cb51b8e5b9851716e90ff60d1850907f910be4ca8cc316ee067ca6243fd8bc6197c9a794710fe502c63338e9680f702c403d8c45131e067c82140b187fa0c7c26a83fd0cf205ec03d8061016231346298c550cbe178c9cb86850a0a1fac62486c12a86045c2298f36816319e40bd80b1085e1f0432f86790dc614144c78be306961abc28f8caa97c7067c7948cb68ddb1224ad746e380c223643a9899f199a1d240cf837506961abc28a851f19b2120c1a9442f8cbe01845f78bf112c64e5cb10842f06965b4a058cce919ce33144cb8667033e02c490046058a122dda2e4c21b252d10be2828be487fb017419184c719a2197c04783fd0853142465643fd82f631145b883fd069a2f821fec0610ea61d241ba913d0e0e0a7caef4355a2fa59c2187c19128520db2103c4b90256123424581e503be009a0ddc29d00a905ee1a38343179904662a88583202501ee03d81b281cf16cc17040978146452a03dc05d07fa01ec04b8545249609c48a380e70376081c33b901d013e060c89881af06da035c162860502f6169c2449121095210a4174817b061e3c748758f6521be046487241bb8d62060c0dd420780ba0ff403d854501ce492c8a381950bee081c8f4817b040a19e41aa86ae840f01741fe807b0a8a039c92591470a2210bc35786510cf212e47959151040e05ea217c5f700ba0ff403d819506ab0d2c1aa40e7a496039c0ca834b030606ec2fb83558f2a023c65e835518890ff626381b280f7017403d8511036501ee03d81b2830319dc30886b282f753cc525407b82f6151403d86af203a1ac433c933721d6435c86f8be30dc63ee203dc05d2496153c2a2817b030601ec0dd81af06da12d4254831903021a9405280dd07fa57f430d826505b658721fec23d013e4cdc181d0df1dea43ac8748fb900b6436a0bdc05d0366492c288854502f6407435886a10bda0bee30d8271814a02d40d7417b836601740bd84a906321514288924b030606ec0d786a501ba4dccafe83fc82f706cc2a2805d0a2201ec073ce5d0d5d023e3e08cae80f706cc0c181af01460db406e80d701be034405d80a5013a151417d86790d56017429682e9047a431c77a90eb21d239f47b2932d00f6023c21790e522fa17242e6800321723ee4138817b01ce04b437642fb86da19e4355805d05f60c0c180963b0d4217b48be861b24ee54b481b88e686bb0d747e3887e9bef14946f8c61b0d61052ea86814b1bdb14943574deb995204545b84de9898e01726f2caf315622bbc6e7893e9bab0da4aad4cdba6ba59ea668cbe9189a336c6688b79198a265c6e7c34d034a3fecb3d4dcd8dbe19fa668cbe9067e3132664c0d305791da616b87689983000c18d4cbf8caa1964b684be3a9da12f45f1834d16e504660bd80e7023132f66298f2919e932ee1d08e2486ab3ca4a478afc830f02d430d405d80ba061c1aa84d299731494481954510ed243eb1c82e492070acc481490b828a48bcb1692de920720f443b94d892030d6ca15942491f713bc59f84f48227147c08948f1ab5651c49de4187830e329a477c67129b6180c72184f12c524f441b3852b014a544c44a48eb99b633146688347034646dc9724187830e133a000c0011df11036000840c907f000441f43a980020ea2186c0010619239e000907491cb000471648d5800246ca468c0012c11231e000961091770004b2948b980024ba2459c001203d22be000936c8d8f000436348ad8002585a2dac0010b69229e000940c914b000498648a18002566a44ec00123d9226e000907e912b0004af7489180024b32444c0011d351d5e0008756910700049fc426f800209ba153c001054d21fe000954690fb0004aa748798002481a43bc001258521d6000950a85a3000416848738002539a433c00129f1217e00094d28d7b000435e43bd80020ef242cc001266121460009338908f0004988484380024812420c001201520f60009186906b000489d40b9800202e2417c0012249009e00080269057000488b48238002447a278c603257208ac32b864f249e0cf427886aa89d713ac92747878be220ea0c3cc45105601743c388231952000433895e91cb6536c40f80b908da0b1cb1d882f0a1620d428a851f107a0c7c0c3483d931e4d4c5b8483588fa0b1c9e893ad0bee180c5258cb116e232cc2aa8e9110671ecca51482f8c124e04a2a93e090570174411850b132e04240cf882b198920b63de87b290574bf43bf86f70266044408a882116f1208e4c78cb7289632a23c3c787194d2086163867106c64bc23c3c7871889207e16383671c72497a3c3c05d0f0e26746658109033e142c1a392fd0efe1bdc3808163027604cca0c811516fd1e1e65785e3197a142c3c3898f02121de497e8ca89037)))) (q (q (ReplayFast.packedGroup 6 0x18496b830e82f705ec0b680cd0ce201ec02e82c7103e157c485832b22ea4d0c25492de865717a4477417b819a05b440f80cd0ce201ec0b694db00ba17c4240820505de10ec288812729660d2c0bd865f188a06cc0308347277a0c3e66e8a5319862ddc4ca81f1022a3e220bdc8eb189905b606694550b4205b4066867100f60174187848924ca13c49fd8127065640cc0bd8c4f146e2d6ca768ad903e2076c7cd417b80f60334338830f24ca05ec195c6710c125a2cab1417b80f60334338855f00ba0c3c278832b02da1684382812724ca143c244865f02f601840d9918909f6569c8be865b05b20eac217432ba026180c2f4962906da028c14284710c690c3e066855f0b4205b403d817b0bf6151c1878c4906562d6a187c17b0bf6197c2a3838d061e13842288e13052e3792228ccdd199e11445bb430f8ce2180cb14830f27a117ee32f8061179a2f9c5a38a2315862f942f381db052e140434e913d0e2a0d2c886873517d5032e30185e9019658a21c6ca51027a0e322d0c16d00f605ec0668c4d17d22bd452a85a128aa2de22d0c297069a0dcc46e874b0432086c3988ce51b7a1054671455f9bd203322a3ced9061e1cd20b6c05d00f60334657962f02d913c6294925f03121ba2240ced91c2a20ea195c13d09e211441c641978a56404a0b6c32b0be20bbc5f0816d096651da0b6c65f02f601842fd81970dc205b46248481199d05b637084f1027a197c1c6845102d913c62d08c4e88a304f432f80612d9217fc2418c4682db01845bb86e302da2dca1c6c65f00c228dc5068a4f14ae120c2af41978ce2180cb1493d103220db414581968657144417742378c0617a41c641078a2e120c76f40cd819a32da067d2bb0c06485406792ae819b01ec066805d020e08dc26a851102264bb48c5832b22420514917969a86570d6c29293950d62591c1c4423780f60334083805d0be24be41ad92bb05de45ac2a39624820f32bc083870500f603346578107055e05bc370410789aa32bc5f0805d00f6033428882ef06860874976810716e232a4161851105de087497682370dbe114410d832b0586264c2788cd30e6a0d2c8d1935d065113c633f87e50f4e422452844518a220bbc10e86df25da335428f8ed90cfe1f943d3874d14b10cae244851f2b5e4b2409d8411065a1cf494b42378dbe2bc457c8ab10912147cad792c90276104433f87e50e721ef419593b929c9041e177821d0dbe0d0c5768b7119520b0c32e8061090604f411b84510aae086c08344518cba018467583fd8aaa5132066c3fd019a267a21dc5db00f6017497c8caf0e0a13c437043fd89aa0ff403d805d019a1444976899b1322199c177893f27d624921fec0cd132d08de76c851506a506f609e92a0819b135465b80cd00f6017428882ef0d2e1a6c9768caf07fa2bb46598ca9188a147c3339123033e3b6496487e5240232c420887bd27b208fc94b40cd819a017403d8cb70a220bbc3ca8705188a197c030819f0ea61fcc3f2834b224646fc39a8cc6820f4cf432640cd80c231346748cc5068e199c7eb805d0a224afa065c237032d023e09e94b880f701ec93a80cb0d36023c67a850919c23c2c228408f89aa032c27f807b0d42017408382e90d3632bc047836f0876181408984892b5e147c09d92c9082237343f287eb0e721ef43db86c10c86407435885f70b865394aaa862317da33ac06682c3065a15549ec94a30379190e09d869b06960cac5f0460587fa032a083c0cb00f6190c28486051182041a321c50516e22424083851f117911464ce8cf500ba332c28888c9195e023c03d810716fe0454228864317de0b0c3768afb14b619fc0ed87e50fc644ac3d3872d19e2422417b870719d91bb667a88c900f6041c5bf86a1195e023c32f805d00c217b46788a5b0aae44ac33f87e50fc61fb43d386ef0e5a1bd42bc847b05ee0ebc25c820b020604d2321c05d19962674464807b020e2dfc08a880902261f04755828914b64c144858fa903e20284292862719d91146665834b06b62fbcb3d872f0e720cac09d813d0dda335a21dc8cd00f6041c228864300ba2fc421d8ccd133e2e0408a8a5d15de40743588cef2b5a2bce0f88ff7250e3ea2577c5250a3e3c340a38f848c8701ec466805d199a267c0838b81022a0b1c8b981130f822974982890b15fa0a6405980a105723ec2228c8cd00f6041c5c0805d199a267c1a5835b17e210ec66d832a887704ec09e86ed19b1032e21d80cb08a233d221dc0cb08751146464807b00c2041c047901516fd10ee03d805d06920d0c57d8af317dd032e21d80cb133e190c2288bf08c87032c0478caf0cbe018421d869d0e4a01ec02e880904322974579864315f911460478061195e197c3ee87ab0d3a1c542288afd14ba076c14c9089292608446778cf30e0f07b405e4451811e32bc32f80610fbe1cb403d88cd020e2e04577834b0fba1b0452e870719de19dc80e955b0d5a17dc22886110c4a33cc14a9493210a0e240eb8219030a21041324aefacf63332383c2c30e5a19b40f882f7022a3332065ccaf019610ee1a1834900f6017421d8bf115e62bf221dccaf0692023c03d805d08760d6ca1d82c710123aac3838677203a1ab48c983350cb640dc2a98f430b691c1e03d835b2876041c75593051012023c02e91110e0e2bcc49f89f515ee) (ReplayFast.packedGroup 6 0xcfcb1345078a0e3f5a43cce5b10f103060e29004806700cc0604f638d1642121bbc33f06ed234632f96448d231a44b1140518bda0142459c6650b3922b6ae288d08af322344594559911a22b200cc66b00310ec61d885590af13d7eb4c85df27424c4c9bc4f5d83422d927acd0db21be0fd48744f4b8096490a7a4c34325b13d0e8f3955102493cf61a4834315a52f4e1a38bd292c30d1c4b04f37869224f279ac349155d3a462ab8e909e5b0d0c5a24961868625825e9c34317a53c966468c6f23ae31ea748c47d2b063a4278ec34915b93c3e1a3834915b53c2e1a3834915cd3c261a38343179d3c1e1a38c649e07236400b944e9d1743e488283f71d1521664108423016a4bd442c4f019d1e236261fc659187e56ba77dc3a107a3012c1e849a18766268277cd5eb11b11cf633b873c8d7b40dc9e544af87860eec4478cc510ce12bc35e4ef78c2e20fa674c50919d1125e32e8557264a125c35d4ef3ab0a31c2777cbe71fad1cf62da873c9a9b14246a64ee783ae0b74a0285809daf58844a44ed38cee147c26982c71cb61444a7786e3276a16d25c8c50b0a0a2e42765c4832c993af6244851f2d4656ba435c7ef0ea21fac360829d10d651b275ac50915750cd633b92b11d56407419a86ac908f0d9c1b288469a7734ec08a89b89d5f0d9c71c901c9d37147caa18e93ad821aba747c68f0c7619143458c0f2cee25ca73dc5091a3d39e6347868b17fd39c632e87db1fae1e8431e86670cd215e45cf4153ad66054c9cf4e678d0a1f943d387770cba2364b18842e9cbb0d0c1a489f09cab0d0c1a48ace9ca30d0c1a38bd6938b26ec97e89c49c8b4f1c32d4e3d88fa59343f24e2d98ee4bf46364d65897e3592715c34306922b52713c50913a1386628589b69c2b19dc1d44e0983c6243a6a9c6771aa537b61619520874b00941d288229bd3008c2114de593f20a7451d4dcd8cee196a6e2c1e9078935be8c9865a9aa718642d74cf58a16141467b4cf38a1633fa678c509176533beaab838888c31184234887f0c4e1494aad882e99db110c22286aa99d7199c3348ba499d32ee464786bf1861339e1e0945699cb19643298fe72db1063e32a86570c9e04040c7818d0d5d338e19f8cd499c319945de4cdf9846145c60c4cdd9ade04544e9446388c6183431b4cdb8ab647aa66cc5270d61335e4cf87e491bb23741a2833f15a1146e28d8e191c123f525e6c68f0d1628c2475cbcd11d533565d08fd699731aa465c4cd3917657a41b0887d10bd2e863328ba099a3195c16482cb199f0ef49b24bed868e2fb2666c34906862b42665c34706922b9216ac2d52c01331e198818925ea0b82662c3c307760b42661c509170d32de2858c5696bf142c5af45218a1229920d5c1ab0a4132ce1638cb322d132d6142863699674aac19b4cafacd64f9c64a455f85be0b84b1695ec839b0d7c370863706fa20f40e6855e921f0b244874c55a8d2208a463c5a1070a18e4463838a989f0fa42954c4d8a162e0a625c50b14bd3126284850b1a952e86333866917412de62868b789227244c1334b798c9e2de2623c0b703fd31162828d16987f147c19886ae986f0efc164844e97e303549df4b858a0a2e125f7cae3192a086c5eb4bed86922b8a5f5c5051a252fa65f4833f068a2b525f4cae906822f725f3c68f0d1630fa5f2c5e122d92f8e1a4834713e52f862869670815b147c0564bcd867e0d145674b818b6a16ba528ca5107a52dfe0008b7d8a2213524bcc58712f12dee347868b15a52de632a851f1e4a045a5bbd5f724761aaa5b9c26b04ce034c9094b5bab2e48dc3098420859b19e41b19417268e0b325a3c2a72a892bf62b090610736507257dca21027a28fa57bc67911e22bdc3564af98d1e1a2c5ed4af785220c6a57ac3690c1e3fa2578c5e516112bbe3468f20954f17cc84b49938c9e195c32a960b01de048c059818d132528165538a049563028c05b847494ab4cfc8cd847494a709c42a848b9889e22e2290c5210aa10bfe17f926894a35b0c2c941938a7a152c0c94a37846a0a04980499f8e2e1d4c2519452932f57dc3184995abee103a4c9c567040242da4c8c19f0346274a4bcc4a70cb5244e9df8268921319e41b58dec91df14a435748eb95c60d045eb48dd95ca0d045ec48cd8bbe34b2464c8430c7123061a3834306922b0245ec025002607aa44dcd731b3a475c6a9442f8d1e10ba42cc6e908922086244850f0e9b59c407884fa8e7b20ac32d470786d60da43704705acb2196a376c4a90cb515fe34b857f27fd1b8e244865a8dc3118c23580b88dbf3d64207464380865352311c48f0922108c93f84f88c17004c42c46059fe63aaa227c10d089d17fe31880a5018517ee34f85490c61168634f86328abf182c1f485b089e30d1cb5644e181e20522066c68f019911461538388889f042c01342cd859a0ce47f9831a8877113c44d442f8d1630da18bc0ef062d0eae0d1880e871b03c4087432b8bbe55ea066c3411225017602e927501990c3e4928115149d05ee28b8ede82db12cc17040f783a208e202ec0cd02da017403dd3ad06c6208407b8eaa80bb017403d816d019a05ec263850f05de1e5478884890ce2536c16394ef27f63f9c21d92ed0cb60b949a181b3111e040c8f38aed027616d4657865f061e28dc62594ed12f2076c0d08f86861f)) (q (ReplayFast.packedGroup 6 0x1ce435f8920886f19a433f87ef0ea21f9439c9169068e25d435f9014876f054c334867f0fca1e9c82581d70fde1d4433e8323076e10dc8b4881b1eca289221bc6690cfe1f943d3904b03ae24441d7867d064645a428885570cd2197451c8bcf2c9a11ec26286d309710ede0a986690cfe1f943d389112096075c2ef806d0d1619f419191692236405428883af188a122424f84c51cfe1d3402e8e7d2756382a01cc6690cfe1fbc3a88437124d0026334867f0fca1e9c488865d0d16155c3778391209600e43de92a90fc61cb424b8c1128be002203ac985148619f41918c77098a045402e8fb900d201d473e415380da19a433f87e50f4e1ddc345867d064619740a9969f076e1d548258e272cdd1d560eb916912c24054726850912d90ede34589850b32412c7ed896082a719f4191806d03660edc0a9867d064619a433f87e50f4e412c0eb91690bbe190c3f787510d16206c334867f0fde1d443f28739223633a480a43b78cfa0c8c0d981530cfa0c8c334867f0fca1e9c34585df2096075c8b483b72b9a3c247eb46b584d64e6c13643b78cfa0c8c32186690cfe1f943d3904b03ae07740ec87bd255224442ab86b5076e53ec369c05d1cfe553235ac5df0d1619749fe8752876f0fcc24a81d722d219a433f87e30e5a1f94345865d05be0b04ad986ef07220edc3aa8bd3090a1ad2321c1b32bbe410a21bc29f1d62259204dc33f144901b6334867f0fca1ce433e83230136190c03686d30ee22904568843712821e5c4b244378cd219fc3f787510fc61cb43f587b7033e47e43ad843695a317bc97c835094830d1c3458ed713ed1dc60368ad08da719f4191809b0c8619a434586d308be1dc449e897d0bc256123b8c6d3013601b4334867f15a21f9438b88df0a1a315c9b08c5a8da7026c03688d715a1117e46083519c120b1c8b4950f18c2501a14dc68b0cba290414d89f280db19f4191809b0c8617bc30e83f317de31ac2968467100243a490191d52a36544c1a89195056a57cc82180bb01a639f477a812f00da1b4c3b8845e98d719f419186690cfe1f9434581b3208631ac0cf81a3128e26d42f086009daf178480a84ff11bd31aeaef867d0646339cab6904d1d8e26425f7c67d0646026c32185ef17de119c400920323aa546ca898351232a57cc8218e7d025e25ea5f7c09b0cfa0c8c32186690d1606cc82195df17de31ac79b893d0bc21662635c67d064606cc82186690cfe1f940d0964115c231ac2f088b898c307a41c64bef99ce55b48268ec718c1190e44681e71d4e42fc8b482df186e190a5e0c3bf05a12c7680c82950412099c144902095a319f426a4ac3867e0d144f84437886e252c568945f163910de2ad81f11b7a167456183dd159108fe1619662822304447868f3f05e9026e334867d0646026c33f87e50fde1ce43a88bc1047e3b5c5f784371eca067cb248ace97df2fb45eb8bef05860ca4196834b027604f464195af0a3e473276bcbed0cd219fc3f7875122d2543c024872b25620d2c62f8ed7288e299a5e0c6690cfa026c33f87e50e2e0c8c2f88bc1047e4be47b882ef0a1a2122321d4fb121e190c9214f71a2d2543c17781e50206143408780f11d560d2c67d84bf13923dae1a39620847f026c11f4e978be2543c91484d097cb472414492b0978317c4334867f0fca1c5c4c2823f25f231b49b08c83177f1434177423f8cfa0c8c0d981539ece410a04dc6690d1619f419185df17822efc88e94c30fca075c8b488c1202a026c62581db0c022bfa04dcbe5098a2f0433e83230cd22efca6181d722d2230488e87e50e721a2c2ef901517ca054c3f787510fda1bd43de861d013616544b2823f15892f965df8bc10cfa0c8c33494c303ae45a44608be51c9b44743f787510fc61cb4334834d29ea55fc1b982092bbd2f9651281db15892efe5e086690cfe1f943d38bbf20952f06334867d064619fc3f287a72096075ca7d82df22d20b24a6a8043012a17c405182b12d2a099a5dfca391613076c56d4add8a12236255acab5097e2ae245cc1090a16005c38148ab8bc21774574421f97a2086c56e40eda5be5a541724009a23a1f8c39687e50e7219a432e82c30372465c10f964d2b6603b400445999d2e260a21bc9490f2e25ba1d8d51907ee39f21a8cf431f710d3e455859885371784ac6409b80ba2e8433f87e50fda1bd43f787510536026c4d4855b068e1a2cb10834b160e2f9468488b917d5026e5d0867f0fca1fb437a87ef0ea20a6c32e83470d161ef439c87a72096177c1d887530a0a054c04d89412096156c28889a3134a4f6c28f84890bee13d435884110696549494b409b83ae4aa42ad8347033e58841bd964b06a20d3c04d834b086e2b2456588b9a7b6147c7264437a5be22e4580429b9a4a18743de87a720962c244d5823f868e067cb10837b2c960d441a7829b047e4a5c2fe94aa81370a6c11f9297295610dc04d48b982065a122acc88f0ab2585432b903683c322342f9953103c2164c1e388b8977b2f045de8bbf00322e7a7b3d3a1262632220d5c50d0355373e19f8dce86bb0d6c1ae4c3f867e5b22276c66509d91a4631d8690962b194c61f439f873e5b923add0651111020616295d480fb01f4040432f8cba2c52185c32f0eb503e618580f8819300b406444878cda121a365c5090d9523a602c88e89ecb) (q (ReplayFast.packedGroup 6 0x242433c850d1156147c08b84390896108c3b68023028522ae1b196d4913319e408b48658a1614146a1484b827a320a0a9c48902a60e7427d48318a0a2a2240dc6650cce31e23b8c3471e591b561a38f348da71a2c46c46bf8a163532325c087010609aa321c4bf00ce040c1d790168b330d349dd957e8af304f40dc428183ce0a0224bc5611c29117e88092ad0d610a061409178886f194c6e1830b0d590c1678888d285eb068ca7a42d38a0a360214dc677162a196a140d2fd075e040c14096148497155c34587a70dde412c160824a8503195c970421f8af222340f3855925c2548c1e382d082cf0b4c113815d867a1534917415389124fc437440eb8bc22502056c1e707821562036c5df135100260048b8b001219f419186690cfe1fbc3a8806d131224cc056894d052e511c1a5834d12e645a45f28cb325623aac1409305113102b6004806d131224cc334867f0fde1d443f28739068e02b44b9834d037253d41b9813d2d320a7c4e58bbf13d102b6004806d0cfa0c8c05689b90a16543c08192d3138502b6004806d0cfa0c8c41886690cfe1f943d382c722d2543c81b81d703ce077c08589dd015a144495f92ff0e7a278a056c67d064645a40eb800900da079c4ee869113120d1c07589d52d3e2b72036c6690cfe1fbc3a8800900da02b47b5834d02ba054c9e98ad282bb02b47b5834b0cfa0c8c8b48be51d564c14a13411180921caa056c009015a2f6c161806d15ce2914334867f0fc61cb433e832316d60bdc17a81ed03e20d2c64d87350cee044415b8ca105322262056c009148a01b478586690cfe1f9457386fb0cfa0c8c16391692a1e45d4081813b260a02b40ae8ad1056e32845b582991f590576b4c8c8d0a12058a056c00900da19a433f87e50cfa0c8ca8791690092075c3f1872d0f4e3254657872b0af64ac4325834b16d60bd2036c00900da02b47b28bfe82a73d9451840ad80da19f419191692a1e0794056810f01e23aac1a58f6a81d70c8c74b40ad8cfa0c8c004806d2a1e040c8b481e717ca02b453584c500ba58acaa640ad8cd219fc3f787510fda1bd4b4c81b30c86587c09c9021041a0bb41bc406d98c600260048955001201b405686850fde1d4450793d3156502b603680090d1619f45058aaf1e6a178456e8b65015a2db446c829911022d7c2828b69098a2d8c33b8ed31d7902b6004806d1e6a1a2c5058aaf0bc22b745b2870d16ce23642f792f916bd01b633e832300da079c75390bf111a10da036c06d001202b450786850fde1d4440c829f171902b6004806d068e1a143f686f50fca1c5c37d823d0d1602b462688d90bbe2e4c0cf96210212512cb0f813902ce03ac79c86d50f8d02b62f8806d0d0a1fbc3a880090cfa0c8c97c81b3033e0d1c1bd80ad026f177c5c440ad8d1623640568cf126c62c72056cadd142d01b65ae80098d1619f4191865d0cd219fc3f787770ea201b400486bf056e02b409b85dd068e59bc493829f06f605840ae8eeb1e4e3d6a09bc935129e0a5c86340ad8cd219fc3f586c10f6e1ddc345865d1246262c455893d1e6e529414c96730b32261c31285050cee17dc08b898080131b4c00486bf0cd219fc3f78751103619a433f87ef0ea2067c6df89f680131b4c2ee800900da19a433f87eb0f6e1f943de87390d1619f419186bf026e0a6c22f83512b7e125ca528153117214145e8821f015a31a214dc6692b9a117cadf4137856e1774334867f0fda1bd43f586c10f6e1f9438f87770d1619f4191865d0536131451c94a502a6158409b947b053259cc31285f70ee20c142a28eb88ee30d240b0815d04a63bac7ad81d7008612d498341378cd22b640348adf022a04d409b815b02ba56fa14dc2b70cd219fc3f281b30536431c82182990eab068457046d38da601b435f86690cfe1fbc3a88a6d033e47e458646d380da1afc88c86690cfe1fb437a87e50e721a2c4558ae915ba323c7798a470cfa0c8c2628c5300d231f408a8135026e040c0a6950f1bda2f7235fc0090cfa0c8c369867d0d7d1b4e0f38ea71e9642fa35fc88d03ce3a9c300d0bf186e0b7a21bc2df00960b441df9242876f04544fd4157852e2c7a0a9c2b715ca01d614c90c680730a6456f400980da19a433f87770d161974004803900ea5a7c4c28e192cdd01d6334867f0fde1d443f2868b00ea34a42ee881b0c0229d203ac6690cfe1f9438b8c6d0212142c71640398012054c03686690cfe1fbc3a887eb0d821edc03a80392d3e277c4978347053e52941b9862510ca276a01cc0750cd219fc3f787511a52206c533400980da19a433f87e50f4e1a2c33e83230bbe412c0eb83b70012055c8b480390c0226ea0abc67f0fca1e9c82581d70bbe1a2c4be850b0d7e3f5a004c3b70cd219fc3f287a72096075c2ef815300da1fbc3a8867d064610dc8b480090d7e56fc625829f1dfa0dec1b98453032a0d34aa195ca801319a433f87e50f4e412c0eb91690bbe1a2c88d901502ae002221bc3b70cd219fc3f287a72096075c33e8323086e1afc65b95be8d7f45a478444979442212c51d4437876e19a433f87e500da1c5c638890d18f90ede334867f0fca1e9c82581d70bbe01b43f787510fd61b043db868b0cfa0c8c1db897b086e45a44b095bf092e0a7ca52862506e617dc1a5834d0d5a19dc4b844978cd219fc3f787510fca) (ReplayFast.packedGroup 6 0x144464d85611b9921e611a8239014602cc05b88789da7039c10e4ea581ce31842a7838b18f30e1c07082850571258ea048951164e2afc56b8b31011e2c820d8c1e3077e06c21c0c04d096a49f2073cc5101ce0b7c173865312c63a94288925300ba267425a8380933b0e1463c838a87030e041c3854f07f50e061c0899d0aa248e43e54ea5acb613524b1c0e705ce0b7c16491692b3a5a4c4b1838b063209924b1c6570ca60ab48e3941d003e258a63cc31906160992630d27509a9039e6288c6101ce079c97c825f07163b4ca74854f18f20172630c87b09a9229e26a86890d4205b6329816c83630b44630411b82160b6c39e40e783ca077c0f38c510362046c36783cd1056229c1cd84b501cd31be22a89ae83633a940f38c5118de1a7c1c2838b030606c4769c38b0a9e3ac2412c825097106c60f281df03620274634820710560b6c32d867309a931be62892f91d4a077c6374eb187f60172637cc5109aa4bbc3398385196645ac0c1884104d231bca834ea598a2097c47692f909a9091e7cd8fa3048e3a92753d15d2836176274bc3f720ae403c0a78efe9d0f1cac7234e4d88de1f2a302c7ff0c09037606e95369c8f174c2ea808908b539160f8851a9c7b1844acb4e27ab1e370cabc42ab85560df411a83369c33471c98783889c2b012c1674a019c2a280c2ad8a009c2b281c4fd89f113de27e432e8ba11c7a19fa708d41b266e0e6ca0147f5a2821fd227ec41909f918be3178fca9c1701248af865b11aa15940f54ded9e7a3be26e9cd5f18825aec6cc4807a242201a3f3c7e723920e126c0c36f00d135360118013021d3456025838c99e3040c16c8e4499d33d243ed4ce59e660d2449d4cb3814602cc0d84ca18bf218924cec54325121aaa4ccc7cb00b9258e3298ef72db124fe1d391672c751c9e5628b0315fe467c4a044df84f2110e2a7838a8883091c70843e192ca26a4183894080ff02ac77b8eb9089a3da2015c99d133224fc38e8962805300ac0148e9c8017314493a84d50a22002c18e885b00fe0f84393888f02560494650922b0886223c1938511025604342da8440888736c415384df2d5211142218caf86fa1ac2650c3e1064e223c288812b021a22bc64d44df87de0a9c2a7854309be3156af1968d07111c9e19385110d420b7425c848b091a081c41a85f4864f0c7472d8326886f19543288c5487c3559c21b83e1077e0f1c291c4b519290f8618e888f024a0f84288885b0d4217d429185b30cee1af2291c2a72d52150c26fc37d2aad0a9e49b8a87143e0a9c08a8fcc886f1444a21851110b61a842fa825f0a9e0e248ed8a6f00d73fb403581a8854f2a1c1ee8aa484f3038490d407f98a249d426a85110016216c18e807f0f961a8412e812b05b2098ca2e87cb0a2209e42a8844d0cee58ea13cc383063217d413282891c5229ba131c51124724cdc2a8837f0d61097616e84b9293e194432a83ed07d6507405b90f080ff01fca74839b0453590c1f5407f8a221a8425a807f077e0f1c2c48c9480ff144442d84b5094e1a8418e807f05ca4b7c32982c90b660c9c81985f50452098c0be825d04c2028c0528e290c362a1c55283dd2d1e137a131c5110aa210dc2928523054e0992114c37f1ba501fe16b804d00fe08a40ef86cf02361cf2114c04d094e502c0f5407f809a0b5c288885b096a129c350831d209a328411e826304be096c0ef86cf0d7a21d409288092ce23eac03f85510d4e0e2203fce2300fe0dfc2a28177221610d4114928f00a642bc86890bd04f208343934ca18a22326e2fa86a08b77395c0358e1689bf441c87f85bb217508a674382291c8e137c6b6405387f243348568f6d1dfe3f348778275041a014a42dce7f2c5654ec095444185b219dcaba400b89aa14443508c9b10b611042a7838b070e0384142800a90b7323428886a11942153c1c5838701c20a1415c825708e642e4222843f21ca16ec42d4ca1aace3bd42a7806b2085326e6468c7919360fee8748e7d07f6436a64dd4e907360faca0d80b7096a0b848dc8ce4992b0c7443392df064d323673f962b05cd213605b884c98f75b2c851484d814a45ac4264c799cfa43a41fc90de98df396c564c2c70ddb543c63486ec93033064564898104812ab65a98aad2b920902635c657075931a632b856b0ada318622782e098a748e499b93d098a349d42694c37822a2a1a5f7cd7913c22f7608a8bc297b734fc08a8b98972b1ff45c9cf0d0d5d2dae508811514e12da63a2877496bf14343b649c7938e06846b84b1f93b204545dd4b1d84362c5a0f7cc3b178607bc6c84ae78b6e3da43f3865905bd138e8eb847d0cc219bc16184e295cb34f460895911a8d121e2ad85f9090d01a656c806895c30b7c1708049229d2b7e143861a95b349d469a4ad38a161a3c1a1967895a32e5453b81f11ab10f3e02583cf0046043a522d2890ead290685f81e71e960b9a4f4cfbb1f6a187c7d649cb83e2598209ac32111d901a66518069099204d4b4c898918de0424792877f0dee27a40994135899601a64e580690a16131c63740699396131c4c48c6f02123144522806918f64bf43bf86f7026a27a6a2a8b6a939732842378c51191a1154b4c81b320b50d3e95385f9069d270e2828d46930b34542808d1c9303141460a49718a0a2c0a4a6c50517ed234e2828c5a9173)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229c4a749118bca179c6da48bf9afe27b45e58c431b5a023c6cd48af9b4e30f459e83410491229e2f285e713bd227632b86530c261aac22485d890eb099413685ed2bf9216e86890af0412423212ece5d04b920262fc8cda8f8317b44ce46bd82ee3f5a2ddd6e11c563f5a291c2a721d1146641a95310d3e548a26fc95503e226aa239d2e103ce119632b8eba88ab12d4ab2443b8fc21aba205c40b110d0fee45f96b087031464aee431d9c520afe4028e831f9241440978926854f299422a8a6c84f341447e18e8284bb27f456e8a06823b0a3c08e402b8ac2264a00cc44d1d71002e628802b0642002c5be885a8017314400580190962237c12e42638ffe040212ecc51003212c412e800b05de532a12ec019001600ac18e8c5118c2144497684b505ca4b7c32982c91c4e08e412e820310c21444131837d2c8e1ab2131ce29144509762d9839b10e9072e2a194ea8033002c0158327063a314400c82dd18c21444976825d097210dc24588df00ba09e41314053ab0e38fa00ccc5100560c9c005801900ba002c628802b06421354193805325da04ac25482d90396113c131846508da153c2a1940b0065098e3e589f507d60e0c2268550839700ac005805325da314419084d5064e072c131827988ca11b42a785430065072e447812b004a043416c83270e7906a65c78d0f022a0fea0bbcf3d29863952029c02b18a20c845be401980a60062035c937186e287a029c5ef0ace164200cc5ef0b22195c2b288088017002c00c806b00a63144015800b004a004429140538032002c029806b83c60172029c02b0042004419388af00b9011e08a8ea28033002c00c81e31e563144015801905ba127c190800b0386077c18e801109aa144412e84b90f96153c02387cb0b06026413c91212bba0d5c0d4404798a20064015831d0642002c0f184d50a2209743e5854f05ba12e421b86a1093e077c0108125054e2e8433f87cb0022160c04c91210702296a00ccc510056002c0128011192a12d400c403390fe33ba00cc02b0642002c0088327004222bc6288025192a137c26a831d024a011c1f682630a9e150c2c18e8b2dbe006444e8c54803300941f68021024a0a9c5d0867f0fd61edc01985ed14d229b4530801914d500ce5d0867f0b0648ac01283ed0bea09e402982310396296c97a8e971c2e398c7428e6f006639da023c02b001600440238c5080a709e45114047804a325416484a92815002e0058a5900b9002e52c843b008e013401581eb18a20c9c41582d705ba0c841d7831d09aa12c4239922d0bb6097c2f686cf079a1af4005812511420e6c331867f0fca1fac3d387b71dce0afc8268911177a1f040d495dd00d63eac1bf854f0a8a42a48858177114e10d4029815520210afe628804700560c9c21d804d14b20b5c367873c808f3144015831d111e049421d832114b20ebc26a84b5096211cc17292df057e004c023887529d2080c52e8e29070616ec205928301fa160c0d548758cae194c2d9941d188e3efa15fc32705ca4b7c18e888f024a20941d7832110ea39d47d585b304060afc52ec2a714b62e8433f42bf9c520e0c15f85bb0817102c105851a94b71f943d385db14ce3a5453449118fd61edc3f287a714b63a544888aa294b72a6c54f8a8100322a7252cc43b18a200ac1df83c7064e113c64a858908e7209c628443b80560c9c628843b111e266402e802b06423144193843b063a11cc26a85110d4204ac13185832456153c2a18a59113b22746574a59840638a41c4835f06b6296413285ed2a0d29661198a239dd227da131c02b18a2098c3e54999922e043445748d78a9e1f2a453ce3f05da39ba239c02b064210ec6288327111e135428884730255209632c848b1013113c17244dfa4523142239c10d05b21cf221dc02b0642314419382dd16fe07a418e800f008a127c26a851104ba01743e585830a9e05141fbc45707030e047178e1702b2395a1c0c3f70a39002e1b7800b00d100ae646802a82db11cc3e540e798de269a015c02b18a2039c173816d036312cc976416d98a2039c17384b501ce567421d91690056596c7e2805d05be0b2432b86530cb2135426f88d70f96457405e933707de54242ec40e781ce314401585e925f24bb426a816d0d11039e6288a2301ce013421d880903620e02073cc51144600ac928899901ce2024b1688bd09aa1444412810d0e56116c75388a6933300ac9288c51098e1a2423786530c9e0b8408684b326e61cac45e8ea71331295e14c813d1ef9288e21d821c914f137c4cc443b80563144073c5ed25f2229a015c02b05ce314425a8c5118c200ac28880e72b3a2024511838b070a06b42a78a5711be017431b843b0f95288e6288c610a22039c5118a5711be3ac252bc0e718c200ac62882df0cae14442c78c9a944718bc2a78c7891af3c8c879838487f7300c5878d19043604f47bd402b81ce00ac6288c610a220fec46f838087f700ac6308c5107f6235c02e49f58f96110ea0d863687f70fec31784428057039c6288c610056013428884b52b460b8440482d10d420efc2fa48099cb601ca015cea518a23b4c7a18c610a22209425484c701ce0b6c0eb87e71936078c43c8dcd07f620240158a5d13ea296c5118a5714b2266e10d92a4805753cc14a8deb0056266a6f5cdeb1f7137360738c6118a2) (ReplayFast.packedGroup 6 0x143413886230eda13d46f4927e833b06740658b851fb7193c8204fd59a46300c5c78dcf1a1d3a4e2a28e92830f4fcc9a64127824e1ac405981868de3067c6ef86f097bb2f746bc4783adae37843c18d369bc306cc32f8f671bb919066d98d571b2236bc25f8641287d376e3458de11bb6376430f8dba8de3067ca0087530de23f46add81329f8714941b64fc18d1e1a2c6204f2b994a32647958c9e9007067c4014121a4ba04827d5d131239e1ab248dc9d91f564ef248cc0a311630db44784837815202ac41b88b110e2246448d861b20493d0e7a18c989f7b30cc1a68bba9f4f3e54ab241d58b8e07523cad2df058e396c3ca4cbd9e423e9c3f947838f061a3468c4783a8023cdc3a98cbd0f0626345b78c7f190e46046484dc98366197c6bc8f6713c237245e14cbda8021a743a987510f0632f44a88abf164e2c848c08b309f7736846c88d7913c24f8c5e14fb7988627b46528bcb1afe373c6d6427d846645fc13e4fb5a2fe460c3564fb3833e3eaa6dfc69d0fe61d446df8ad7069a2afa65eccbd13613d0e7a18da09f5f3eb435840118026004430a8613046610842eb412182421aba5c9c7ff1725062e0a3818903161aba7d6d17f05160db401294fe9f5725dc1a6895e9f4f067c4a84f8d8bca34da028c051008642ca79dd2450d55393e71a8f3b1c9e04b47c640e781ce263a7d2c97111b13e6e69988d89f2b0efc2274f899f0e2d6c8bf82330c2a1ac27a6cf4f1e990f661d083d8817f19643298763073a2c5421080bf016a404a7c3c6a3276e17427bed3ff298639ea7bdc8d917d639ec7bd898494a703d42868a529cfb4f7433f4d658ae64dfa64ac30d1cf92fa62f4860317d2032c31a864f2a2e410263cc52b24292fa6065963518f123ce97e8d6491d73254227486b8a5623ca3a2c7450fbd199662288d312e221ac342463b8c76311c7eb86670cca35ca46ed4c927fd209678888248c7b311c46c463b91d618f431d866511ba32ba475c67f26961f943d38be911d64cac46e4f7b8cca530a4e1c50b13852c4e285850516253dd634288c10cba267467a87770fb61a343478c3717aa21ac5654f738c2219dc04f96370d593d6e5d59591173d0cee347868d186e2b2c5ea833b18412ca66cf85e5165133be346868f17ed33861a68bb2978b30acaa08bd6970b17a4301816f0c62545c0129634959f23044ce8b851ece4ffc62f92b50ea22b3c34794f519c23f5a5c2c8c1133a19745e2867f170a1f94ae38f5b0ea52f1633289851789321697a92810b06550a5c2c67f0fde1d447b98971188a25346778b8487fb2e8432e868f29be2db46428c9d18fa0b0c24183fc9ee73f5c346868f186e25ac65e8aca99c71a3c67140cb8c06032c3554f71858615548694cef869a52f261ccc1119de127259ad67712c92b3e4b78bd7187230ac59a8ace978b18ec332866929be2f1220bc51f0a1a373420b40c5818a0cda65bccb70cfe3f5c3f286450e2e127462b4f6d8cee15a49bf49c193a2270495089c89ecb067c0b149938a12251a453c8a713253d6e3468c5a9e972b5c4a88dcf16413d0e4f08bc31876373c6bc4f3f8bce2c1279cc5e715b53cde1a4834715d5074e0ae81d31e6b501c796922e904b116c3714795911e04344128536885334a44c6406180c21e542148fd69e5f2b6c0cf89409e5b02cc11a854c9e57328ca5d8aea97b3324c5ec85e31e5d2fb69ec898494b719fc7eb87e522322fb452d8cca900736fc14e88029e4b387c0874f1d998a04aa1ddc3bb089d3c2e0978fc09dff12d41e74ef78a22081a707cea3025a383a0ddc9ed131a06ec4a84ef3853a57fa742c9e11aae364461d9561193133be608810912e9244667789ec87f724445a185e3166d014e1fd80531c5d0d061a08e849daf4cdc6d886309da748348a4846d0c713ac62f385e3165d294e70f94650e99252652983ee914f229c2f1894897830f1c5e04ea79876086c59b4ea5874e459ca4a4e339c663e4a1a0c341068a2f7a74bcd61002a35fa745c34522513a1656b833f15d52c766af8b1d182531ae32c8c6a9a23344473a8db48b9b173411c4e8399f6179c57f4e7d883e0eb273ac5e31a6d389eae082669bd7142c2828d4898f3193c63c4869a0e221a247bc8f72ce1373628693b49ab70d1c78e49b78cbe19844db4d559bbe32ba694c1a1033e3242688c5e31a5533be5e581151afd336e2848d108df3300c5c78d190df2319a657c65f2749326e1a38f3698f317a4a7b85d091cb412c9958db68a4f4fccb3c4245933a0cbc67a8c61186e09146ad8d3d172e35546088d470aaa4bfc16194dc848b538412244fd917620fc663852709f9106e2b78025107e2394309841b2c25239647288bb107e45fc63c4c95883e208263cc61308362972457cc490cbe22bc3ee87ab25fe35ec6d385171b2931be5d08c5118c319fc5be87e50d2a1a3434793491845314661b85ba83df07bc6ab4c498d1a1a3c61448af8fba092445787ab26563682623c68d0d1e308a61bc68d0d1e309a5decdbb292636d235fc6bf0d792dfe6b089ed1b36467c6214b7d8cfe3f5c3f287a715352c366b0920917952a6e72a932b199929762b785d894b71e9c9954a598cbe19846aa4a23a656278235fcc4929861afa4fad4c325fe278a4efce7d208604bc7dc499d933a17942f18b06933b34a42f38b0c9327)) (q (ReplayFast.packedGroup 6 0x34024a0cba10cfe1fac36087b70fca1c5caf58ded212e3f5c7a48ccd294a17e44a0893926c22ae2272c7fd05c20c8c17281e30bd61a8445785f70c2a4ccc5ad9237004610447bb812502921a9467a904d03ae13944d88d03187227346218911027a04247824c399a06273461c8abf167a2b5c5908a0703e2045409e8f78987329bc9b082990ef61c4c698910d171d27365478bb11b2a35b40b8c1f1022a05c24bacf8d161d13965d086830cfe1f943f587170e8e1b0461c84e51376273494a89749873189414a854b0711139681884e526c234f2272c483187204f427250319ad624346a349418c4a0a6484b48af8bd6565c999933522fe028c358854107111a0e34189410bca26ba341c68316062c44b3b8afe8d07179468b86831a011ff6170832300160b940eb84c5115e1ff48189085a79222fc84289b11a56348c5f790b721721e9482550b98e5a42e45d88d95185235b4161866d2cc542e63c08b8f2302343a85bcc411afa2f240478d98a10b4f24af58ba102ee3352818c1e303d2562c41590310a310b4e28482d28ffb22bc17083231a66002c26282e503ae1ff445f8c6f117e57acb1f8ad91fb734ac2ab8cae8ffb0b8419188af024e002c26282e50002371c7ed41278ffa3c340934fdb83c607a441581010a31371e0a395e5197b02cc05a83611be12fbe5478a87143e023c51a4bed85321c724e3d5eb174216ec5d0867f0fd61edcaf5909719aa37b46668881294a17e414c89392146068485048af85ca0b84191800b098a42144578fdb019522be17282e10646002c262908503ae371cb168125115e1a7c0eb899d117e22f4637963f189232f41d789c7074658d4210840f014a47724e3c5d70aa623f66578d2a915f267445788bfa8022fb49ff48af933a0c8c637963f189222fc65e83af097211ec328865501f6176430990b7115e271c6988b8f180634ac161866f11f922be4578bef1f3142de1bf91570d5d32f6624963f133a32f45c7916313c236846c8808f1af131be4ce8c6e9ba3367c6d29089165d371e17282e106464f3c00584c5210a41340eb85eb115a00042b18b5b246e565c27f865b004610441d185f70d4a1a8c3318125029242ccb1f8c4912c622fc7c68a5707120a5485b86250f9a1c7c3a3875304a6371c4e3910f1a31371e6e881551b8d42de54c8bbb1c8a369a52bc8bf12c6037452b8b8f180626c4687808f1a31295e54c8d711866295c6c450b38cfe1f943a390a5032a0e2414a9093263a3142852c67f0fca1d1c8498c51214719fc3f6879f263a425c14c90a10a6a2c0c28b8b00a1433ccc56650979cba3354346868f1455424e84b85e52126250284bcd211a2e443c68650938bca2c045598b05158a023c58150918bca27da842d487266500060f181e900020f0426a453f81962fa4327853ea0ff548c45e5075853e480281dc0091de62d043308340827f0d9c09f4cbd989230ec621903b22c91f7e7e08bcb1afe36ec6b08ffd058611f4337855724410d066f58fc106821fdc3be87df1f8237ac65e8b7ea0e30d1c1a18bde9f871844a8e809f290608947e146f98df226c2829d6430cee414a7eacc671faa26c2257cf11093e12bc26a50658cee520cb1b85ae9ee73dcc05e50578b6a55d2829c51f0a1a1db4b50901c96533ac45944ce1ad3217e44c844db827a136a1bbc1a306ed30566708c2a808f1a343478acb182a011c5a750518d1a1a3c4b55047a49a177c98c4b0d961a27b258fcb1f1ae141161638eab245e02d471c8df08c8336d475386409de7304c5cc8c73162e358458e8ef2a07f310c5a1816b1b5a4d146dd503d98925114293503b8a0a30a25dec8e5177935966a696391ac91e6661d8d911af21e646d05011a02232621ecc3d90b2140e66bd8d952b22369a7ffcc491b7235fc6218d611b6a2f2c7fe847d1ffd3ff6621816b1796595c6cd41ef993240440f74809858604f440444ab9bd6230455f8ad715d62c5c5908b27069a45e409e84aa94470cbc6248e851bd6458451192ff187a327c6ae95611b292dfe65289ed033e2dfa7acd4b10fb526360cf89768fbf26347fe43b1a1be436c1d88f588f633f042f286610fbe1ec400a8d7b183e58cc6be4f4b9e962baa7d9c295275d3cee6518c411b32357cab089ea8e533eac3948f3a997b23046df8fb31979246e460891b033e36fa818c64f1726062c080498d931a04246395025aabe186a636c66118d9407e6188c8f069a2ee27fdc33d1ff60cda3a6c74d0846519405a92f509ed3cee3018f3b2c5140665eb81a31855405e00a8d0e990b35e46ab91d71b41205628f850d190a13dc328881488270b0c209501198760d345e14ea79d4e36ca807c68d0d1e2f52806c0fb0bad402e2eb85d10c2a4cca804c8591eee208240ac50d0a3e20527f7c67908760c52795c9b12842502446095eb1e56067c695865f0fbe3fbc3d88d371a62300cb198d349d930d1c76487de902b3a4c08c481190220c9440a5005ac723cd26dfc3410fe636fc0b54a2393da288c4f342bb813a02a415d88368dd73c3480946cd8dd61b3474e4fff85861d044684ffd98fe4bf46394f198cc2340a71dcf191c753fee19986a50bb1209e413849e9feb0cdc43993f49fdf2c8459392d516613d2e55f8f4b16613f766918b8f1a1e4f8c68c4de98d1e4ef25c2c6c90c463e74aa146238a3e) (q (ReplayFast.packedGroup 6 0x1e9c38b8a7315b231145858ab50aae2c0c58884bf2c9a2b1a622c1db2112412c6964ad991e633ea539ccf514c24bf452f48099ac20c8a320d4d7101257ac0ed8640933714142858a728a7f001423383230a7e13848f381031ac233d4122c24514de26c45878d0327e612743bd87ab0a6223968448d308a7f147c2868e1f0a7d091600284670206091467a8cef133a1a143f2871711ca236472a8f4903b64bf425f8b1891cb33d4677899d1cba2362298cd9118762f74472446788ce14c426847cfa5ea1b6465e4531800a0b74191800b08ce339c1e0964f1a6614c456c8a6f0f5334dc6988b0f0d970a642fc86250f9a1f3c3de87a92c6652945ac4531974214c47158ccd1e7a397433f85f90fd602343db94a5156514c632e81030b36208420886850fca1ef473c88d92dc2330c73d888b1a162ff44d58d1d0d9614c4b42494d822a1d360f882468b3757ac46c8c4512e2253473d899b1309119e00282dd23ce0c8c193800b1ac236ac3a685ef11be54cc474846709c20f4ca31859b06fa064a3a6cd4d1bee4bd43a6876d92822b6469b8d03161e2024601821b0eda1dec4868d0e8edb1eeca1f8d308e9b147c286874d0eda13e4328844b022d36aeb1c8d4d0ac617acb2792c51f1238526b0c4c500152bc60eb8d6118ce2bc45374d61a78226745d08e0114b52fb65f68c43179635841618661207d2fb66d58aeb193e2f7c5f68ca29b57512415b829f1be633a2578d3c119712b1614f8df48a472bc42f28ab3158a13b456d406194de3664237852300c136668488a6c8e3b1c745554b25964a29221dac8c1157e2b5c57583b51661073e1018289039e4102188d541034614541888374999f180c2f4924f0ba2193c39446079122333a119c6030ac6565c3038232987f2eec6d38c3f1865273e0048bcd1552292450394490bc2273a119d3332a5608ca6a7c5ef1151351614b8ad49a0b2a645508a49146a5bb4b434cf780122dbc64f8ca5294a328a674c0091f822d046df925503463ef4aac4cb992ea32e46b0816b188636b43308de8997325d414f8d2303460dec68187490cc247bc60149b3949226cc555417b8aaa05ea63cc60302de18c4a8991d501c24c5463c4c618bd2180c065864f208217447d6921508924edc2958025016608ca55ccab918812c965478a7b143e5afc51a4aff9402300c5c78ab90f2e5b1c6984ab99b32250c6db4a019372281a4e7caa914f6287c51a821b0cc23b22209cc49190e32645248aeb16de327c63f8bdf194a120c32f81db082527365d08cf5137b33bc7eb472382b21c8a4dccabf167a2b5c4a18b2693672a6453d8a07146a5bb433085e51c252696597901f288d1c765548aa5140e28d4b76871c933f35245cc8d5d14f6304c4a1c13d187d240e0d18daa800b00141704153ac5a3a1a072c49f098a532a046c2992639001604680050646002c17280e502a61344474c51f0a1a119c2a881ab035a0dfc43b86b09103139c35547fda6664cd41af83568b8f17bc2ddd2c509a1166e43b883d0b41054e046800506460b9407281532c5a134429fd2c50bea14fc28f85c70b86045c35896dd0b030d840a1453f8a1a147c5f084390ca20d843574153811a001419182e501ca1b1c0a984d089cb34cc9e0865d174219fc3f287eb0eee1c5c3db8e8f19d23f5c2dd8ccd1e7a39742fc855b0b3607c444082991272243455b435799660e22129c2b90711054e005851f0a1a4b14ad784f50b1217ac1d18df70286008c9d8954323ca103a072c3230016143c244849f115241fc1d783c107fe58b49fd96710cc60394976885702a602d40a140e58bb60c8c00584c5209a075c2fa85c301ca5004b1f81d718061a3c8b18d2a81cb19fc3f287a70b0239549ff8e710d1e38146f78e070b2e30d2046c08501060274053884f035e0c8c1cb400585c20b943fe84e5000a0234072419d939a273a0c3cdab216e27aa0b4c8bd03ae14fc84240e5ac5a052409288bd0a7e5444049c9b1035234d2046c00511be144c191800b2a6617bca31887f1bd63124b1f93cd033a32e4a1086af0c9e4d941d781871a05019e5478bb11b2a30a45938d9903e2086c84a4005800a22f40eb8cf50a7e2e8433f87e50f4e1c5c033808d26c226b482589a8811b33fc8258cfa80cf269433f87e50e2e1e9c033810918c1019e6a2904b1a850016191800b209a075ca9981e303d2237c8a980930a260c8c00595330bde518c43f88df09fe2e8432e8801279a067414a8383120632e421281690d5e19fc32787e50fd64d9438f87170e260ebc1de83ff01ca023400280671372259c7c08942800b26f400289b2811b1c5c0299305011a2804108825326c22bfa129cab903e22c92046d5eb0e3e0d2428d851d1d32221c13d8029133e094c127808d06ae06fc4748f6e98c333dc97e8d04933f514c084899e89cb1ff427284d095cb2b946a74c399886366c48888e5827a3e12320cc3926c204243bd86410f56239261cc32f18262e646ae8d3f0826355a272c2e503ae1ff4272962d048a04944d88d37029241340eb8c38848b2e844ce8cf518c209144d781091a0113963fe82e106460dbc172904d03ae1394093894100d234dc6fb814712bf30e4404c9e712ee257c4e7880912a137de05980b506c237da4e6c9cd1a91250667a8ba11a6619fc3f28717128226bc6b6d03126c2) (ReplayFast.packedGroup 6 0x7ac0e488310912143c41088a90dc621642e1839d070a0e1c3588cb310a10e763538cc709ed0dde72e8b7d26961a3c517423380ea016c02a884d14aa0b7c3fe800502160124039800b03c622441e0882b0cb6037469981cf0f9e208437483a30d4e103c3f88386839f166c34d89c681bb17acacb86a5070a03741c3407580ea08cc002810300aa016c1bb8fd511824f040e78ba10cfe1f9438b8e2d1e724d240eb8732839f002466783a32782073c3018ba111820e7466a8ce31c06379c6fe8597002e30321cece830cfe1f9438b92fd1602179c6844377846601d4460805b00aa2bc416f423380ea016c02a800502060e74119837709c700247e08c9116de327c63f8bdf18e6138c651437780125084a2489cf1182040c1da829706ed12fe0f18606876b00247e08b170cc20ed21bbcfc106ee198400a913d174e0d3460f43779aa2304c5cc8b1d06ed0feea248ef30cc233a21cec103073a5124460897507f6324463f8bdf18e6198497391d687f7040c1ce89b32892230465c439d974223049e0839d07f63f5c347801717a10fee15b83fb1fae1a3c6fa8ac51a890fee33f8fd70fca1a3c3228717093a289a1cecba11b32148c63285230cfe1f8c3f7872d0ea212fc8fc81a3134901d602d80751fa9054e0d995df00d63e3a03ac00500aa016c1ce80751a9e3c44287810d021623040048ba10c0617a437388eb08b6410426a81530a2a14a411686e10c6a0a541fd869727fa1cce7eb868f1bc628845eb81db15811a5e5d088c10cfe1f943f187ef0f4e1cb43a8837b2bbe3d9c4c89089034608fa1fdc69707f63ce46448f670f1231da1fdc8c10cfe1fbc3a8837b1ece068c79f4075856e1be439983fb1f6e3d2c03a8d048e6706cc4608f27133a380446c8ef502c2410a37cc2b70df2002438fcfc116823edc7a58c672802246c14e8df28df33c4447581e31f89188e0048bc91572328a1cec62300b600140818c610739188e311805b09a1188e02d86230d232b3c3c14623800a12cc08192c10739172634b90928b83267446089cc80b7015402d855f098a016c00285c100aa22f4024805d07da0f341d845c180aa0b7a0c9c29d218d016e02a800500b6002c16f8049098a0e34087819301ea56ba0c9c00509c2016c005807300aa0b7c0f184c523ce35342e0876d0bde1a84a9988c728c621fc0c9883c8b83158c2f588af2016564c5ad414f94de053c4dc8aea829f312453782b712ea319c14b8eeb200237cc0a78dbe88cf119c33f87e30e5a12fc2918fd7158a403a25fcae915aa2cec6de8abc88cf1044460867f0fca1d1c23395970bee12fc7eb808d186d12fe2918d171a024a5460044678cfe1f943a3871f082208649c58fad1c821ac428a8d17281e343202dc0050206016c23385ef258a0e72233c103073a1b9428f8b790a1a188c40a8e1f098a15446a68407106a163a1cec0090df1016e2f592c50bd6158c02a800505be012480592f91a9a0b3c5ad8f8727163eba02ac00508ce12fc191828f00aa016c539839d09a24f2479382dd23ce040c4108859201210440128663047229bc2e486910b822afc59e8ad71642254416181f10342045417b81330dea1cca2e0c1db1a6a155c3a6821b0b821efc3d0904a8e9b30f45ac8977129a307a348cb311776369c58f874c8b9336bc6bc8bc313c23a9c0f881151f450e761ce84d0885f4f049e48e5d179a33521cec3230016016c5398ba127920b74287882110b210441d1839d0cfe1f943f187ed0f7a1cb43cf8245085e05dc5bd823f15ba1a6c79e94e50bee0dfc2e4924918a9172631b9257081d0dfe0ca837f299e14d211fc94716562c6c55d823f159905de33f87e50f4e076c84481770d22412c56e8da2885f4f2472a93ff04bb10bc46c42458cfe1f943de93c91cba2f3412e824515ba2a542e48a2c94e717a452ec8a909a107567dd8d91027a30ea0d8c1d5126d016e268805b0362216e4b18d2b14de076c8424327a7920c9a02dcba11e4e1384191828f00160b748f384b509661a8497685db210a57ac33f87ed0f3e0c9c29881db12e2016c1be96470d621454231d0a111d214d202dd5e310b638a423187f1080a01c402d48e99fae42840d08ce4917f0dfc8b591570d6114c6af58e5504890c9eaf58e5d15ba2992122d3ff11b10756a048bef1531016e295805a80ab119c00284bf06460b74147832700aa1344447810d104222a42fa88eb08b6075202ac00508ce12fc8f3810309c201549e08244851f41bc102828f06ad047629889e080ab0014270810d08ce12fc19182dd111e3c9c19391e7096a12cc25486a10bea116c32d811d14de30e44b18299117e1fc492b8054917f29bc1c189b10a62076c297d01b1f4204bc731411d89c22674793832300160b748f386850fca1e9c404852f0fe2495cb489153080a01c41c480a50a56047442d863d1062076c02dc05504123ea477190ab215a016c8584831933a22fc637463d933a39549ff863c8a5f198c4ce800b070620c414a9435267e41bc20783a307e20094a8b8a5d0bee1a8c98e852f1ba120c61c4811d1c510e0e1c18cb3040a38a2404d09710621404531453fa0f2419c1068e60897f119c002810306460c9c005853f11d220246a6963919ea2fa46b28663097e29bc6958d0314e61dec3d588e5161d29ce97e8d0e897f33d4197867f0fca)))) (q (q (ReplayFast.packedGroup 6 0x3f5a05fc84d10d5024e030800b000a01cc6628495002257ac02d93c91742019c1f986530582196416c8327097213fc33f87e50fc61fb484287bd0e5a1e7c298817703ba08fc56e8ded264a23a42318ccd0aae14ec28a90cb0d5617dc2de84dd0ecd00465d0805b000a0b04281809300c20014164865304fa227402d8503133a019c039800b0cb240cc4048011008f295441f80bf05b6420c06c87908023019c002850300b626740308809059604940058073198a0b24329827d1742196432b82d905ae20c431e84b903b61a7c27f87630ba610442fb8011214a0264859837d11d2011c828406780c201cc0028653036a334c0028b150182064c537805b1a560b2411c8061001619642628653206634dc6c080670c822c3a0dac005162a0304537805b00c2002c32c84c50ca640cc16582d9024a26c40ce8b0f1a5623943d6877d26c2340a0c9c0c100c201cc00580050592196458a805b0ca640cc13e889d01ba22ec41f887d08d20e2c05f80d905b6420c53740dd8596052416b8125023a26c453780dd029f076c58740ddab763e82060c005162a018402d80c11742002c262832f058233d406e80f9abd619fc3f287e30f4e1c5c07c814f16062c4435d85571671053e0ed9089209626b46c993611ab103e6af58cfb11e603e423f86bb26c227742ad89da81f304244e440dd9742249c33f87e50e2e297c9b08a6281832e84030800b000a131458a805b0582140c04940bf8596194c32c82e70ed222f4a94926e812726741978cf5012602fc4de867f0d2a3d2466687e50aaa4f6437781db08fe11f458c40bf933a39546238fd6812733d44ce8e5d13790186049806100123f52030c0931182016c00286590ca640cc16586570a060adc05f88f701120c8c03080dd15e2030206ec2b70ca64fec060c79114dd0186191899d11822e8403093c11c023f5a030c2b70592194c9fd88eb0f22127c6628060817f024c002850300b61a42049c05b000a2c5404980091a56319c5378a010c460a5c0ed83071805024e0028b151182016c16486530cb2140c13e82b7064602fc2098a010182024c0c98ffe81830b6c7938ee8817f02fc02d80050a062c542e040bf8646016c0028503133a0adc1648b150ca609f432c903301260b6c79387911dd225c484b40938a2212e4173907f00eb0134712405b818202fc0498075000a0b6c02d80730596002c16483bd19a2037405f84d081bb500424f8187069e29ba060c05b000a002c0398cd105960b241de807505b6024c05f84e51a66127c0e740bf817e024c0028b1500b6002c0398cd11a6e196426280750ca60b5c45d833101f20b6c0eb903312be360205fc05b00e6001400584c5162a024c6688940812701d49e7800505ae0b6c02d865300e622ec060833101f20b2c41a800b19a2195c2f5900b0836565c35084110746107c2fb86a909fe024c05f8a57072d02fe5d080bf18a219fc3f586c10c4a0a541c58195214502fe94f85c881274f3c0d6839680eb0014165805b00160b2403983bd0cae163a02dc0050cb2194c81982cb00b6024c0eb82d7017e002403a88df01ba144c0a781292bea23ba0a7c2db099a33447e38897114606d419240dd8bde0b2c32b86531152562c47193c3106a2f046358e1124721aaa03ac00900ea2fb438e40bf800a195c2f580930596402cae28835083e052402d93cf05b60b5c0d983968127016c00286571f8a547c04989cf001202fc08183fb09c502fe19182e68127002432b80750bde16444718bc080eb196403a850f2a6a2f0424f82d90df101d60048a6f069e188a02dc00505962c5402d82db00ea00244718835012640ec66884d281271444a91407580b64f3c00282d703ae0b2c58a81490cae140c2f5900b25f21a8427f814f09fe01d484b8ba1056e2304233407597420adc46084671b31016e0028b1500b600245378aff18cd016e32b85eb017e593a02ad5c51782593a00bc557274900160498055000a0b7c02481d700b6040c03a93c101ba1cac0f581c920824f2400b963f1f820cbc3fb87dd0efa1eac64292ff1a61005e5d093c92782005a06ec8df0b8e144a03ac05500ea0b7c0058073000a0124049810b097e22f402d87fd03d60724820885902d1005e00b86be8127024c02a807505be075c3f3805b000a040c9e080dd046658fc601868f133a405c6814233933a4f045d08233174226749e0867f0fca1e9c1bb8a9b1c550dde5d0867f0fca1c5c9a58cd511361a3c7638b48846739749a58377153d0376049805b278201d402a800505be012408182332c7e0e1406e83871f8225d41ce8d7d002a357a1cecfc112ea3a5c58786cb0f6235721c3caab140e1ec453d438592ea58fc28986a10bd629bc1a7903d1abd0d3e4ba87a88467024c02d93c1000a015403a82df0092002c1f98103174208cc26b80dd1a6619fc3f587b7070a38ac7a48ccd1e7a1b0c2ad834e870b3f5c00bc68f0d16005c60740dd85be078c03985630bd60ea4350900b01ba139c2e6917f0d6108ce049805b0a261a842ed85eb039d024e002805500ea0b7c1c2805b109a002c52a8093117a0fc436f4093846601d402d8055109a295400282df070a1ff48f3810b009201cc00581e311220f044158e0b01ba1f3c04988210746103a1c2c7f12a9508ce03a805500b6213400282df0092075c0398233117a) (ReplayFast.packedGroup 6 0x344c33f87e50e2e33ec9b089a8823b2e842f686a109fe04745a48ba102ea0b045fb868d0cba19fc3f2819308fe1bbc2aa8bfc83271a3460681bd180905d6427800b01822fdc6008ba10cfe17b435084ff02ea11fc59a41758fd61edc3f287a7144e3034602855503e24caca5181d70bee0b940ba91e712ce080cabb411d9816308c23f967712dd037606e868f1742033c00285ed0d4213fc08e81930ee22e247eb81a78bc62e320c9c11d01ba033c00285ed0d4213fc0d38192823b00142f6811d0d41069e161868f174219fc78483fd0fc6537c7eb834d0e5a34bc8d096a6832703740678ba10cfe1f9439c8c5f0af2344a06ec0cf000a17b435084ff17f6037408ec6030bf503765fb868d1e1208fa067c00500cf079c7e24047800a17b497c804701ba196432982cb2066033c005884f1152049407e80c100ce312468882390239019e06e82cb000a033c09286590ca640cc005884f0bda22a406080fd0d4213fc97c8ba100ce03e4083867f04961f92083cba10cfe1f943f687470f3e091207ccba1039e06d411980d9027a3fdc7c281f119b903666168c1712da07c4abb40cf81ba0b2400285ed019e3c444758826819f037432982c1000a011c2f692f9019e5024624801120e2036407c81070cbe064c5d38bb1178e120cac885552321064e008940905a6004409e819305ea31fa0c9c13d0cbe120c28b8edf0e7e15541a68c9e82ef004450f82db151d041e6c88aa11b5e2f0c4a18c9881f341c40088c49187a28d45ac8c2917be307c61d81f10346120c8d496cf069658a462140d9854630ca067c0050bda4be42dc823d00ce033c07c80d902ee064a06ccba101b2069a07cc19302ee288451587fb1451033e06780f9170d033e5d080cf142d037600285ed1152001402385ed25f2037462481d5020e002c42780c1051e39d411ccc030472197c68c940906861fdc3c795911a1d08e66c48a991776369c58f813d15e5041e11c8b8f002241c415182d30cbe04f417a8c9f020e31fa17ac1a30e6d0b6e32f8aa5150e041e2aa810685a70b0c6ca8c87151e07c41a682b3834646a2151cc911b122a6409e8c3e847330f451a8b5917be30cc0f881a3064606cc16f904d2041037600285ed00ce0374005884f0d42030411c41b597522d440da8bb8847313fc5d092f9047219fc3f287ed0e8e1e7c122824b84961d1cb6595911a19092eb658d16848b2fdc346823f2cfe2fd211fd4df180108e627f8ba1046613fc5d0867f0fca1e9c11c868d0686537c6904239a6ea075c25982e4846730846c383430d1e4d6a0e7ca89152e28b40dac68d0686537a06ec5ed25f208f406e8b8703271dc45d0867f0fca1fb43f787470f3e1d440da868d0a0233542f1819316c256445a2419383260726ac883111749064e2808192836b1dc45b18b4f0a120c44b658bae834f2e8450a8a0b142614040d1851703f103765d085b901ba05de5d080f90cfe1f943a38177034e0bd40da41bd890652ba0dad59118b1069e17a8c5a82ef2e8407c867f0fde1d443f6879f2b9205dc5e78ba10cfe1fbc3a887ed0f3e064e346834703460c44a6f87c5183905de5ea834703460c4483a8c2681f32e8432e867f0fca1f8c39c872d17f203e42bc8c8b18ea05a62aa8eca81f332046de8d8281bb033c06c8a2b2b9228841d58a2881b30364280868f0cfe1f8c3f7872d0ea2037419f834d232e53d4abf837329be06fc0d382a281bb2bec9508a3c81b30bd451f40cf8cba2a245168a7f152646fc34684831ee1019e5d08005008e17b497c805b0016213c0608d1b0cfe1f943a380671eb62d4a060c0cf0c06023e1af83610dc24aba033c65d0d0a1f943f187470f02346c0338d132b2235dcaa48fe480cf308c60c918112dd01861698a8b145e2a0450c8a91011e24ba02dcba11ca2015402d806700c20b0c5eb901923e5019e1698b6700ce2eca030ce5100c202fe33f87e30e5a0bcc0f89369192501866448d9d09da30aa02dc2d31742016c0308b6700cf2eac1d58b9e80c319fc3f1872d00c2019c63b834d1831019e3f6879f0fca1d1c28b91fd178a0d3442540619b16308c6de8c8280b730546444055951628bc54081bd1521011e05681e700160c8c02a82de802300445d3866b178d0046336866f1af5001603384d1000a0b2402380bf0472016c008806100e6002c32c865320660b2c9fd850f11523314092812b2ce217d416c8f2710b2106445d84fd06c20acc42f80d71cbe281c0358ea2808f0044033804700b6216a023c01100ce0184039800b00b6001432c865320660b24281827d113a29bc06e80468023019c00286590ca640cc02d80611742004405f80c127824f245d0865d085e19fc3f287e30e5a03640bb8b7b047e2b747a48f3d1d222c0206cce5504b90306039800b0596194c32c93fb0a1e22a4662812b2ce217d416c88590822106445d883f06c20acc42f87f11cbe091205fc06700c201cc005805b000a1344049c2c90ca64fec28788eb1e39004600282c100b6019c00880931a822e8432e80f9064d024e02d806700220184193800505822e8406080d912e2194c049807311760d7c1b080bf069657ac9e4865d02d2421433f82e70fca1f8c3f681030e5a1bd43cf823f15ba23a42318ded19ca587c09c824b0976082c1798ab681b34f245d08176818357ac9e48e5505a6)) (q (ReplayFast.packedGroup 6 0x19fc16187e50fc61c5c39681070c860a046b4410795a234ec17b40dd97420374626810719e503765d08bff01ba041c5a6895308fa59da083c67f0fd61edc5fe94a51801037673e8c111696529460640d980be00dc06c8a3514f6142c1a1812681b300dc02f8a6b2b32312c5e680d91449019e23f8a7c80c300dc0308009171d0186002803700be018406e800920e2300c033834d18cd03760048011177e037494e8661020e2e3c6018d3118ce250c68c410780123f045548aa5143e28d45248a8f0ab60b0c09e864d0e8206e2030c037001200447e0907100be00140839449024e0544197904700c21d4c3d987cd19ee05ec5e38bc917960a7c650417b801251247e09071038231046098c430cc217740de412780223f045548aa5143e28d45438a7b1556156c161847d0cc2230a083c05f006e00140838b150a3e143419182df05c207947924107801254fcb6d80111f8241c406e929d0cc2041c3118d31171e41c409382c320e207c42ad8f830f6a17e439d8ffc82a30c8c5204127836a30f2083c00915522a9450f84311469017e01b8005011e017c09382ef0be24be427f850f020e213c157805b03aa17dc0a88b8f02ee061c082832b0f1a40e20bbcc3d16b204146204151953205dc51a4127806e017c002817b02a20a3c0938a6f171e26c469881f12b763ea20a8c08f208e00440d3806103922f1c5ac8bbb17922f2c5b785f90a1205420e4c0610cbe41c48238fc1037a50040e0c65f208e1d4c3ed872f0e921ecc3d08cf70b322ef20decfc1187a3104b5b81b598861d14a52406180c230ea0d3ca99143e28d45438a491b9e24da0bdcd61020f017c5378107171d054614f8c7a820f0c8c06790a703e234c2067c203209a3c6a056c1f105da556464f40619b6636d46d78bc32022121a02fc005011e00dc0048ba1109e358405682ef0be258bc15784ff00b617dc02f8061019e041c5c3814d06560f8a0a6c95b175a2e8c0d0880e820f197433f87e50fd61edc1959675119a3f946c941058aae55f441940cf97422e2433f87e50fd61d1c3db8d1b019e3b6ca518d24819f35d4ac88d8c80c3018433f87eb065629aa02fc0c1019e2d445a6895300be2d3a067cbf9223a1fac3f1832b0f02309460d918112e5016e2f8800b255e016c23592bb0a821ac2063ca2d1452248402f8a2a818330ac60c896f00be308a056c005006e00240478d61051e002c1f98ba10cba125447c812700ae02b406080c7019e5b846618e7b223a155c99287e50fd644b4b2687bd0f6e07740ec839125525294685848522f503e634780d986863352067cba111f23ccc05640c78a423cca060c8f9174219749ff867f23de1f92056c009024e23e4147884f17422fec056869f01822d2451280d90cfe1f943f587ed0f4e1edc3cf850917fa12242aa8ec71d2a528c77383af0bee223c095837f2ce21f3c42c82d90dd222dc7bb85290d4e1142060d5c9020e06d406c8a2c815b00245fd8127051e1a8445484ff1b8e041c07c408f911a087c05681e700160c8c300406780220b0c5378d231a62319c0f882b280b7023c00540558cba19fc5308a690fca11f4a5740478cfe1f9438b8a81121a24ba01bc005008e17b42dd8047000a03040d38067006e0754197805500b64a746a08c490686031c39787b3019e2e9c5d88bbb179656442f19136819f0d0c0088c490586033c082814d1af65b3c6bf414d989200441a182c3019e04f4ac885170f1e3b7c3c585770fed04161618a991b4e35c40f885550b3a0bdc25e8ede819f3654b678d9a818f00443a390390aaa59345d38bb12b222eea02dc011253a35746a88b991a7e05ec6a4405598920cbc6a08c29183e30ec6198c131886145c2f18151207a4d3c0a6933a806f001402380c1034e019c067805b006e2e846a0867f0fca01545d0867f0fca1d1c38b868f0cba0d0ca6f94e10936031cb268bb9175e56445d240c78aaa15dc2838da480ab35043a396cb15c900de00583f30b7208f45d0865d1a8219fc02a87e50fc61c5c3a3872d037a23cc38b93a9093600dc3a38105018e3d6c5d940c78586031cad982c306861c5c39c849b2c9a0e4c1dc87590e36072409e832d038208820e4cd8b11fe15720decd4b1a86564469c405b80b62e8433f87e50fda1fbc3bb879f0ea21d1c38b868f174219746a081bd039e446ca7087db07fa126c2bb964d177207245d741cf8d1e2e8432e94df17a61dc419f847d2c9a15545ec41bd9a823834a6f8ae4834f030402380050a260bba067c0c1008e2e840028067034e350433f87e50fda1c5c3a3879f037a08e424e8109019e41440e740cf984e30c460e80cf101d073e11c81cf29bd08e623f8358839f19fc3f6879f26a259dc0ad896d12d64b944b441bd9a82301c6028c1118121a34b3f85e30d01069e6a08c0b1856308c60c847d19be07e49a880cf829a4a82060c047019e03041978c0302ea064e5c782c300224a7462489b103263464698936b26c1064e0088d5d1a7e29ec5ed88d103e21b1417b41758022355c5508daf1af22f0c4f081f1058624345ee87750e5a0bda0b4cc6714de04761a6955881bb267c63940c1819e00142f686a109fe011c5d080dd0016213c060811d02ea05a40d38f3282d30b0c347865d0cfe1f940b4834329be34bca7094ae82d35b2c32e8d2f1a8e05a469e41759742) (q (ReplayFast.packedGroup 6 0x232058cb331df1017e01080052c860154039800b002219dc2b08dc51a66017c2fb861901b240745ca82cf0a4a33d405c80b1035a38ac1c482952be64c7402986670cd2255a06cc05f0016158423096430cee1aa443e85510d3e38242c5930f1f7e4182058c07300be18642fb96431a66002c6e285612bd619dc80e8b95059e149405c81ad07120a54af980532b3e26ba02fc5612c8619dc35685af10fa382470c402180aa004400284d10cee1844356809f0ad201cc005964310fa147c010802507ce38649c640558022001433b80551db21cd430487291f8e0644b1b841511120db4142805f0a8e273c2d086370b5e16c4b6c93ab08061954714962d2ce1017e39a8ed903220db414286770e5210540048fc711120d2c28a86091182147c0f78b2500be4f9494e8deb00ba02c406c81db052e412c18387ad183e304c3be936e81b32c5c1d984aa8163241c639405f9ba62e2a02ac011000a0154058805f139e03641fd8ca481b3273c5a08fc1289223041da8ef307f60a643308b6f17be31fc651869d0586086c23e87250e820cb4128815515a503360b48b8e804315a433b82f904fa08b40748021092502c67b98008812717942f189fe8117230446c92b50ea20cea02ac01100aa0012030cb43188636ec6528d9b043604f414b8ff880ab3dcc0048b411de619848298340802300140088ed90e6a18247e3819100aa002c1af86e10c6e0df441e8f2318d20fa49c6405580aa004400287351f8e222476c81910cee58dc1b680b7050a018429593fb06463c343c8815280c3004400286771db2147c0c585110e6a06441b68285016e028cb1b8fc71112182402a8323172a131465f807900c2397c45e962d22be2354a63802680c328d4547806b027a3dfa008c05500223f04b1f800516820184045836f001601cc04980b103aa50240d8896300d2155c0ed8cae811701840088055056e0c8c38f40619ac2001433b801100aa3eac75e818b006e0adc1918b951872431c030829915ad018661c90c7053e2bac6518299216900de15b8a07155228d4b768a8f043604f47fc4011800a19dc01b801080ab001433b808b0012002c03980550e6a18241b0835f0dc218dc1be883d18d20fa45734055800a01540458009001601cc049867700c202c406685f70d561ab428a834b06c214ac1f4811b01f219fc3f6879f01b103e63338b9d08f2255a06cc0d91666041c07c411b8cd2002406685f701b22ccc039867f0fca1f8c3f687a70e5a1e7c07c82c305e607b42db85530cae15b42b5857b089e47c207cc0d916665724af586bd03b6118a066c0d91666033407c81070cce2e7467594c1156e2e8c48a850104363d8a083c65d0cfe1f948f78eb527d6361207ccb57155a2d52066c66901b22ccc33f87e50fc61e0407c80cd0a1219a479940cd8f7a19a432e80cd1b0a155c9f594e52c9a136459140cd819a428207cd5c90cd257ac5998fd70d7a37b471581db130224ec8509181159503665998530816317d44544061800a01540458009001601cc0498b330cba19dc72e8bcd016217dc35586ad0a2a0d2c03080d9142e504c48f40d98cba19a480a82c30cfe1f9439c832901b2086c28489fc81b3280cac68a948163001402a808b0012002c0398093166639745e680b101b227bc50d8a1d142e142412040d9800a01540458009001601cc0498b331cba2f34290901481632a440588a80812737141e0956b28ba1a7c00081e30235022e00280550cee00462b486111fb2004402f800b0d561ab41b0808b0a560fa422496672719022e04986e280c328b423c892080bf3dcc0024055806e011e6b08008806f15a4308809f1ac24192008c5eb237a130cab5915c800b001401b805f00c2213c04585f1055e049c02d85f7008e3f04537805502ea00445c7832f058603640828d3081b3357c6be8db708fa07c42aa8f8280ab05dc61d404780c2213c002808b055e016c2fb81270be2017c01b80f9008e036402a40dd829a2eda06ccba10cfe1fac06c8b8b170604dc195868f17660d0c28340d98d1e2e84161867f0fca1fac38b87b701b20cac1a180dd2d8a276c4868d7281bb352c9fb8adc81b32e8433f87e30e5a1fac3db87e50e2e041c06e8d75121a277202acba1109e0abc02d85f7024e17c406c4047806e0014030808b05de049c27f805f179a0544512817b1742011c50782c300a905ee53a83430bbe33520a8cbcd1742197453b8a9d14622a8c5418a1b0aaa11f416191a6824f0abc2f8800b03ce54cc553817d0b2503e6002808b00c20abc2f8880100150376b3a8d2c81b32d2433f87eb0f6e2ffc19596c51869022e07c80dd006e0364030805f000a37dc6c0812701160cbc0ba81930a3e143421c8411171e34dc698888b105a5292045c1271f8217cc0f38e09258a54f494e8f190116340c008817b02a22e3a0bdc9e71b2a0d0c26d4151858607c42ad8f832c9a17e4397891105ed049e61e8b59183e304c6218977294a2da448640dd80be037426840f980be134206ec0d900be00dc06e8c4d19e633f40bd96ee81bb00dc02f80d901ba049c47c80f8824f001401b805f01b203745d085f303ce4b140938151030e19fc3f287170502190c5cd418783ce17cc33f87e50fd61c5c3db82810c86359ca528d6a82f744749ee94a482a32e84b558f32824f079c2f98ba11716) (ReplayFast.packedGroup 6 0x64ca5b414d80ce001496f800517ca064c0a681c5017a0b1c0b59406832700145f28677058e15840f1865b017a501c7969120830f17c435386a9061105ee01d8bf10f9505deafb85d482eb0b1c46f92ed029a45d40e2816b9e5a242a0b4cb3d03e22afa0b2d44706ea068c598415b8cfe1fac3f787130ea20dcc10886d503e2332a0a8cdf922790536163833d0a9a242a09bcdef1bf608346e040cf8f96103c02e40ad92ea319c0568b43179636e414b81f1213d02b679b829f1f6237ec84f8df9225202b455f406b993e39145b74067800a0b1c72d832322d2543c067815d00ce01ac111822b04b609540048639023a0ce41b388730dc2135208ec0050646543c8f39169009248bc1c6807125f253cc0a940c786725834357406b800a0c8c8b482c72a1e05740e280490e563cd42f78603237a07f489f863080cf0014191950f23ce0b1c0ae80cf22d2019c0f3822b04aa23e400480c7286237fc8638fb9214e01ac48880ad285d019e002832322d20b1ca87815d038a01243958f350ac6019c16788ad0cb5019e002832322d20b1ca87815d038a3cd4024872b0bd6019c3c98005064645a4163950f02ba0714024872b1e6a17ac9144067800a0b1c191950f02ba45a4024872b0cc6071479a811d045e17ac15b91e70206033c72d92f90d4235341c684ff06720d2c1b386a5105e46f421080a504e2454c0338a6f024e27b45e589cb1b71049eade89e880cf0adc03386850d061f9438b8137024e27148188f6b26c231c209bc6d51936272c66541279fae2b1465b4067824e019c9a841279ab624a4b108a3a823b07140248e5b1f4e07f208dd15f24e5041e45e95e7132903e630a8613017103a60ef81e505ae0ea206cc6771d721ab42d68191189d03363a9872f1b7902c68388bdf277a30ca03fc1d1047501ce1be88f080d30f44af382e480ab0a64575404783ce0782008c5e318bd00160028011008e3b6439a8609032201541b6884500b501562f880a305520a2c4894047808e0334023807300aa02c400880051d9e01a47e08c0328923444197807f1a1e340c23e8107171d01fe68880d880d319dc2f6861101f24a3202ac047019a011c008808f000a01548238fc1016201cc074836f00fe075ca008fdb00d103a60238011011e001402a90471f8201cc08e865f01d236b4652816b277903a602380732802001433b8011008e01cc0588055011e3f04823811b023a197c788850f091203a4a4994a903ae0ebc447849f2ce20434208832309aa16d478f82df0bee0b441f38f690d5904760478f42823728d461996b7188630ec5ef81a3282902c60238073016234644d8813d1fb903a66518aa9023a2f22058c047180501ce0088005018201cc372851f20a6189c0058469016101ce0238073019b0d0c6014073800a00440608073008e3b3c197953f180603a4066811b1b01041e1618106823729bc6818d1911c205944d841079a6a155c89a866f1a1d0336b6d8fc12a7e03343ef40e9800a004476780471a5501ce002807309122de414d4073808e34dc0238011018e0014060808f2a7e34ac0398c02818f141468c4073971e001400880c11ac2197c7e08168808f00140088ecf01d223e403980470236041c33480c706864f045fa8bf30cfe1f8c3f286950cba3a445ff411ba782046c3698b8a823719a473c8fd681f3220435040e9800a0154008407380220014039800b01d21b9423080b081d3011c67a8011000a0304767804701d203e41a18bf50cce19fc3f287e30cce57ac32e8bff1d222fca07cc34318162d4c4b793a902124d52074d5eb11f22362060c6770ad217b4308809f251a4b14a4180ff033101ce7e18008808f0044002808f008e0154004807300fe075c0608cc30cd23df2060c05503ae23e406081d700aa031c1a180e916aa16ac5a640e98cd2530c5ff40c786862fea060c0c119d63bba060d5a904b901fe4548f11091219dc257900910b20b643e082ad09f901ce02a800911f2011c32e807309fe330c9ff8d852b9219a488e8557264a1f94896964d075e075c23d8305111e1a840058677040e04342da957505b20b443e088bb07ce0eb4156807f084901ce77c807319d619fc3f287ed0e8e1e7c06080f9068630c2060c0c11b3e35dcac88d8e80e73be403980c7020e447407487e50fda1d1c3cf80f90686305a083c343169103a6333867f0fda1e7c3f2874701d203e61a1824481d3199c33f87e30f021cb43f586c1134e08cc08a84830982145475c901d0bee0d2c312967b05e230bc10494c2818f0d0c06040738686031a02ac5690bda18442e982890179011e97c85ed008d00460028055001601cc0088ed90e6a18240c881cc81b351246ab8d7913c2042400a40218cae239a008c0210022134202fc109093a1dec3d5904b03b621bc593816515ad0086002805500e6002c23080b100be19dc0c58b9500423eac6c081a9136102c628f9543035a189a02fc0050042004433b805f01b23ae43568515069602c44cd8b9110ca2c4cae582c31d9a53442858d3a8163008459995eb002202c472a8f491cba3cf4074865d0c7e199c33494c106a62d32074c65d0cfe4fac3f287e30e2e3a4458c9361128902c601080b081b3008402f8b33002217dc06c80b11caa3d2472e8f3d1c56245458087271566056c96940d993362e4458989c30cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c3898d6d13ca25748868934804f0014033835b071200140338025004e45ac9ca82c722e6538c72d84d1015a14ac27494ef00021caa056c00500ce009401384d106b60b1ca7181c5196608d411b819522e604eca1286b1167e031433185f725921a8427f808d011f3f744d8408d8d0a1fb43bb879f00ca023c0468b0525ca2c02046c08d1a424b94686408f9a2e023458140658cba023c4fb8a630d1a59ca013c35b058e152c2a286a1018a117a012c00500ce0d6c16394e3001645a496f80ad004e08dc012890f05560d5c11a4025800a019c013835b25be396c078813f0a1e009441e964719b1009600292df096a019c01380bf01e213bc26b849506b60b1c00580ad046e1874081833522e64c14a71828907e60e240ca916b19661fc420680df046a02ec8ac802503a24b241f886630a2a1a8c0328a6f161e34ac0ed8d3520961eb437a8fd11361019671193c90cfe1f943f687a70dea04a4032814f1f3e41dc83d908120fa418c13f81790b2e17f20a7c15b02c2076c4a3899303f101960a7853f00ca27d40b0d3ff03f22742032c13900ca0834834876720d503c61ad82c722e648bc0bf8e3907121ac42599646817f0b1c00592df015a0d6ca7188df2a3e339c2899183017d009e00282c700ce002c96f80ad09a20014163806700164b7c056835b066a538c01380f10bea22a4a43904481e3001496f82c700ce002c8b980f11cb60f044cc415b829e04e410580652132426c3b3909c829f08241078e6b1cd252b473641298a4207e45324027800a4b7c0868495058e019c00580ad1e4e45cc078810306b60cd4a71828907e6396c22d822f04621e547e280270776198c09484d7027e143c454841f192a23ec2e283d507ca10042028515017202ec0ad829502ce0584537814f1a55058634287eb0fc61fb438987b70f021e7c0b081651d19059e8468edd210e422cb1e876682cb26740b281670d361a4c56e416783f210f40b381db08f2066c49c8945101a252cb3e81f50c91059e23c89a882cb346c0ed8b2b157615540f888b282c3299423c892682bb24bc23c8a9082b70e24714819502a7148453781f914fe285cb42892c825348bc0bf80a104a502b61ad9173022648bc0bf80b3014238e41c486b10572180c2629004812f0d1c9de406b85aa009a033c06700d6002419181b3208634a44d84067800a396c056819303ca019c0ef830d00d6025c28f850d1b9a13d4450812906463afa094c0051cb6147c6e680270a1a0c3427a8419275613148be805d06460ec2093c2b71c510396197913d18cd02b600282c7012e0394056411d852e40ba072c00500ce04fc04b81932c5a04a445e8be500d6002416394ef27f60c8c3958677066e0d9435388a9259217d442b80a52a2609c48a98ff502a626c4b308c67033e50440b440bf9d5613a4358406b812e019c00282c700d64b742f6814100a2079408e405180a24b7a035c005058e025c03580ad8646157a035c06b0bd2176c0028067027e025c0c9962d02524f3c5f281d7058e396ca7793fb299a116c05e86631ff6107405683232a1e040c0d980bf1b923cdc63386f1136102fe0d98e011dea410c0b08a5a815b019c04b88bd01ca0b7425a84c5034d01ae0028067012e064cb1693cf17ca075c1638e5b258a22a49e0811d009202b4976823706960d9441d816f052a465405f96d714de01ac275833c80d73cdc1a58219066601ac1b981270e924d2459b40bf82de0a549e08ba11e1e057433f815b0fd61c4c1088165269633546448b670c8e02fa0b2cf3916ba07c4649415d9e1e19fc3f7875102de0a541b98a38815b00140c98067012e58b408e803f258a22a49e08be5058e057479b8a6f015a086419b834b133a0adc1978c67026e23d489e40ad80ce00149628097032622a4b16815d027e04a45f281d7017a0adc9e080ad14dd057604b8067000a4b140c9962d023a00fc4548be5017a267415b93c103ae2e847878a5b269604dc533411d800a0b1c72d94cd08b60cdc2eb8e470d4a13ca04bc005058e396c033819303ce05748ba8141106a4c140048167012e17bc0bb816a812f059c00282c71cb6019c0c981e903ce05748ba8141012e12fc45484cc812f064c0f3815d0012019c00282c722ea4c1472d8141106a50840b3817714de319ca008f37012e0cdc1a581650e9234d43458f190ea5025e0eb800914de2c3c15b940104324aac08e8ab1012e0a3434589031bb505de0f382b70a1e548c16e89b118ce06cc0a988f5033e40b20b3c15d0012064c0f3800500ce2f9496285ef02ce05ae191835082cf0adc2628323191a53cc537415d800a064c0f481e300ce396c20b85eb14b9015647a8054824f0d1412794bf288d047647a89751e323a2a088c3a302ed02362f2808c811f2a3454292a1152d019e00282c71cb6019c088816b02ba059c1118199011e0bbc39a8ed91d5e061c289408f800a0b1c0b5815d0222064c12a825904b60b74024806706e200240b381990cee023c1118289047a043c08e833909a200141b38d4d23ce0b1c33b8efb1cb6590c0d3882f0352169475c8515024e2c320d4c5b10d520c0a0d3c05d07d60ec20ccc2c71cb640dc085873c811f17cc0f38561011e03cc1ec416b9026001200cd41b0031053635b904a8223019c00282c7029a05740b58111032752dc002416b800a) (ReplayFast.packedGroup 6 0x127c25c869f237204fc81b81612616023430c859f0c12056c13491712706103a046c6791d721ab4046836b22ce14aa0b0c0050cf2457c26a80dd058a196c02b95a302c246142b98ea5029e007c0ad826922e2103c383815c82c315bc088815b04d245c42079635249e0576558938282b700ec5f8840e829f19e421d831a827f001400884b909fe1a7c24f867900b6457c0eb807509aa0374162865b0aa6015cad181eb001a04fc2b4883b2bd64f24460808b11f904fe002867922be07ac01f88bd1182075c162865b0aa6046c0888c79081e2674229863b0f3231246574011800a19e402d915f03ae01d426a80dd058a196c2a995a3075e0e842588ff1078607ac17780110ad2491c47c814f11f206cc09f8fc114de50046578f671fd904fe46e8e6680230014ad181d701ba0b1433c865b0aa6015c08d85b90bda04fc14a801102a71a640a7d07129923942008cde1036600446889401029e35548b184290d1e26320a7cc3b1b42384c64c401183661a143f287ef0f4e1d442be857f1ece377c1bd88d90022325a0a6c1b32bbe408c815920b0e1615c209fc23d0366244c05d813f1fda04dc7b3857d0f561fac34290711a225004657413f8366577c29096a71bbe408c815903514de06fc150834711b101d606e80050cf20b14afd83a100ea016a098cfe90253169ca7e40c5abd62304062803681bb001416286790cb6159c98480dd01e353f4a818fe881bb0014ad182c525c2230433c865b0ac64c2406e84d109aa0f04172849f097216140f495eb09fe062c0788af528c65254a4b846b056a04a4471886911b104a62b38607031e2252078c005237219e4162865b0ac64b840f493092b4634cc0789153013a028c05285190c360232078c2b72bd606cc46088d914de319c38489b081bb001416286790cb6158c45c8005058a19e432d85652612016c2c385852bf6134c06e8f9d279a57dca4b40dd800a016c16286790cb6161403e83690b0e57ec0f485650ac64b8498480572b4603748a98427013a029441a861b011a57ac46080f1120a3cea078cd3301c733d446c40dd800a0b1402d86790cb6161403e85872bf6134c0f48909028e159c984808f05c103164cd8f9a811f1ffc7e581011d4a103a03ec67905d61aba032cee91239015e002805728320d8c33c806523261aba032c005058a015c1b186792372181418d82cd0b4e1ab202bc005058a0b940e2867904760014162806525c20b940e281e5010e023c415830d0caa089412d825503ae46acad1867909a2134c296890924321a847e580c107e6062c001816f01f614f4100807d0ba209dc02b861301f25b7ca4a80bb01c610d40318395018a03748388d111445037634287eb0e26085c10982732289031667a96a7015a02fe8388a22815b28945368f090d1e537c533408f810e019400282c505ca079433c865b08b6071411296650402173c2e5825502de02b41eb966909a24e3c2878515011d02b600291b90cf20b14046408f800a0b1433c865b0aa60194172825b04aa075c97091ab2b464be40d984b91fe20e04b538a6f29920572046c6ad0316098a032c0050cf20b1403282cd06c650647f9831b0732019e2b48d6f0301019689780050cf20b14012865500b60714999917f0166330202dc0052b4653ea014c2b7013226740138d0518ce06ec47a819f1d85009e4ce868501161f94290898517d625c43d39088804b19e432d81d11f69001600282c700ce538c1ad8e5b004a009c0f2825b04aa3f7c1c493950052016c3068877168e13440028e5b00ce009401381e703ca0b1ca71825b04aa3f7c1ad838900524e5402d8877017618345a387f522e6002c3c395f10bee18740ca82dd0d4209640eb822b260a04ec144821907e60dbcb178901028a198c01195f709fe01947dd8fdd029a27aa032c67f0fd61fb43db879f00ca2704195893301ba59d44f140658e2608f4032808d03f214ec21a84590ed61dbc36b86b9011e085c10982730549023e3e38e9d011e04b4754408f841a0a9413a8ee0811b346c1958d1e80cb298c53292a114c100a635082c729c6088c115835b22e6396c01492190a2645ac277814109d22dd46f84029a72a4be4454916b117e240433b861a804f0094002806706b64b7c01392bb063243ea013c067000a009496f80270226040c8b482c729c6089c111822b06b61344454850f0332095c47d88f10712145433181950fe20e0c0a94027858e538c111822b06b645cc9178eaf208900960028067058e45cca718025038a009c02482dd0e560e34a1988790bd622a40bf4027804e0014163806729c600941ad9461015a08dcafc80a1038a45cc09d84d100ca17ac4548029011d01960f594ef121500a6002806706b60b1ca718025004e518405682370d0a1fac3898777066a2e8426895f9014250d499f85b922e20a549e781d722e64c1409d800b07e6396c2ba85eb0782000445484ff0a56521459f85f7011a0194108821709be00a40988e3b025e3c5c215838f1e2502b6033800502260b1ca718025004e51841ad80ad02ea14f490a40ad80ce002c0028113098a0b1ca718025004e518414a81d706b60cd48b9930505120864afc94350142242c0a291210ac6008c32d84210cc646f42fb80ad12ea2c3c0ce8d0313620d2412787210ef24d82056ccf50d061a1498e87e50fd6)) (q (ReplayFast.packedGroup 6 0x12a401b82dd2bc2582c9a080b3246900de0028001021612a401284b326e601f401b803b24ae099201bc005058a19e4000810b021a009403084b3096a1354254937300fa389c01b812315ee0da4ace804701864e0c0529498808f00140129261058a19e4000810b008e018425984a926e601f401b812315ee0c041b4834b2b3a06cc804823d05d221d471492132bbe29bc0a68a25017640ac81a902300b60cfc3ec407d8cf20b140e893472a0e370c04786b280c300040128047000a4be42f682c5021624240918af706d2020433c84b509521314b05807f1cfe444c02e82dd0f9648ac9c1826480b73ca480788d3148e537c5214055ab8a20d4b274025800a087415b8001021a042c33c82c50952196c01280550ad2502c984930b0e7a03dc0f59167010602740538f1122a614ac35585a700af3ba4714883880ab009400282c50cf20004254821d056e043408580552446267479388c10cf2015c07b8e7920123ba47d28f2a80af267433c865b1182116c4128305113e037202ac005043a00940d982c50cf20004254865b021a042c2b1889101ee02247888869060a022c15d4025800a0b1433c80010952196c25a821d056e043408584c51cfe00942b4940b26121cf47d58b33127e07ac02e80830dba3ba441c886d10c63bf44384025800212a40028679058a042c48481232c164be42ed82dd028656bc32d84b5043a0adc460810d1e4e01542fa802508b63ba444f88db11b221c202ac005043a19e42b18169133100060028057282e000201bc67901660dac47840298c1216ba00bc8c102c10046434815a800717bc40040018022195400295a3058a000c00b84d109aa122425284a7005200049708207113e21741828f0901b9000600886550006005c26a84d109120004014c60901b10006008801709a2122402b8003004e000400295a3118212340a48060804f027c07f88848003004400b84d1094a122426a805b0caa0014ad180012b1621a4182808b11c5005e001805b03ae0014ad182c5004e4b8406088b90052134c00b85f11d3d005e47c8cf5065e57ac08890711d0a005c79d4029800a19e40138003018222e40c582c525c20044b21805b094a129c262922d0051009e02d80272c5a22f40018011000a00dc24988b90a3e027a01bc05b279e001448480272c5a050c33c80110006590c16284a7098a00a6b15963b00f9009e02b80031c7a0014ad1875b0cf20044b21805b279e22e40c58027056e00a401b8b7f00aa401c77881551ec100a669995eb1182038a013c48b094e1234262851907d658ac04e816d1169000e02d8011000a19e4162800309a2135424584a5094e123401381e503be081c1778ea522ce027423a937a804f004400184d1094a122426a805b0caa015c00295a3017e009c4608164804f0014ad180110caa015c82082b700b6000c26884d50912129405f848d029206cc9e780fb0bb218540148027268200fc53781bb0e12319a05fc8c103660004ac58089113e546c43495c5060a236441b400380b6075c0088057000a568c33c82c5000603140f281071172054426980bf2bd217c47ce94951976525a05fccf52bd623e408880be82a3077c0f2848b094e123477b84c525f23a948b3809d2c560174b0c87ca820f19542f692c52019031608380051212016c001962d028622f433c8011058a4f3c45c8493094e131488980c4820f004432a8003000a242402d8679058a054437188990dca134c30a882f020e4794aa1415180b64f3c00180110caa015c00289092c5a050c45e80fb0926176425384c52bee0316b15807d80ba235c1fb4003800a19e400886551212000cad182c525c203142f792f926ca237c7ce86391fe2152c14a807d06962304029897b26be26c2062c0570022016c00282c525c219e432a89090006078c0b388b90316568c0f482b715ee0d2c0b4882b018a33d469995eb1182038c5bf8c6700aa05420b4cd332bd62304471866511b1059eae2959724a248dc30986c71fd5018659982b70366059c53794011a5626c463380610cbe200c58741679666022c2908e7b27fe1c344b8416582c234ac5878d311a6a29bc63384a118050586af593c91f4a57ac9e48f7b11b214840ed93fe82b757ac09fc8cf01bb2364471408f8fc20c6a046c0050cf204fa008c01109a2037400282c50cf2196c2a980572b462de402d81d722be02342b4808f02a60bbc29e8ed882a757ac47c8cf5065e044483893a51d09044678488d8811f13446ea81d71212134c460962d03d6048c006803f105e058476c86090a8a18dc14a805307c226b2046c0050cf2016c8af801109a20b1432d8b79011a134c06e95a302ca023c2f895e91f3a5254a4b408f8022134400282c50cf2196c5bc95a301ba016c8af816519ea075c0c5808d09a6154c02b8153011e57ac47c88d91445023e0f291b90cf2457c162865b0ade17b403e8111011e056c8b8826882cb001433c88c1117a15cc09fcbe9027d058633c93c92bd633d40c5832f1eea3a1494e8f3b136200dc8b0918f00bf017c58b413f99ea0cbc4ce8f7516fe312463389b114de1d4c02a8749103104c64fc89fb123a512c5034069874201a2046c011000a19e416283a101ba01a2008c0050cf20b1400891c323720c040984075814250e2008c07509aa015c00295a30cf20b1402d915f0022) (q (ReplayFast.packedGroup 6 0x48c16c82dd0b26163ca2b85f30caa2de40e98f27056e2bb403f8e291d460c3c506412380160c8c62987cb0ce22e4c4c78b711496329c65881711951047e267811f05ba042c4cc411f80160c8c3388b93093e245c0f481e305ae146441581010276263c5b88cad19564f8c65440fb80160c8c33880fb099e2f0425a811192f20b9207dc00b064619c462984c7009603e47498e9b28a245dc0a588a501f604442f783d3240647fc8ea90130a2a046c2058a0d124a293c9a98a4c8237221c06c83f90a39044600583230ce2131c088804b85b2012c934411180160c8c33884c701f23a4c5c9945122ee229407d82b7020f38a407fc053124d03ee23292e081f3423c163926881ef11149e840f5a6e6046a079c5110aa103c6080853681df03bc14b91ac81df27fc14e8a9e81cb416c82f861f2069030e2858e1a80ab36c41f7933700a902fe33a82c5237202fc0f1926081830b1433a80c12372042c061926081c740949e840dd8d9a14741fa80d988ba3f8c22e8ec11e61032e50285e50bba280a060c2c5018246e405f81df24c10316ab08a3281830b1406082e32c5a030e88491c526820c540598122818358e405fc0bf2a060c5c88440bf862a0c4cb0d923481733a747a7824d1ead02c6347868b12e502b61e487ca811f143c244926506a902362828cda81170dc47e140898bc63482043c9a1131d009e33b802680f701ec0004081903e000203ed49b0001019e4858146802300340084061a78a1aaa02fc20b2bbd016e14282bc80af19f40004055aa2618d201bc50d09ed00ae03a82bd04cd00a62cf80ce8023029c043809d015202ac77291530021005e0438010802b22441d440118106015a002d0352046082480d400388b6027415e95d08003001433c82c50002000c72d82cd06c650643058ff3063607ec227806700fa001433c80010006396c16282cd0c160d8ca0c8ff3063607ec22784d0800700040028679058a0054001804905ba004408782cf15c2006c07a802b24461e1cb05401185ba012457a8679058a042c8848fef006e4d040e1836b20123b6430591670a5614443ad83de8007001400a8af500020b140089639000608048ec87348007004426880150006005c2f88001002a00446a680050cf20b144849235000656745c28f6d06360d2ca2c93c911823b643048b8519ea134c2a293e5052a495c01489b114de3a1494e8f3b0a5e076c02f4029a7922304af595d714722124584852f12f5005e1758ed880070014ace80150022000433c82c512122e14af48af500063594721816f01960ac405c4003802a001433c890900220004ace82c5246a0c6c1a58b851a9a456c32d85630112237c2a98103118217bc5c28cf509a614f400186ab052a164c2fb83af002e508494e8f3b1a06126c3bd87bb0b7e319c601821b12a255845934017abd619749af881b19ae19fa008c005002a0b14008873523b2001400a80110e6a516416280010cf200dc80495eb021a042cace80290b6a016c46093c9027d004600080050cf2005457a8011040212a48e14011800a19e40008015058a00dc085814f00b60d2c02a900909c25674008801680b7043417785f11c4e12b40e89506802f57ac9e480171a56348c32f88c103664ef40588aeb149210a464381db027a3f4a008c005058a19e401b9009021a042cace88df095a12dc32d8559112223040084055800200141628679002a57a497c949500aa131473f4055800a19e42f784b5098a01740e587ca806f04340858e43004b17a422d8704802b00040028679058a009402d801500920b741678ae10aa615a42b0808103ae134445c8152802b0014ace805b000200946a681030cf20b1400a803700c24984197830100aa23e403e93c11e123c045378fc118ce3a5c34e829f0ea220644d8407d9172520c8ad85a680ab15a4b33811f030100de01284d1000a0b1433c805b002a44bc0138001004a353445c915b0b4e4764a4140278ad2009c32d4015800a567402d8001004a040c33c82c500aa00dc00a93c100c223e403e834b1e123c045378fc118ce3a5c14f80e480fb19e418d80ef087501862f985611c2a164200ac005058a19e40008025006e0154ace805b0206242445c8ecf246a0c6c1a5806111f233d4af5811120e22dfc6338d0f053e005453d406191f20cbc67a95eb022248946334037800a0154ace803700020094030405b804a00040028679058a016c02482dd021e2b8407a960a80b70004012963900b601f410082830146484a03ec00500b6000401282c500fa1344044d6390cf222e411d8d650be62dca03ec0052b3a00dc00080619a9a0b142f6867909a2242435092c5246a14f48ad831b0d56581407c826701a609aa02dc00500020094b1c80f100ab0004002959d004a01540308d331182353408184d114a6016a030c0050cf2000402a80f5058a03bc18d88cb01e63c9cace82b711820094b1c8d4d0ac63ba409881272bc613443f895430119015600080052b3a0094087803d00aa049c5378c4b0159015600080251a9a043c02580551a660014ace88c10206134445c805babd633d478185271a05011e0cf81a3134d00de0438083013a02a4b5a4025806e0004012810d0216001433c82c509522dd4041809d014e02a48a98123010206bc15e887505ba277c40e40378002042c0028679058a) (ReplayFast.packedGroup 6 0x245c1df83c715fa129c00d8866800f001c008402b80ee002c191800d002219cc17286590cae16cc015839b1f7e507405b8fe6805716cc8ae82c9098e4b7c005849f0256017434f807908de022c946802b056e38a42d4805e805700ac185805a811706cc0a540798d3e120203bc00d002201dc003c0070b660b9203bc00b0646004400680790792003496f80770596133c32c801100160c8c2d9915d17c203f416480790ce602bc06d808b2c860fac0098094818b2a3452380c514f1025600592df1ee60adc2fa80990d4214f480e930f1c520372045c01100160c8c339800d00f201dc05792df0596133c32c85b322ba2f8407e81250592590c045823b07d6004c71380e104ca025405181ff020d038613091c70816037640286cc81b74b7c00587350c123b64b1b96d8815f4b7c267800b1d25023e138854f2c761f2a03cc673122e2bf4a2881ff052202dc7df9388807303ec01c8c7c8057556c8ce901d0c22370c015405b8d6a099c069805a80ef0034172405fa33a58dc9e8401d80f2017a00dc0a91fcd005e32d83a52839003673f82dd00160c8c03b801d001a006c054810f03fe12cc90f801680ef479c16e82d900160c8c008867300ee023c447810d20ad023e77f8e7f1a9a133c02e808f00be02bc2a78fcb0ce6243c6a692311046196c2b48e7f245617d41328289063902be6a68e7f04521f2a02fc00b004a0fac3e5805f1f95023e2678d4d1dfe39fc03c808f0a863b62047c443015901e6005862f0f960faca0d80b70bfd01de16e845528b9017e15b938301c2039a012c0b723a5004601280a71cb6002c054836d003604940068077003a080c04e81af0096002c19180251cb60074101800d00ee017c16e84b3243e004202fc09d014e06bc054836d00360494006810f0097014c4084025804a0b7416b800b0646017c02580790c0a1a1c889808f0102527429c805d015e002c26381b32c5641343e5817b01b6042c9e886290d4212947259185028a014c1c080f6815f58bc9fd408f804a0b5c00583230d0e444cb15805f0096133c1e48123027d01e601282dd05ae017c025800b06461a1ca4e91132c56002c03c849f098e017405787ca80f3444cb1584cf02460172032c0651dd201564fe89fb13de27cc6e789f0804b01540058323004a39fc03c953b25be028c050849f06da131ca59402580aa002c191805f00960374343811b004a4b7c09e86cf291a14e40478146827b009496f811b00160c8c34380dd00aa127c057410b8c5a1d5a057d48d028d009608d8db108a6002c191868701ba06cc02a813f00be012c16c91e7021a042c2598eff0952009432d86a105de492481986291c522f8caef85211c6605340e9814f259214548ce834b027a02ba0a7cf7727610536a46800b25ea569c0a3c0db2025046e00583230d0e037402a813f00be012c0a3814d0f9612c4177814d0f964b7c00581b30d9e218429c808f0316046a0a6c3ed1dae1a7ca4f414785b23bfc88987ca81bb015400584c70645036e03a847080ab04fc0a392df00aa01e406d80d7000e00eca9d8077001e02840a180dc80ab015426740f5a62e467202ac0f5027e002c191805f00961a1c00583c900aa1a840e587cb2472252202ac69f0a9201543e540f5827e017c07a84cf00be17c4177804b0792152476b87ca828f133c005832300be04fc02583cf1a9a0fb473f868702471f2c2a194eb1f9503d62f8803b00f20ac413640e7816e586202fc04b00160c8c091805f009a0b5c07386872479039e02f82d702460134025800b0646039c0ef882b01e9039e0058323009a19c4253922280bf012c091953b1dfe0f240058323098e06cc172888f209e0494237805301ce3a2484690af00be416a09fc04b00b903d634384b1074203d2091c04b00160c8c343813f099e051c16e962b05ae444c02e87cb1f961f2c2a7854308a6413433d86af27a2557c029834b088a186c9c185ed02f60e040914147827e012c0a692df028e49b401d8079000e01dc05080d7001e050c06e805c828f012c09f800b0646133c629808d0cf6051a0a6c4cf00160c8c34382d923ce39fcb1c91130406051a0a4c65f0cc229d20a3c00b00ba1f2c22985430a9e3f2c9e8925f2abe11141a5938301c638a42f6880504f2048a09fc00b06461a1c02581472c560b5c88984c7027d051e0058323098e1a1c0258147093e4b7c0a4414babbe0a9c82d414980ba314c0a487cb00f2028c050836d2965052623b87612025051e0058323098e1a1c02582d9222639fc09fce4d00b904f607c91bb0263285c08a8a7e8097002c191808d0095049e142919c8247247449191151269047e05180a1116103ee14f815681ef24944958f9112610236b4695ad2339012e0058323023e03ec0259251011a0b74a2b96e301ee038a046c00b0646012c928811f01f619c45c9808d0a8615249e888df088a038a046c91703ce07a4229800b099e127c0d987f908de523404694b311060d2c718811119360e04057d5df125a02bc49141118366014a07cca0b022a28f2025c00b064619c407c84b5009503e60058323023e03ec3388b930222131c2a185490a9e03e49e892531c62048c2c48fca8247497c9c88fc51c52473c0298064822319c42678bc10221047e73f962b2a76245a07dc00b064619c45c98c5301f649443e5811f098e)))) (q (q (ReplayFast.packedGroup 6 0x2744b52810f128e00bc0aa89d6805f07c42ca808d214e156c2f8809f0bee03cca5181050f661ee414a862d0f7a1c5410a90af005e16f204fc5f10ce24674355809f01f60bba087c29703b604fa07dc07d233a19c43558191000e039e34f86e128c62322066c33f0199035e0f3965e810f131c04340c586421a22013c0bd0512009a060c4cb021902ae0a68106814f0d1ca374057863e0302015c5ef2806059c0154023813a029c055880b1dda014a005c057155603145238023143a24d4338800b03662a5c0d180d7150a001c5ca94c481af0314523800b152e24d40d28023143a2a1408a80d714f2037e486810927a9035e02b84c91555031602b92751555008e02b94551555002e000800b004502de2b08eba816b0d1c7b2400d83d212fa005c00d0016000403d8935098e0312005c0b50996002a05ac057155502b618f84cb000d01be0d9816c805717bca01802b077e05a2016c02d00de039a04fc6a903224c5c31940898d1e4f0467c86610e0649ac8fb4061803a525a02ec0891a3500ce7d88e77025a3d82015c0b71fc1003600680008047132c07d400d801a21ec28f809f099622e4003400d8dca147c006954300560184000867124be557c01986290c5a11b444a8189004500ce000800d01fa132c286851f2a8600ac071858300c21a842e184391156001a015c51f0a1a10fc22286d08047008c3648b5e801b00cc01580010a1a147c70f80230ce2131c265807720260034087402b8a1a147c0198e1f275a00ac80180492cbe0002019c00128ee00cc28f80b4806700cc08980df01ae000426384cb18a602b402e41138306008c0d740618a3e0182019c0410046147c286803309f213d432886af0232045c981923705f500ce28f803300c34f4400040338082143422592bd0a3e557c00040238dca147c019802310fa02d2011c02300c2550a011c0330046147c1ae80b5a4be0002030c469001500ce05a851f0226143401984388047147c089850d00c2053c27a80230067510400040238a1a1b949b9850d0a3e044c030814f09ea108c011814324fe02840d586270065053e32884910b021aba030c51f0a1a56bc27c8061091e112c9b98422824b1b8431b40f799da11d2079d67525f63a52020c5ef258a06142f780f701e605dc0008041029e05d40c0817f098e04940298187131e0f744d54125a2ee049497b867505fd061e02989a2830b05dc00085ef029e03dc07981811dae041c86f41818bde23b433984c715fa49a417e816882ff000407b951f02ee0e7c3388e4a81ef00040a780f682f73b5476884bd1d4105de000814f0bde03dc2c540f3aa2a1632020c14f02ee05d42f78ed30b1a515c2b28041081203cc1e541799dba3b8c1058e1682ef17bc17541758a96237a07bc64f01ed05c611a942d256505be7d0820f1f6105b66ee946e82d701341e684c92bcd05a64498fe12d020134913416787fe5a020b2ce811e1641220b0d55b21e1056ea2a800082af517c9ae879682ab17e414f85a282a720ec0464151a83e2cb42f28da88233147c08b82930d5d01ce10286771fcd016e8418e8d02320a1c039402f805e1c3c02d410f821e01248b4414f899600020a6c4c90001052e0d189b4828f19c49e892450d5904fe42a908882333a3408c8e28827b3d44717820b1ea9036e06d96968257068c1a387510e020dec7d9938682531794790947f2251048e01d8e2882430b74029411b8caa195c08040b99c1e02e47a640b78ac219cca0e90f1016e0a441f593888233009456f410d800203f4083c31f000d03f643d800081ef515407b40fb800e21ea07bc0070d1103be0778c9714860a6457140e784e608240fb40dd9322068464540db8342067c64740798ce23c3403c925e8123000433892df05ce0b94190865705960b2409080db009616cc06e85af1aa6185c070809101ce4554027805300ee2102073d2df05ce000433882e50b660384048832120260b9c000867105ca0b2c090807700a50386202800681230b9432b80010ce24b7c1738321059216cc06e85af0c12354c165812101b6012c0038961017a02c41e284c909960ffc4db89a7009e1424070969f012225ec15e946f1c52577a070c9a712c23dcc05891ff114e38a449195df28dd03768ef805e80970b24165832105a2459c04e80a7015206bc8a9826f06da012a06dc00707ce16ca059d69124ae18e2057c997081d02562f18f58811f016c3b283da8117028c050836c80f30634375405b88561f5a01ad1270eba1b5c93d81db006900de01b805b127901de0c1818524bd005e059801680b70a7c14b894e806f0a6414b898a803b0e9c5bb401b8a6626fa00cd317050a005e05082bc8023097c15b400780160c8c0088007002e15842b58019009a0f3200cc00b0646004400380170ad60b5c339801b003258ea00dc00d00160c8c0088007002e19542b0801b09721a7c263962b00ba1204726401785ae19cc7258017086e43c405b963a8037001c16b800b064600443399323099e001c16b800b06460044339801b2c8658ea00dc4cf000e0b5cb15800b064600340088673086e196c8af856b0036017433d96430f96023c00e85431d7240740948037108e03541c082be806f01743e585490a86002c08c402b8a8a49fc01b401b8e6a18248e485b0800f002c191800d002219cc03b80070056) (ReplayFast.packedGroup 6 0x8e03b8446803f036c14c804a8037519c4fe40138366002c06d8e48801b003400080fd063e19c406280ad036602ac00986090e6a243c98785b1021a101400d875f008e01844bd401b8026182400080fd063e19c4055800d003603144878735261e02442d8810d24c618dc14a8d4d26ee20ec76c844d10ae1a7c05681910a5616bc32a84fb0276040c1a593c1124e2f8caef81630dfa1bfc379874f02660de407c4013803e0434000803b003619c44308e370132103c0098b76803f000407e831f000e000400f86a1001a03f433880ab121e006c29c80230062536c16380811cb64b7ca0386e1003a01a41c6803d081d00c62ed800101fa0c7c0468671018a02b40d9801b0a7200347d5803100820014774804b810a01b2020c0010ce214e400d8fab018a230407e831f172a02b405593c1004600344938bcd00aa577c0a48ea3026251bc07c402b8ce2065a00fc00101fa02ac05685130d3e006c0008539001a03f433880ab121e05c40868041063e518c04680c5015a06cc01193c900b20b9416580f3003e18e4901951b23aa57cc8098515081600aa00fc00101fa0c7c3388b95003602b400680c524da101c027804b003e042c71489270172015202cc023000214e400d8671018a1a7c0b8810d008203f418f808d015602b400682d92ba602cc6a68efb015e042caf180648083000433880fd0156008c00694db058e020472d92df003a1b840598d4d0dbd006e0008539001a03f418f8671018a17c4177864b013e183430780411086020400d826b0d6a01fc252890e803717c4000800d0c9620ec1778539004619c400d84b30086243c6a68573059d006e00082ef001a14e407e85f10c9619c4062831f004620ec04f860f00820ac40be803b0c1a210c040807900ee042c2fb815309fe02b417282c1059603cc07f875f00a602c409e8059020e006c20783d51ece19ac32f8555029a03ec3ea84990ee501664ed898708ae26442658086808317c431c826d04ce48ac0764023801a17bc0118a510002008c00685ef0c96220c306951f0ace164c8e582b1108605f404086b48047000407e800d0bde164c7f8831f28b20234a8f85670cae154c33880c5008206cc8e5817100b20a54a8d91d51106042c43b85f701a6019c03c93172026008c037875f2d32014c4b2806d0bc2086c2df87c30e4a3e0484a820b1ce501be0d980fe804717bc2c991552a3e195c2b38067018a01040d9831f1f2a1b6446f8eb302e6528402093c10bde164c7f883af2a3e154c0d99459239611541f98023124e26b44b2875f01d6006c07d91790ef61eec2df821b00db24f40d18946804706cc011875f00da01bc042c19f0ea901be123812f1cca110472c406d81ba07c40cf8f5c804706ccaef805500463b14297816520b6032472b4067a5be0cf47ca8d1480b3000407e831f001a17bc2c98639080e001a026c65f18d900c600080fd063e19c406291d50c5603d2015d3c1124e052402a8a39179a00ac53f8bf9142e055c54a402b958651ca007c97b24822552004c00913a50036000867101fa003c0064023804610ac8b74023a0aa10cc82c400f809a0b5c1d080c5020e1324265840702d6079c0f1858711be1a7c31c85132a360ea2006c00f001a2fc4007800d0106043401885f1279d003e0008671018a03040d9400d800203f418f8671018a008c042810d0992132c006846b001e0164370887700fa220c04f962d02850036011810d000200ac0068059831214a492f400d8046021408680310be217bcb1681430046021408680310be2176c00086710056132c29c84c901fa0c7c98280c529b6050400688bd25564ac41a58059081e45c4a94919300ce1a2c0368f2f06920184037406da782000433880c500da197c7878097011e2b6ca378b04812f3164a378d06811f05ec8178243204e40a425e8f8a80db34245838a67023a317a033c5db2d32377c693865f1a3e025c6314059800219c4a6d8023021a14e404280310be24aac958834b005603f418f92650282003445e84230bb6135c98282d705ba03141ea801d080a1824092829500b23b6428a84cb0a72132403389ad136e269c345809712aa25f44bf866f0185019e0878061833e068462e40599db2145426584c927820164787806119f24e6462b4061821201840cf93991c3a3d1c0478f4480c32d749a98c5880b33b6428a84cb0a7213244d689b7134e1a2c278897a8063000407e82d70ce220ec030402b800219c426584c9031602043c985ef0be2019a007c0010ce2062c04081452242144c00782ef11be488a011c02301fa0b5c04080010ce2536c18f8e5b067a071c00380010a721b8451b80e705dd008e07e82d700020c7c33880c5021a008c00e84010c121cd465a81468047000433880c501fa0c7c086807907e60b7430e802324da00fc0189171292e4dec31b85f1226602ec0458eb302e6036428e851b1d320164216827b0e85008e0008671018a03f418f810d00f20b7403685ef03ce00ac0f181e90b16023408d86070152008ca8d838080db000408680fd0ce2031418f807905ba01b2087cf931ca604b47a0410592aa25ec1a6809680db132c29c8053135a2584058806d00dd03ee0a5897c80df25ec03789a681e7570c198925e80df1424296836f034601ba017d275000100264c1895903e200244ec89d51052)) (q (ReplayFast.packedGroup 6 0x3fc0d98b332782014c7f6805d136e00dc4c48c9b01b61a2c3e84013800203f4190815b0ce204345ca82dd081e004c0298927006600340ae838101aa03da00cc0f9118a28ea009c0770e31000e017800318b9001e09a8f1480070034000836f0006001c00982b7004a035c0f38019016e46747e28ade8027056c003800300360dbc006800100f2004c046803d10f6013c02b80411c520b7472789a68083000400686711fe24944020891703d2047c8a94041801a0004338807112321fa201ec36f0365004e1b78001000601e40038bf9003619c44d388ed01564f0467c803d20c2004c0708077036e38a4809809d05ae078c0f4849700e900f60008eb70c32003436d8ecf02a2158419f868f21e201cc2c7847b28d5004e00088ed0ce2418407081211c51001e001801b06de003400080fd063e01e400381d705ae269c009812122e200fc8a980a3028e17dc01e802700cd00f600080fd063e001c00d8003001a2fe4347833f01564f040eb8cf90cc201045dc8bb3012a2ed2019c001063e476c0b0808c802700341b7800317f2000407e8007134e0b7418f8079003601dc3e98447036e028c04590f121520d345dc829f0065002603a9152800f000407e831f0012023400d836f000e004c0118003006200140558bf9067e00347b380db0bc60a7c0444031801a000440b8019050e4672009c001063e0234001801b06de00343388e290fa60adc01280170032404c8ce8adf0c2a4dcc66495e50815001e00080fd063e001c07e82d900120004338801d063e0234055801b121e4ddc6a680130ae63854836840f148a38a2009c36f036603f4000831f00120234055800317f20cfc00d800d002638a43af82951ece036c2f1808880270dbc0d9800101fa0c7c004808d0036003401d9257000a581c4c88f6700ae3ac40184009800203f418f801b06de0244004802324ae004c023400981fa000418f80ab00060dbc00480610035004e000831f0156000c1b7800980be186448781fe8007000443d807d00f600f4102801b06de003400086710006012400980090fa6205c02a81e700b633843af4055858e00f4000800d06de002402a807d102e4e0c055867100d2033a02ac0010ce20072004c01b00260a7c024807d007a0004001807b040a0dbc027800900aa008c0cf903480ab01f403d82051c520b74019807b0cf60002009c04900fa01ec01e820506de003402a80591b3e2a9c0f3803b00250166006801b00fa01ec01e8205000236945dc81f100aa427c0018da913ae19c4478834b06de016401180db204501667148e211cde0b748258f550f4a04b439682f080ab00f40068da5003601ec5dc81f113ae000c000807d040a0dbc3e98025102e038c7868fa9204604bc737404f954e079c0914049800202ac67c807d007a0034338800311e20d2c00d836f056e054402a804e8007000401e807b1cb60204163801b06de003433880030bd649442b18fc50d420ebc7f884b10cb6075c16e81e70d8e13fc67c82b700ae2e54a5986611ac60d2c032877b0efe1c4c3a883791c6a44344ac400380fa01ec01e820500360dbc00680031766367c6ce81f1053e427c3e98f672045000e1638049067a396c03e836f001a0004338805900a20794001800100b202ac289937280b30034594805880cb3694595898515de360a02cc00d0036015c1b782b7007a01ec0d98058809301f403d803d040a006c1b7800d04560adc59481b30092015c02cc0311b4a2644a534057853e0a5c597403180360dbc0d9800d056e000481a80db0096076c018404983660adc5d98d9d1ece03bc8d7403d80f60b1c013836f0366015c32a80010ce201ec02c89a700fa006c1b7800d007a0adc40b8065059e58e402481ff00c1019632a8e5b01020b1c00086712a1e02440748806807b1954000867100f6016403e8081007a02448788437074a16bca0d8f53080a014a01ec2cf2c72012401e81ff1c51015e03d801b00fa0dbc03980fd00ae0b740d9806124ae011e023800480c30dbc0d980470ebd015e000807b0ce20dbc02c82c7172a396c006809100ae0adc00881e50d422dd416a851280af01ec000867106de269c07e8061172a019402b8405022101967f8811080af01f403d807300020dbc4d3801b0ce2015c07e85b10bee02440eb808100c22e5400680650046019e02e94a71a4101761b7805c80cb103c38c805280c301ec003405d81b63d9c3e4969880b3396c16384c9000e1bb202bc01b06de003400088ed1d9e0adc0a883350696015402780ab19f1013e1a3804e80ab0dbc0d9868b1b525a6414f8dd8809f12549e0866106de44f400f87f280370dbc00680010ce2002c02a8a9302b6285c02b93c119f2198443d804f0ac23b3c36d89fd0036032c54a834527d24904345877d17f204a467881d70121013e02b8cf92782056c50b80551526003400589271522178c0278bf9058e009c54a868b068e41cc23e8a7e809f178c330868f067e013c3ed405782b6285c02a8a9310a6000433884c914fe001c02b8ac917f1015e493836f067e0d34a2f87310e96577c1ba40558002165402a8a17063e02fc02b405586de577c0d9892705d200043388b9502623e62027c73128be29fa020c68f19f219849e0805d2482033414f8da4800703a40a08002806342243d78715042207c45b283452319) (q (ReplayFast.packedGroup 6 0x3f41908007002a06cc00889270006004c4bd400782b6000407e80ab0012005c00889271c52001c1438126800f001c00080fd021a0c8400181b30022249c004815b0156005c3af853301f611f4330800d1c52009415b8295278219c49c1801925be11cc4b2969d001d006608182d9093a52543bf840f00d217cc095897a800f000407e8321000606cc00889270012056c05580170ebe14cc07d847d001a38a49e08091017a001c0818f5f2d321a2cb3c896100fa33240af8178802f000404680912c72006a008c009000203f4055832102b6000c00b81b30022243c0d080190ebe023400dc1ff261e556a00cc009000203f4190815b0076005413282890009004600080fd064206cc00b80110012056c0868003001a0adc00c82b70036068481a401b80720a6408a8aae803300043388b951f423ec40b782091c7e3ea49368ff1007610140468fcf1f923ab47e685950069005e008800101fa02ac190815b147603e451e95df01bd0046004800102b619c407e8b9501564f041908003001a06940088017056e006c0d98be3003251bc6e58dd9053a0edc4f7401b81263f1406540198cc237946eb4017800203f419081b300220024000815b01fa02ac9e08003002e023414480190122099400d82d900860e3419e40178022000c0d280090002056c07e810d07e602ac9e0801700364b7c0288103003a29c454186610d161774053401d834a000400e85350a2a497c1a58a5f23ae1dfc3a886f706f204e40998115204600b480d401d8f361e7438b86f323ae2dac099401b834a000400d801d0f361e743d187170f0a1d441a383750696497c28a801f069a284c4868a10803f282451491a5144d0076000853b0c42377c1a3816c8037069481a40178006002400080fd01564f04190815b001a19c414a80170036404c28a809b2731006e0008321001a009414a81a50ce201f4028801b11e2038c1a5851506f207cc29a401ba5be040c0008321001a01f49c182c7002a0a540d286711d9e006c12b86a1018e0d2c1bc87490e961d3c38b86f30f3e04cc29a8b6b0a2a128c67893d1075e1954014401ba5be040c1638295066e0cf41a5813b06f21d2437d80b4802b003400d401180060694004800101fa02ac190815b001a004400a94a700321d7c00dc03100fa205a00cc001011a0244b1c91c6802b002400080fd0642056c0068077088e1f4c0db8e2901a20a241324011853e000c0d2800101fa0c8400682b7036640d2002ce2900460012004c011000203f4190800d0012079c15b80330366005400580db1fd9005600080fd064206cc008800d0012079c15b803305ba056c3388b950156000c00a8fed00dd00560f382b705ba075c9e095df003e012c29985e51c6a577464d80fb0cc211f400a92512d321a2c39187dc802b4f041d781372699004600481e903c603f401982d705ba00040ad8671021a2e54190800d1fe210148a9925120c2027405180a1014a22c443582d50029002607e82dd0002056c338810d01564f041908003001a0044031803b004645c4202803f0012488c21b899d00360064aef801f1ec205647784019803a377c0a48018803b529c00e8ada803300043388b95124e2f8ca378018803b0a6481a401b800203f405593c10642056c001800d0016036c52c91191bbe51bc64e8c9716da1c44574400980223fc40868405000203f401f926d26f6029405080a3013a45c41908023007600cc16b82dd02b619c45ca80ab2782000c00681df001203a4186801d11f2006c06d8a5900420b542da861b11e20d2c013802b1f2e038a015c7a30ea23c1c1ba4027adce3272010c00d0002446c5f3946f18c900760008671242e4dcc07884e92025006e00080fd021a4dec05280a1014602740ad8671172a02ac9e083210006006c4bd81a1009a003447c80010ce2039430d80210b6a05048098af90a2a3c24124401b801a23e4001800101fa04349bd80a50142028c04e815b0ce22e5405593c10642004c49381492bbe039430d80210b6a05048098347179a1454a3940138346529a004c0111fe20434202800101fa00fc936937b014a0284051809d22e20c84011803b05ae0b740eb815b0ce22e540558003001a00ac004921727a221ac2fb843716ea040447c813b0026198400d801d18b6298c02e94a6803b00040088ff1021a101407e803f24da4dec050800927a217dc16b8671014a028c006886b11f2000c0ad83210156075c0119171172a027421b8b7505ba040409d80130cc2006c013897b0342007462c4027801a000c00080fd06424f442fb802700ba577a013c01d294e298200ec51720b9006e00080fd01564f041908003001a036c6cb8c651e0e51ba009c01b002626ea00dccff19f6297c3e48c568027351c5cb93e31a79004600080fd015619c416b806901fa0b5c16e800102b619c40868b9501560c84001800d002600741f380270036077c0f2801111f200bc01b8e5b00d500de4db80b1020a2592017c00101fa0c840d9867105ba056c5ca80528023000407e83210366006c0ad867100660b745ca80ab001a144c350922d00220e0407f401b8026006c00080fd001a0c8415b803305ba06cc1c0800101fa0c840d9815b0ce22e5407f401b800203f40ad82d70ce20074013800d2c5a0c8415b803305ba075c5ca80ab010601145c085f70366) (ReplayFast.packedGroup 1 0x4060800d0006002c004800101fa02ac190815b0366005c06d875f002a0012001c15b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36414 : (runProg 6 (evenMask 217) (s36414,get4 s36414 0) p36414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h102 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7343 u28 28),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5068 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1849 108),(R (R Z5539 u38 38) u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2852,(R (R (R Z6563 u28 28) u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),Z7521,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z5625,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6854 u52 52) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z436,Z4636,Z7824,Z436⟩,⟨Z1372,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1372,Z1372⟩,⟨(R u62 Z2351 62),(R (R Z5714 u38 38) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,(R (R Z7029 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),(R Z4830 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z5452,Z1640,Z1640⟩,⟨(R Z2586 u52 52),Z5817,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3716,Z7179,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4014 u76 76) u107 107),(R Z7413 u28 28),(R u65 Z31 65)⟩,⟨Z1046,(R Z5102 u84 84),Z1046,Z1046⟩,⟨(R Z1919 u102 102),Z5559,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2894,Z6736,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z320 71),Z4406,(R Z7590 u28 28),(R u71 Z320 71)⟩,⟨Z1203,(R Z5181 u84 84),Z1203,Z1203⟩,⟨Z2161,Z5647,Z2161,Z2161⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6902,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4754 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u90 Z1433 90),(R Z5283 u107 107),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2431,(R (R Z5735 u38 38) u102 102),Z2431,Z2431⟩,⟨Z3530,Z7054,Z3530,Z3530⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1695 65),(R Z5476 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z5841,Z2652,Z2652⟩,⟨Z3763,(R (R Z7213 u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4142 u84 84),(R Z7450 u28 28),(R u65 Z65 65)⟩,⟨Z1078,(R Z5120 u84 84),Z1078,Z1078⟩,⟨(R u71 Z2010 71),Z5582,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z6764,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4488,(R Z7689 u28 28),(R u7 Z337 7)⟩,⟨Z1235,Z5222,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5672 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,Z6927,Z3335,Z3335⟩⟩,⟨⟨Z644,(R (R (R Z4773 u38 38) u76 76) u102 102),Z644,Z644⟩,⟨(R u62 Z1509 62),Z5308,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2484,Z5761,Z2484,Z2484⟩,⟨Z3596,Z7074,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4870 u76 76) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1752,Z5496,Z1752,Z1752⟩,⟨Z2744,(R (R Z6023 u52 52) u116 116),Z2744,Z2744⟩,⟨Z3806,(R (R Z7263 u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4184 u84 84),Z7489,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1118,Z1118⟩,⟨Z2061,(R (R Z5603 u38 38) u102 102),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6798,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4545 u38 38) u102 102),(R Z7753 u28 28),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5240,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2316,Z5690,Z2316,Z2316⟩,⟨Z3385,Z6962,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z667 14),(R Z4813 u76 76),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u127 Z1589 127),(R Z5434 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2535 121),Z5786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R (R Z7126 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z897,(R Z4892 u76 76),Z897,Z897⟩,⟨Z1788,(R (R Z5521 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u62 Z2781 62),Z6347,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,Z7300,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3978 u76 76) u84 84),(R Z7356 u28 28),(R u1 Z18 1)⟩,⟨Z971,(R Z5088 u84 84),Z971,Z971⟩,⟨Z1857,Z5544,Z1857,Z1857⟩,⟨(R u127 Z2856 127),Z6713,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4346,(R (R Z7550 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5165 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z6876 u52 52) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),Z4676,Z7834,(R u14 Z453 14)⟩,⟨Z1378,(R (R Z5263 u38 38) u102 102),Z1378,Z1378⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3498,Z7040,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R Z4834 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5458 u38 38) u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2605,Z5821,Z2605,Z2605⟩,⟨Z3735,Z7189,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u76 76),Z7431,(R u1 Z36 1)⟩,⟨Z1056,(R (R Z5106 u84 84) u107 107),Z1056,Z1056⟩,⟨Z1923,Z5564,Z1923,Z1923⟩,⟨Z2907,Z6741,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z325 71),Z4430,(R (R Z7603 u52 52) u116 116),(R u71 Z325 71)⟩,⟨Z1212,(R Z5188 u84 84),Z1212,Z1212⟩,⟨(R u108 Z2166 108),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3257 127),Z6906,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4758 u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1469,Z5292,Z1469,Z1469⟩,⟨(R u127 Z2443 127),(R (R Z5740 u38 38) u102 102),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3546,Z7059,Z3546,Z3546⟩⟩,⟨⟨Z783,(R (R (R Z4853 u38 38) u76 76) u102 102),Z783,Z783⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z5847,Z2658,Z2658⟩,⟨Z3778,(R (R Z7225 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u84 84),(R (R Z7459 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z1086,(R Z5125 u84 84),Z1086,Z1086⟩,⟨(R u71 Z2018 71),Z5590,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6779,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4504,(R Z7696 u28 28),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5226 u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2282 108),(R Z5676 u107 107),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3351,Z6935,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u78 78),(R Z4778 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z5420 u38 38) u102 102),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u108 Z2491 108),Z5766,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3615,Z7079,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R Z4877 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u102 102),Z5504,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2757,Z6173,Z2757,Z2757⟩,⟨Z3825,(R (R Z7270 u52 52) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4212 u38 38) u102 102),Z7495,Z161⟩,⟨(R Z1126 u94 94),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2074,Z5609,Z2074,Z2074⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4560,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u1 Z401 1)⟩,⟨Z1341,Z5244,Z1341,Z1341⟩,⟨Z2325,Z5696,Z2325,Z2325⟩,⟨Z3422,(R (R Z6980 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z705,(R (R Z4817 u76 76) u107 107),Z705,Z705⟩,⟨(R u127 Z1597 127),Z5438,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2544 121),(R Z5792 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,Z7145,Z3689,Z3689⟩⟩,⟨⟨(R u90 Z910 90),(R Z4898 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1797,Z5526,Z1797,Z1797⟩,⟨(R u126 Z2800 126),Z6415,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3861,Z7308,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u76 76),(R (R Z7390 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5092 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,Z5548,Z1871,Z1871⟩,⟨(R u127 Z2862 127),Z6718,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z285,Z4358,(R (R Z7566 u52 52) u116 116),Z285⟩,⟨(R u71 Z1174 71),(R Z5172 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5636,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),Z6887,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,Z4696,Z493,Z493⟩,⟨Z1388,(R Z5268 u107 107),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R (R Z5725 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,Z7044,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4840 u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1668 1),Z5465,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2611 u122 122),Z5826,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3750,Z7193,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4036 u76 76),Z7438,(R u1 Z40 1)⟩,⟨Z1067,(R Z5111 u84 84),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z5569,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6747,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4464,(R (R Z7630 u52 52) u116 116),(R u71 Z329 71)⟩,⟨Z1224,Z5210,Z1224,Z1224⟩,⟨(R u108 Z2173 108),(R (R Z5658 u38 38) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6919,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z557,(R (R Z4763 u76 76) u84 84),Z557,Z557⟩,⟨Z1485,Z5296,Z1485,Z1485⟩,⟨Z2469,(R (R Z5745 u38 38) u102 102),Z2469,Z2469⟩,⟨Z3575,Z7063,Z3575,Z3575⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R Z4857 u38 38) u76 76) u102 102),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1715,Z5486,Z1715,Z1715⟩,⟨(R Z2662 u116 116),Z5857,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,(R (R Z7246 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),(R (R Z7466 u52 52) u116 116),Z88⟩,⟨Z1100,(R Z5130 u84 84),Z1100,Z1100⟩,⟨(R u71 Z2023 71),Z5594,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z6783 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4518 u38 38) u102 102) u107 107),(R (R Z7725 u52 52) u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z5230,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5681,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3357,Z6939,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z655 14),(R Z4782 u76 76),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1559,Z5424,Z1559,Z1559⟩,⟨(R Z2504 u128 128),Z5772,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3619,(R (R Z7093 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R Z4883 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u102 102),Z5511,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2766 u125 125),Z6233,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3829,(R (R Z7292 u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4248,Z7503,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),Z5614,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6818,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4590 u107 107),Z7800,(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),Z5250,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,Z5702,Z2336,Z2336⟩,⟨Z3433,(R (R Z6990 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z714 7),(R Z4821 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R Z5443 u38 38) u102 102),Z1614,Z1614⟩,⟨(R u121 Z2551 121),(R Z5800 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,(R (R Z7165 u52 52) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z926,(R Z5059 u84 84),Z926,Z926⟩,⟨(R Z1817 u107 107),Z5530,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2813 126),Z6447,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R (R Z7318 u52 52) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4002 u76 76),(R Z7401 u28 28),(R u65 Z27 65)⟩,⟨Z1023,(R Z5096 u84 84),Z1023,Z1023⟩,⟨Z1908,(R Z5553 u107 107),Z1908,Z1908⟩,⟨(R u127 Z2869 127),Z6731,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4380 u38 38) u102 102),Z7580,(R (R Z298 u78 78) u102 102)⟩,⟨Z1195,(R Z5176 u84 84),Z1195,Z1195⟩,⟨Z2145,Z5641,Z2145,Z2145⟩,⟨(R u62 Z3192 62),Z6892,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z514,Z4716,Z514,Z514⟩,⟨Z1392,(R Z5277 u107 107),Z1392,Z1392⟩,⟨Z2423,(R (R Z5730 u38 38) u102 102),Z2423,Z2423⟩,⟨Z3519,Z7048,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z761 14),(R Z4844 u76 76),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u1 Z1675 1),Z5471,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2634 u52 52),Z5833,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,(R (R Z7200 u52 52) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4124 u84 84),(R Z7445 u28 28),(R u1 Z45 1)⟩,⟨Z1074,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5574,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6757,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4481,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R Z1231 u84 84),Z5214,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2187 u122 122),Z5664,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4769 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5303,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5755 u107 107),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3591,Z7070,Z3591,Z3591⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4864 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1735 u38 38),Z5491,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2719,Z5866,Z2719,Z2719⟩,⟨Z3792,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),Z7474,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5134 u84 84),Z1108,Z1108⟩,⟨(R Z2053 u38 38),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2963 121),Z6793,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4532 u38 38) u102 102),(R Z7743 u28 28),(R u71 Z366 71)⟩,⟨(R u90 Z1317 90),Z5235,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2300,Z5685,Z2300,Z2300⟩,⟨Z3375,Z6947,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z663 14),(R Z4806 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1582,Z5429,Z1582,Z1582⟩,⟨(R u57 Z2515 57),Z5779,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3639,Z7109,Z3639,Z3639⟩⟩,⟨⟨Z868,(R Z4887 u76 76),Z868,Z868⟩,⟨Z1770,Z5516,Z1770,Z1770⟩,⟨(R Z2771 u125 125),Z6307,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3837,Z7296,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4326 u38 38) u102 102),Z7514,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5154 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u102 102),(R Z5620 u107 107),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6841 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4610 u107 107),(R (R Z7815 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),Z5254,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2345 u125 125),(R (R Z5710 u38 38) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),(R Z4826 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5448,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2581 u52 52),(R Z5805 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3710,Z7175,Z3710,Z3710⟩⟩,⟨⟨Z940,(R Z5063 u84 84),Z940,Z940⟩,⟨Z1825,(R (R Z5535 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2826,(R (R Z6525 u52 52) u116 116),Z2826,Z2826⟩,⟨Z3875,Z7332,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7346,(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5069 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,(R (R Z5540 u38 38) u102 102),Z1851,Z1851⟩,⟨(R u127 Z2853 127),(R Z6567 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4338,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5626,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6861 u52 52) u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z440,Z4642,(R (R Z7825 u52 52) u116 116),Z440⟩,⟨Z1373,(R (R Z5260 u38 38) u102 102),Z1373,Z1373⟩,⟨(R u62 Z2354 62),(R (R Z5715 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R (R Z7034 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),(R Z4831 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R (R Z5454 u38 38) u102 102),Z1649,Z1649⟩,⟨Z2592,Z5818,Z2592,Z2592⟩,⟨Z3718,Z7185,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4018 u76 76),(R (R Z7421 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z1051,(R Z5103 u84 84),Z1051,Z1051⟩,⟨(R Z1920 u102 102),Z5560,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6737,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4416,(R Z7592 u28 28),(R u71 Z321 71)⟩,⟨Z1205,(R Z5183 u84 84),Z1205,Z1205⟩,⟨(R Z2162 u44 44),Z5648,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3254 127),Z6903,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4755 u76 76) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5285,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 Z2435 127),(R (R Z5736 u38 38) u102 102),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3531,Z7055,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1698 65),(R Z5477 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z5843,Z2655,Z2655⟩,⟨Z3764,Z7215,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5584,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2942 57),Z6767,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4490,(R Z7690 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5223,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u44 44),(R Z5673 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,Z6932,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u78 78),(R Z4774 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5310,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u108 Z2485 108),Z5762,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3610,Z7075,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4872 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z5497,Z1753,Z1753⟩,⟨Z2748,Z6103,Z2748,Z2748⟩,⟨Z3809,Z7265,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z141,Z4204,Z7490,Z141⟩,⟨Z1121,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1121,Z1121⟩,⟨Z2062,(R (R Z5604 u38 38) u102 102),Z2062,Z2062⟩,⟨Z3018,(R (R Z6804 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z386,(R (R Z4548 u38 38) u102 102),(R Z7754 u28 28),Z386⟩,⟨(R (R u90 Z1338 90) u122 122),Z5241,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2318,Z5693,Z2318,Z2318⟩,⟨Z3386,(R (R Z6969 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z675 14),(R Z4814 u76 76),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u127 Z1592 127),Z5435,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2538 121),(R Z5789 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,(R Z7134 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u90 Z899 90),(R Z4894 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1791,(R Z5523 u107 107),Z1791,Z1791⟩,⟨(R u62 Z2783 62),(R Z6363 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3858,Z7302,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u76 76) u84 84),Z7367,(R u65 Z19 65)⟩,⟨Z973,(R Z5089 u84 84),Z973,Z973⟩,⟨(R u108 Z1859 108),Z5545,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2857,Z6715,Z2857,Z2857⟩⟩,⟨⟨Z247,Z4348,(R (R Z7555 u52 52) u116 116),Z247⟩,⟨(R u71 Z1169 71),(R Z5166 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5633,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6881 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4680,(R (R Z7846 u52 52) u116 116),(R u90 Z476 90)⟩,⟨Z1379,(R (R Z5264 u38 38) u102 102),Z1379,Z1379⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3500,Z7041,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R Z4835 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5460 u38 38) u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5823,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3737,Z7190,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4026 u76 76),(R (R Z7432 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z1058,(R Z5107 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z5566,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,Z6743,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),(R Z4434 u107 107),(R (R Z7610 u52 52) u116 116),(R u71 Z326 71)⟩,⟨Z1217,(R Z5190 u84 84),Z1217,Z1217⟩,⟨Z2167,(R (R Z5655 u38 38) u102 102),Z2167,Z2167⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6909,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z547,(R (R (R Z4759 u76 76) u84 84) u107 107),Z547,Z547⟩,⟨Z1470,Z5293,Z1470,Z1470⟩,⟨(R Z2449 u107 107),(R (R Z5741 u38 38) u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,Z7060,Z3550,Z3550⟩⟩,⟨⟨Z794,(R (R (R Z4854 u38 38) u76 76) u102 102),Z794,Z794⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z5848,Z2659,Z2659⟩,⟨Z3780,Z7227,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4154 u84 84) u107 107),Z7461,(R u65 Z70 65)⟩,⟨Z1087,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1087,Z1087⟩,⟨(R u71 Z2019 71),Z5591,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6780,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4506,(R (R Z7703 u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5227,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2285 108),(R Z5677 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3352,(R Z6936 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z651,(R Z4779 u76 76),Z651,Z651⟩,⟨Z1553,Z5421,Z1553,Z1553⟩,⟨(R u108 Z2493 108),Z5768,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3616,(R (R Z7080 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R Z4879 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u102 102),Z5506,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2758,Z6175,Z2758,Z2758⟩,⟨Z3826,Z7273,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z162,Z4240,Z7496,Z162⟩,⟨(R Z1127 u94 94),(R (R (R Z5144 u38 38) u84 84) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2075,Z5610,Z2075,Z2075⟩,⟨(R u57 Z3032 57),Z6812,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4562,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z402 1)⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨Z2330,Z5698,Z2330,Z2330⟩,⟨Z3425,(R Z6982 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R Z4818 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1598 127),Z5439,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2547 121),(R Z5793 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R (R Z7150 u52 52) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z913 u84 84),(R Z4899 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1813 u107 107),Z5527,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2803 126),Z6423,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3862,Z7309,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u76 76),Z7398,(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5093 u84 84) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1885,Z5549,Z1885,Z1885⟩,⟨(R u127 Z2865 127),Z6719,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4360,Z7567,(R Z294 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5173 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z5638,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3182 62),Z6888,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z499,Z4700,Z499,Z499⟩,⟨Z1389,Z5269,Z1389,Z1389⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z5726 u38 38) u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3512,Z7045,Z3512,Z3512⟩⟩,⟨⟨Z754,(R Z4841 u76 76),Z754,Z754⟩,⟨(R u1 Z1669 1),Z5467,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5828,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3753,Z7194,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4038 u76 76),Z7441,(R u1 Z41 1)⟩,⟨Z1070,(R Z5112 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z5570,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6749,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4470 u38 38) u102 102),(R (R Z7632 u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1228,(R (R Z5211 u38 38) u102 102),Z1228,Z1228⟩,⟨(R u108 Z2175 108),(R (R Z5659 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6920,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4764 u76 76) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1487,Z5299,Z1487,Z1487⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5747 u38 38) u102 102),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3578,(R (R Z7066 u52 52) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4860 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1726,Z5488,Z1726,Z1726⟩,⟨(R Z2663 u116 116),Z5858,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3786,(R Z7250 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4164 u84 84),Z7468,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R Z5131 u84 84),Z1102,Z1102⟩,⟨Z2030,Z5595,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6785,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4524 u38 38) u102 102),(R (R Z7730 u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5231,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5682,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3359,Z6941,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z656 14),(R Z4799 u76 76),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1564,Z5425,Z1564,Z1564⟩,⟨Z2507,Z5774,Z2507,Z2507⟩,⟨Z3620,Z7095,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R Z4884 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u102 102),(R Z5512 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2767 u125 125),Z6245,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3830,Z7293,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4314,(R (R Z7510 u52 52) u116 116),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R Z5149 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u102 102),Z5615,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3046 121),(R (R Z6827 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4592 u107 107),(R (R Z7801 u52 52) u116 116),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5251,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z5703,Z2339,Z2339⟩,⟨Z3434,(R Z6996 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),(R Z4822 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5445 u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2556,(R Z5802 u107 107),Z2556,Z2556⟩,⟨Z3706,(R (R Z7170 u52 52) u116 116),Z3706,Z3706⟩⟩,⟨⟨Z928,(R Z5060 u84 84),Z928,Z928⟩,⟨Z1818,(R (R Z5532 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6493 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,Z7320,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4006 u38 38) u76 76) u102 102),(R (R Z7409 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z1032,(R Z5098 u84 84),Z1032,Z1032⟩,⟨Z1909,(R Z5555 u107 107),Z1909,Z1909⟩,⟨Z2874,Z6732,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z317 7),Z4382,Z7582,(R u7 Z317 7)⟩,⟨Z1196,(R Z5178 u84 84),Z1196,Z1196⟩,⟨(R Z2157 u44 44),Z5643,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3193 62),Z6894,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z515,Z4724,Z515,Z515⟩,⟨Z1393,(R Z5278 u107 107),Z1393,Z1393⟩,⟨(R Z2426 u63 63),(R (R Z5732 u38 38) u102 102),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3524,Z7050,Z3524,Z3524⟩⟩,⟨⟨(R u14 Z762 14),(R Z4845 u76 76),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1689 65),(R Z5473 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z5835,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,Z7202,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4130 u84 84),(R Z7446 u28 28),(R u65 Z62 65)⟩,⟨Z1075,(R Z5117 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z5575,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),Z6759,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,Z4483,(R (R Z7671 u52 52) u116 116),Z334⟩,⟨Z1232,Z5215,Z1232,Z1232⟩,⟨Z2202,Z5665,Z2202,Z2202⟩,⟨Z3327,Z6924,Z3327,Z3327⟩⟩,⟨⟨Z599,(R Z4770 u76 76),Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),Z5304,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5757 u107 107),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3593,Z7071,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z4865 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z5492,Z1740,Z1740⟩,⟨Z2735,Z5869,Z2735,Z2735⟩,⟨Z3801,(R Z7256 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4176 u84 84),(R (R Z7481 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R Z5135 u84 84),Z1109,Z1109⟩,⟨(R Z2054 u38 38),(R (R Z5600 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6794,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4536 u38 38) u102 102),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z367 71)⟩,⟨(R u90 Z1322 90),(R (R Z5236 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2302,Z5687,Z2302,Z2302⟩,⟨Z3380,Z6950,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z664 14),(R Z4809 u76 76),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u127 Z1583 127),Z5431,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2518 57),Z5780,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7118 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z877,(R Z4889 u76 76),Z877,Z877⟩,⟨Z1771,Z5517,Z1771,Z1771⟩,⟨Z2772,Z6331,Z2772,Z2772⟩,⟨Z3839,(R Z7297 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4328 u38 38) u102 102),Z7515,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5155 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5621 u107 107),Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6845 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),Z7818,(R u65 Z428 65)⟩,⟨Z1368,Z5255,Z1368,Z1368⟩,⟨(R Z2346 u125 125),(R (R Z5711 u38 38) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,(R (R Z7007 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5449,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2582 u52 52),(R Z5809 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3712,Z7176,Z3712,Z3712⟩⟩,⟨⟨Z958,(R (R Z5064 u84 84) u107 107),Z958,Z958⟩,⟨Z1831,(R (R Z5536 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2831,(R (R Z6527 u52 52) u116 116),Z2831,Z2831⟩,⟨Z3876,(R Z7333 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3895 u76 76),Z7350,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R Z5070 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1853 108),(R Z5542 u107 107),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2854,(R (R Z6647 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4340,(R (R Z7537 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5162 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z5629,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6867 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z447 14),Z4654,(R (R Z7830 u52 52) u116 116),(R u14 Z447 14)⟩,⟨Z1375,(R (R Z5261 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3471,Z7037,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),(R Z4832 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5456 u38 38) u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2593,Z5819,Z2593,Z2593⟩,⟨Z3719,(R (R Z7186 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4020 u76 76),Z7423,(R u65 Z33 65)⟩,⟨Z1053,(R (R (R Z5104 u38 38) u84 84) u102 102),Z1053,Z1053⟩,⟨(R Z1921 u102 102),Z5562,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6738 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4422,(R Z7594 u28 28),(R u71 Z322 71)⟩,⟨Z1206,(R Z5185 u84 84),Z1206,Z1206⟩,⟨(R u108 Z2163 108),Z5650,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3255 127),Z6904,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4756 u76 76) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1461,Z5287,Z1461,Z1461⟩,⟨(R u127 Z2437 127),(R (R Z5738 u38 38) u102 102),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3534,Z7056,Z3534,Z3534⟩⟩,⟨⟨Z777,(R (R (R Z4851 u38 38) u76 76) u102 102),Z777,Z777⟩,⟨(R u65 Z1700 65),(R Z5478 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z5844,Z2656,Z2656⟩,⟨Z3775,(R Z7217 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4148 u38 38) u84 84) u102 102),(R Z7452 u28 28),(R u65 Z67 65)⟩,⟨Z1081,(R Z5123 u84 84),Z1081,Z1081⟩,⟨(R u71 Z2013 71),(R (R Z5587 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2943 57),(R Z6769 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4494,(R Z7692 u28 28),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5224 u38 38) u102 102),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2279 108),(R Z5674 u107 107),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3339,Z6933,Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4775 u76 76) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u62 Z1515 62),Z5418,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 Z2487 108),Z5764,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3613,Z7076,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4873 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5500,Z1754,Z1754⟩,⟨Z2749,Z6107,Z2749,Z2749⟩,⟨Z3823,Z7267,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z155,Z4206,(R Z7491 u28 28),Z155⟩,⟨(R Z1123 u94 94),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2064,(R (R Z5605 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u57 Z3020 57),Z6806,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4554 u107 107),(R (R (R Z7757 u28 28) u52 52) u116 116),Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5242,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2320,Z5694,Z2320,Z2320⟩,⟨Z3388,Z6973,Z3388,Z3388⟩⟩,⟨⟨(R u14 Z677 14),(R (R (R Z4815 u38 38) u76 76) u102 102),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u127 Z1594 127),Z5436,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2541 121),(R Z5790 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u90 Z907 90),(R Z4895 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1792,Z5524,Z1792,Z1792⟩,⟨(R u62 Z2787 62),Z6407,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3859,(R (R Z7305 u52 52) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3983 u76 76),(R (R Z7375 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z976,(R Z5090 u84 84),Z976,Z976⟩,⟨(R u108 Z1862 108),Z5546,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2859 127),Z6716,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u14 Z261 14),Z4352,(R (R Z7559 u52 52) u116 116),(R u14 Z261 14)⟩,⟨(R u71 Z1171 71),(R Z5169 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5634,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6883 u52 52) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4684,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1381,(R (R Z5265 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u126 Z2377 126),(R (R (R Z5722 u38 38) u102 102) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z7042,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R Z4836 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R (R Z5461 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5824,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3738,Z7191,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4030 u76 76),(R Z7434 u28 28),(R u1 Z38 1)⟩,⟨Z1062,(R Z5108 u84 84),Z1062,Z1062⟩,⟨(R u7 Z1984 7),Z5567,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z6745,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z327 71),Z4442,(R (R Z7616 u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1222,Z5208,Z1222,Z1222⟩,⟨Z2169,(R (R Z5656 u38 38) u102 102),Z2169,Z2169⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z6915 u52 52) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z548,(R (R Z4761 u76 76) u84 84),Z548,Z548⟩,⟨Z1472,Z5294,Z1472,Z1472⟩,⟨Z2454,(R (R Z5743 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩,⟨⟨Z804,(R (R (R Z4855 u38 38) u76 76) u102 102),Z804,Z804⟩,⟨Z1706,Z5484,Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z5850,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3782,(R Z7238 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4156 u84 84) u107 107),Z7463,(R u65 Z71 65)⟩,⟨Z1088,(R Z5128 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5592,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),Z6781,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4508,(R (R Z7716 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z5228,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z5678 u107 107),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3353,Z6937,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z653 14),(R Z4780 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1554,(R Z5422 u107 107),Z1554,Z1554⟩,⟨Z2495,Z5770,Z2495,Z2495⟩,⟨Z3617,Z7083,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z851 65),(R Z4880 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),Z5509,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2761,Z6203,Z2761,Z2761⟩,⟨Z3827,(R (R Z7276 u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,Z4244,(R (R Z7499 u52 52) u116 116),Z163⟩,⟨(R Z1128 u94 94),(R (R (R Z5145 u38 38) u84 84) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,Z5611,Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z6813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4564,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z405 1)⟩,⟨Z1358,(R (R Z5247 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2332,Z5699,Z2332,Z2332⟩,⟨Z3427,Z6983,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z4819 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,Z5440,Z1600,Z1600⟩,⟨(R u121 Z2548 121),(R Z5794 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R (R Z7156 u52 52) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z917,(R Z4901 u76 76),Z917,Z917⟩,⟨(R Z1815 u107 107),Z5528,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2807 126),Z6431,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3863,(R Z7310 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u76 76),Z7399,(R u65 Z25 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5094 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1893 u38 38),(R Z5551 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2866 127),Z6720,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4362,(R (R Z7576 u52 52) u116 116),(R (R Z295 u78 78) u102 102)⟩,⟨Z1182,(R Z5174 u84 84),Z1182,Z1182⟩,⟨Z2136,Z5639,Z2136,Z2136⟩,⟨(R u62 Z3183 62),Z6889,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z503,Z4704,Z503,Z503⟩,⟨Z1390,Z5274,Z1390,Z1390⟩,⟨Z2401,(R (R Z5727 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3515,Z7046,Z3515,Z3515⟩⟩,⟨⟨Z758,(R Z4842 u76 76),Z758,Z758⟩,⟨(R u1 Z1672 1),Z5469,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z5830,Z2613,Z2613⟩,⟨Z3756,Z7195,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u76 76),(R (R Z7442 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z1072,(R Z5113 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z5572,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u128 128),Z6753,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4472 u38 38) u102 102),(R Z7633 u28 28),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),Z5212,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2177 108),(R (R Z5660 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,Z6921,Z3317,Z3317⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4765 u76 76) u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1490,Z5300,Z1490,Z1490⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5748 u38 38) u102 102),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3579,Z7068,Z3579,Z3579⟩⟩,⟨⟨(R Z808 u78 78),(R Z4861 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1732,Z5489,Z1732,Z1732⟩,⟨(R Z2664 u116 116),Z5860,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3787,(R Z7252 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),Z7469,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5132 u84 84),Z1103,Z1103⟩,⟨Z2047,Z5596,Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z6790,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4526 u38 38) u102 102),(R Z7734 u28 28),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z5232,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5683,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3372,Z6943,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1579 u63 63),Z5427,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z5776,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,(R (R Z7105 u52 52) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z859,(R Z4885 u76 76),Z859,Z859⟩,⟨Z1765,Z5513,Z1765,Z1765⟩,⟨(R Z2769 u125 125),Z6299,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3833,Z7294,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4318,(R Z7512 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5151 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u102 102),(R Z5618 u107 107),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3048 121),(R Z6829 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4594 u107 107),Z7809,(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5252,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),Z5705,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3437,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z4823 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5446,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2560,(R Z5803 u107 107),Z2560,Z2560⟩,⟨Z3707,Z7173,Z3707,Z3707⟩⟩,⟨⟨Z935,(R Z5061 u84 84),Z935,Z935⟩,⟨Z1819,(R (R (R Z5533 u38 38) u102 102) u107 107),Z1819,Z1819⟩,⟨(R Z2821 u102 102),(R Z6495 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3873,(R Z7322 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4008 u38 38) u76 76) u102 102),Z7411,(R u65 Z29 65)⟩,⟨Z1038,(R Z5099 u84 84),Z1038,Z1038⟩,⟨Z1911,(R Z5556 u107 107),Z1911,Z1911⟩,⟨Z2878,Z6733,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z4386 u107 107),Z7583,(R u71 Z318 71)⟩,⟨Z1197,(R Z5179 u84 84),Z1197,Z1197⟩,⟨(R Z2159 u44 44),Z5644,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6899 u52 52) u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4751 u76 76) u84 84),Z518,Z518⟩,⟨(R u90 Z1421 90),(R Z5280 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2429,(R (R Z5733 u38 38) u102 102),Z2429,Z2429⟩,⟨Z3527,(R (R Z7051 u52 52) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u14 Z769 14),(R Z4846 u76 76),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u65 Z1692 65),(R Z5474 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z5838,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3760,Z7203,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4132 u84 84),(R Z7447 u28 28),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5118 u84 84) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5579,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4484,(R (R Z7680 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),Z5219,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2207,Z5666,Z2207,Z2207⟩,⟨Z3328,Z6925,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z609 14),(R Z4771 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5305,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2481 108),(R Z5758 u107 107),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3594,(R Z7072 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4868 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z5494,Z1741,Z1741⟩,⟨Z2740,Z5959,Z2740,Z2740⟩,⟨Z3803,Z7258,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4180 u84 84),(R (R Z7486 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z5136 u84 84),Z1112,Z1112⟩,⟨Z2055,(R (R Z5601 u38 38) u102 102),Z2055,Z2055⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6795,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4540 u38 38) u102 102),(R Z7747 u28 28),(R u71 Z368 71)⟩,⟨(R u90 Z1328 90),Z5237,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2306,Z5688,Z2306,Z2306⟩,⟨Z3382,(R (R Z6957 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z665 14),(R Z4810 u76 76),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u127 Z1586 127),(R (R Z5432 u38 38) u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2521 57),Z5781,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z7120,Z3644,Z3644⟩⟩,⟨⟨Z880,(R Z4890 u76 76),Z880,Z880⟩,⟨Z1773,Z5518,Z1773,Z1773⟩,⟨(R u62 Z2774 62),(R (R Z6341 u52 52) u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3840,Z7298,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,Z7516,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5622 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),Z4624,Z7820,(R u65 Z430 65)⟩,⟨Z1369,Z5256,Z1369,Z1369⟩,⟨(R Z2347 u125 125),(R (R Z5712 u38 38) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,(R (R Z7014 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),(R Z4828 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z5450,Z1637,Z1637⟩,⟨(R Z2584 u52 52),(R Z5812 u107 107),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3713,Z7177,Z3713,Z3713⟩⟩,⟨⟨Z961,(R Z5066 u84 84),Z961,Z961⟩,⟨Z1845,(R (R Z5537 u38 38) u102 102),Z1845,Z1845⟩,⟨(R Z2850 u63 63),(R Z6543 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3877,Z7334,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),(R (R Z7351 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z969,(R Z5071 u84 84),Z969,Z969⟩,⟨(R u108 Z1855 108),Z5543,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2855,(R (R Z6711 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4342,(R (R Z7544 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2105,Z5630,Z2105,Z2105⟩,⟨(R u108 Z3107 108),(R (R Z6872 u52 52) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u14 Z451 14),Z4660,(R (R Z7832 u52 52) u116 116),(R u14 Z451 14)⟩,⟨Z1376,(R (R Z5262 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u62 Z2360 62),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z7038,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R Z4833 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5457 u38 38) u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2596,Z5820,Z2596,Z2596⟩,⟨Z3733,Z7188,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4022 u76 76),Z7427,(R u65 Z34 65)⟩,⟨Z1054,(R Z5105 u84 84),Z1054,Z1054⟩,⟨(R Z1922 u102 102),Z5563,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6740,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4426 u38 38) u102 102),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u71 Z324 71)⟩,⟨Z1210,(R Z5187 u84 84),Z1210,Z1210⟩,⟨(R u108 Z2164 108),(R (R Z5653 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3256 127),Z6905,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1464,Z5290,Z1464,Z1464⟩,⟨(R u127 Z2441 127),(R (R Z5739 u38 38) u102 102),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3545,(R Z7058 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z778,(R (R (R Z4852 u38 38) u76 76) u102 102),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5479 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z5845,Z2657,Z2657⟩,⟨Z3776,Z7224,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u84 84),Z7455,(R u65 Z68 65)⟩,⟨Z1082,(R Z5124 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5589 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2944 57),(R (R Z6777 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4499,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5225,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2280 108),(R Z5675 u107 107),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩,⟨⟨(R Z649 u78 78),(R Z4777 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5419,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2489,Z5765,Z2489,Z2489⟩,⟨Z3614,Z7077,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4874 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5501,Z1758,Z1758⟩,⟨Z2755,Z6109,Z2755,Z2755⟩,⟨Z3824,Z7269,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4210 u38 38) u102 102),Z7493,Z160⟩,⟨(R Z1124 u94 94),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2073,(R (R Z5606 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u57 Z3021 57),(R Z6808 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4558,(R Z7758 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5243,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2323,Z5695,Z2323,Z2323⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u14 Z678 14),(R Z4816 u76 76),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u127 Z1595 127),Z5437,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2542 121),(R Z5791 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R (R Z7143 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u90 Z908 90),(R Z4896 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1794,Z5525,Z1794,Z1794⟩,⟨(R u62 Z2790 62),(R Z6411 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,Z7307,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u76 76),(R (R Z7381 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z982,(R (R (R Z5091 u38 38) u84 84) u102 102),Z982,Z982⟩,⟨(R Z1867 u116 116),Z5547,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 Z2860 127),Z6717,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4356,(R (R Z7564 u52 52) u116 116),(R Z270 u38 38)⟩,⟨(R u71 Z1172 71),(R Z5170 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5635,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6884,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4686,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1384,(R (R Z5266 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u126 Z2380 126),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7043 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R (R Z5462 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5825,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3739,(R Z7192 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4034 u76 76),Z7437,(R u1 Z39 1)⟩,⟨Z1064,(R Z5109 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1986 7),Z5568,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R (R Z6746 u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),Z4450,(R (R Z7625 u52 52) u116 116),(R u71 Z328 71)⟩,⟨Z1223,Z5209,Z1223,Z1223⟩,⟨Z2171,(R (R Z5657 u38 38) u102 102),Z2171,Z2171⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6918,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z551,(R (R Z4762 u76 76) u84 84),Z551,Z551⟩,⟨Z1484,Z5295,Z1484,Z1484⟩,⟨Z2463,(R (R Z5744 u38 38) u102 102),Z2463,Z2463⟩,⟨Z3574,Z7062,Z3574,Z3574⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4856 u38 38) u76 76) u102 102),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1712,Z5485,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z5855,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,Z7245,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z87,(R Z4160 u84 84),Z7465,Z87⟩,⟨Z1098,(R (R Z5129 u84 84) u107 107),Z1098,Z1098⟩,⟨(R u71 Z2022 71),Z5593,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6782,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4516 u38 38) u102 102),(R (R Z7721 u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5229,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z5680,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3355,Z6938,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z654 14),(R Z4781 u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1558,Z5423,Z1558,Z1558⟩,⟨(R u108 Z2498 108),Z5771,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3618,Z7084,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z853 65),(R Z4881 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R (R Z5510 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2764,(R (R Z6227 u52 52) u116 116),Z2764,Z2764⟩,⟨Z3828,(R (R Z7285 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z164,Z4245,Z7501,Z164⟩,⟨Z1129,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1129,Z1129⟩,⟨(R Z2077 u102 102),Z5613,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3034 57),(R (R Z6816 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R (R Z7780 u52 52) u116 116),(R u65 Z415 65)⟩,⟨Z1361,(R Z5249 u107 107),Z1361,Z1361⟩,⟨Z2334,Z5700,Z2334,Z2334⟩,⟨Z3428,Z6987,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z4820 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R Z5797 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3694,(R (R Z7161 u52 52) u116 116),Z3694,Z3694⟩⟩,⟨⟨Z922,(R Z5058 u84 84),Z922,Z922⟩,⟨(R Z1816 u107 107),Z5529,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2809 126),(R (R Z6443 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3864,Z7311,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3998 u76 76),Z7400,(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5095 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1894 u38 38),(R Z5552 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2868 127),(R (R Z6729 u52 52) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4364,(R Z7578 u28 28),(R (R Z297 u78 78) u102 102)⟩,⟨Z1193,(R Z5175 u84 84),Z1193,Z1193⟩,⟨Z2141,Z5640,Z2141,Z2141⟩,⟨(R u62 Z3191 62),(R Z6891 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z512,Z4712,Z512,Z512⟩,⟨Z1391,Z5275,Z1391,Z1391⟩,⟨Z2402,(R (R Z5729 u38 38) u102 102),Z2402,Z2402⟩,⟨Z3517,Z7047,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z759 14),(R Z4843 u76 76),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u1 Z1674 1),Z5470,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z5832,Z2632,Z2632⟩,⟨Z3757,Z7199,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4044 u76 76),Z7443,(R u1 Z44 1)⟩,⟨Z1073,(R Z5115 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z5573,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6754 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4478 u107 107),(R (R Z7641 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R Z1230 u84 84),(R Z5213 u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2180,(R (R Z5661 u38 38) u102 102),Z2180,Z2180⟩,⟨Z3319,(R Z6922 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4766 u76 76) u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5301,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2478 u64 64),(R (R Z5750 u38 38) u102 102),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3589,Z7069,Z3589,Z3589⟩⟩,⟨⟨(R Z809 u76 76),(R Z4862 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1734 u38 38),Z5490,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2665,Z5864,Z2665,Z2665⟩,⟨Z3789,(R Z7254 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),(R (R Z7472 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5133 u84 84),Z1106,Z1106⟩,⟨(R Z2052 u38 38),(R (R Z5598 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2962 121),(R (R Z6791 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4528 u38 38) u102 102),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u71 Z365 71)⟩,⟨(R u90 Z1316 90),Z5233,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,Z5684,Z2295,Z2295⟩,⟨Z3373,(R (R Z6944 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4804 u76 76) u107 107),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1581,Z5428,Z1581,Z1581⟩,⟨(R u57 Z2512 57),Z5777,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7107,Z3635,Z3635⟩⟩,⟨⟨Z864,(R Z4886 u76 76),Z864,Z864⟩,⟨Z1767,Z5515,Z1767,Z1767⟩,⟨(R Z2770 u125 125),Z6305,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3835,Z7295,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4322,Z7513,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5153 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2081,(R Z5619 u107 107),Z2081,Z2081⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6837 u52 52) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4608 u107 107),(R (R Z7810 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5253,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z5709 u38 38) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3439,(R Z7000 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R Z4824 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1630 u64 64),Z5447,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2566,(R Z5804 u107 107),Z2566,Z2566⟩,⟨Z3708,Z7174,Z3708,Z3708⟩⟩,⟨⟨Z938,(R (R (R Z5062 u38 38) u84 84) u102 102),Z938,Z938⟩,⟨Z1822,(R (R Z5534 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2825,Z6503,Z2825,Z2825⟩,⟨Z3874,(R (R Z7330 u52 52) u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4010 u76 76),Z7412,(R u65 Z30 65)⟩,⟨Z1041,(R Z5100 u84 84),Z1041,Z1041⟩,⟨Z1914,(R Z5557 u107 107),Z1914,Z1914⟩,⟨Z2888,Z6735,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z319 71),Z4392,(R (R Z7586 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1200,(R Z5180 u84 84),Z1200,Z1200⟩,⟨(R Z2160 u44 44),Z5645,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3207 126),Z6901,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z519,(R (R Z4753 u76 76) u84 84),Z519,Z519⟩,⟨(R u90 Z1424 90),(R Z5282 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 Z2430 127),(R (R Z5734 u38 38) u102 102),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3528,Z7053,Z3528,Z3528⟩⟩,⟨⟨(R u14 Z770 14),(R Z4847 u76 76),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1694 65),(R Z5475 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z5840,Z2651,Z2651⟩,⟨Z3762,Z7204,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4138 u84 84),(R Z7448 u28 28),(R u65 Z64 65)⟩,⟨Z1077,(R Z5119 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5581,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R (R Z6762 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4486,(R Z7688 u28 28),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),Z5220,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2210 u44 44),Z5668,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨Z641,(R Z4772 u76 76),Z641,Z641⟩,⟨(R u62 Z1504 62),Z5307,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2482,(R Z5759 u107 107),Z2482,Z2482⟩,⟨Z3595,Z7073,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4869 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5495,Z1746,Z1746⟩,⟨Z2741,(R (R Z6021 u52 52) u116 116),Z2741,Z2741⟩,⟨Z3805,Z7262,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R (R Z7488 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1115,Z1115⟩,⟨(R Z2056 u38 38),(R (R Z5602 u38 38) u102 102),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4544 u38 38) u102 102),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5238 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2310,Z5689,Z2310,Z2310⟩,⟨Z3384,Z6959,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z666 14),(R Z4811 u76 76),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u127 Z1588 127),Z5433,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2522 57),Z5784,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,Z7122,Z3645,Z3645⟩⟩,⟨⟨(R u90 Z895 90),(R Z4891 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1787,Z5519,Z1787,Z1787⟩,⟨(R u62 Z2777 62),(R (R Z6343 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3841,Z7299,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,(R (R Z7520 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z5623 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6847 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4627,(R (R Z7821 u52 52) u116 116),(R u65 Z431 65)⟩,⟨Z1370,(R (R Z5258 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2348,(R (R Z5713 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3456,(R (R Z7020 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4829 u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,Z5451,Z1638,Z1638⟩,⟨Z2585,(R Z5814 u107 107),Z2585,Z2585⟩,⟨Z3715,(R Z7178 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z964 u84 84),(R Z5067 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1846 108),(R (R Z5538 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2851 u63 63),(R (R (R Z6561 u28 28) u52 52) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3878,(R (R Z7341 u52 52) u116 116),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36414 ok36414)
