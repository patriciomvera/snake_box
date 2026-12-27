import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s25056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301959806) (lf 90117) (lf 90117)) (node (lf 6644080675) (lf 8043744303011894837332) (lf 6644080675) (lf 6644080675)) (node (lf 125907571875973) (lf 12349374500) (lf 125907571875973) (lf 125907571875973)) (lf 974899)) (node (node (lf 1206973497100812292) (lf 11543756858) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1044931881714614408) (lf 1130514566271811592) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 7449747535) (lf 1153058959936684220)) (node (node (lf 46732801122309) (lf 1116992771199549494) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 1130531060557086752) (lf 12282388643) (lf 12282388643)) (lf 14967038103) (lf 3211569)) (node (node (lf 14698143899) (lf 15301853242) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211759) (lf 16846028880) (lf 35738356211759) (lf 35738356211759)) (lf 15504023779) (lf 3416479))) (node (node (node (lf 1335443) (lf 8264961083723387158552) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 1026940576169934934) (lf 12148056227) (lf 12148056227)) (node (lf 15503909071) (lf 936856486981271620) (lf 15503909071) (lf 15503909071)) (lf 2056371)) (node (node (lf 1302673) (lf 125359359361120) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1130507969470382092) (lf 97318390243469) (lf 97318390243469)) (lf 6510223433) (lf 3449251)) (node (node (lf 117110136283269) (lf 13691699254) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 16443031590) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832853197) (lf 3277119)) (node (node (lf 990895282853150860) (lf 8265123235300205346880) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1581121) (lf 12349145096) (lf 1581121) (lf 1581121)) (lf 13208400242012188368994) (lf 119858311290970))) (node (node (node (lf 11074084997) (lf 125358017019928) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 1008926171754922074) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 114362363281476) (lf 13490495625) (lf 13490495625)) (lf 8523800631)) (node (node (lf 3288473609) (lf 1026930678283436084) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 138001058545686) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 3260687)) (node (node (lf 963870386017198226) (lf 15302311990) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107974297) (lf 1130514568956166192) (lf 101717107974297) (lf 101717107974297)) (lf 69825364418639) (lf 3490133)) (node (node (lf 10671579287) (lf 1026937276695478344) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 12349243412) (lf 141300197695649) (lf 141300197695649)) (lf 136904835915977) (lf 1116992772475125814))) (node (node (node (lf 9740205143287027277830) (lf 126454038577176) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815463) (lf 1867902) (lf 15637815463) (lf 15637815463)) (lf 8043708269824413548682) (lf 136905775456441)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 16845586458) (lf 11879702701) (lf 11879702701)) (lf 1531270608053633044) (lf 3277089)) (node (node (lf 101715631349909) (lf 123158993305658) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576050203) (lf 1130514569895690302) (lf 34638576050203) (lf 34638576050203)) (lf 193520556818464) (lf 3457383)) (node (node (lf 87046201075363972919787536) (lf 1035945575730430038) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1728707) (lf 12349292570) (lf 1728707) (lf 1728707)) (lf 16040902830) (lf 125357748478024)))) (node (node (node (node (lf 286727) (lf 1138814) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 963886876946251860) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 12349423658) (lf 125908377182341) (lf 125908377182341)) (lf 1666396739890462770)) (node (node (lf 13758472325) (lf 13423181896) (lf 13758472325) (lf 13758472325)) (node (lf 1400875) (lf 1130525561388253192) (lf 1400875) (lf 1400875)) (lf 14027448523) (lf 1720444884563509310)) (node (node (lf 117108257235091) (lf 7896071254737473241142) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328347856932) (lf 138001058660388) (lf 169328347856932) (lf 169328347856932)) (lf 1794139) (lf 3391797)) (node (node (lf 10805797005) (lf 918844288031850560) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148527) (lf 16846143582) (lf 34638576148527) (lf 34638576148527)) (lf 15504007331) (lf 3441023))) (node (node (node (lf 872488965) (lf 864774695634288664) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 9150593984532266614870) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200178888) (lf 1044949475108126800) (lf 126458200178888) (lf 126458200178888)) (lf 9224480056518695862450)) (node (node (lf 1433739) (lf 1867948) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 1130525561656688652) (lf 846771849111306380) (lf 846771849111306380)) (lf 123709085573321) (lf 3383707)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 1130534359494672422) (lf 105015777091735) (lf 105015777091735)) (lf 1843421) (lf 3440961)) (node (node (lf 4228128799) (lf 1026943873228472384) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 107761266884616) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16040927463) (lf 98965375107124))) (node (node (node (lf 13221601413) (lf 8043744270026546003992) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1035947769519194202) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 127556905664586) (lf 114912455598217) (lf 114912455598217)) (lf 16712130775)) (node (node (lf 5436219409) (lf 1026937275353301044) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 16442900502) (lf 16040468655) (lf 16040468655)) (lf 14430150867) (lf 3227927)) (node (node (lf 18143619768341) (lf 1116992771602710582) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639129) (lf 1130525564072607792) (lf 12416639129) (lf 12416639129)) (lf 123710025195735) (lf 3490135)) (node (node (lf 14966579351) (lf 1035953272043389000) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545760) (lf 87970996813846) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712016101) (lf 119856096297018))) (node (node (node (lf 13490135177) (lf 963869287847215156) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 16644030584) (lf 12416589989) (lf 12416589989)) (lf 981897982089117834) (lf 1153058410315284664)) (node (node (lf 10403094675) (lf 125356406194228) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 1130493677161185312) (lf 11879686289) (lf 11879686289)) (lf 1098999269653364884) (lf 3309861)) (node (node (lf 720660063086346376) (lf 125358553333818) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814563866) (lf 1130525565012131902) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 141302345490593) (lf 3359091)) (node (node (lf 123708011454623) (lf 119860458668122) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8781587012478017601562) (lf 1613893) (lf 1613893)) (lf 909417) (lf 136353133191288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857689203769368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 123159530176596) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1044936280431722544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007251)) (node (node (lf 139271) (lf 963886880033259604) (lf 139271) (lf 139271)) (node (lf 10994520702000933650442) (lf 1130485979237498892) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1695947) (lf 17248821441)) (node (node (lf 10268876933) (lf 105565330604086) (lf 10268876933) (lf 10268876933)) (node (lf 101716973740181) (lf 1130525563267301412) (lf 101716973740181) (lf 101716973740181)) (lf 122610245066907) (lf 3359031)) (node (node (lf 10805747853) (lf 13691781184) (lf 10805747853) (lf 10805747853)) (node (lf 96114251522628260181950494) (lf 1130531064717836382) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 128108474179749) (lf 1116976279800709144))) (node (node (node (lf 1409392645) (lf 83571339903000) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 125358687895638) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 1071978769453793374) (lf 44535120437257) (lf 44535120437257)) (lf 2007221)) (node (node (lf 1695919) (lf 16644407416) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 1130514567077117972) (lf 3288719399) (lf 3288719399)) (lf 1008921229322191048) (lf 3293449)) (node (node (lf 84023517546408279848181766) (lf 963870384271835190) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 1130514568553513002) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826911) (lf 3227973)) (node (node (lf 6375596059) (lf 15302393920) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 8781587002582412951560) (lf 106115691421857) (lf 106115691421857)) (lf 9076870068535266394278) (lf 12080021515))) (node (node (node (lf 7231862348606289805445) (lf 8265123213309972791320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 15302656096) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 127558247841886) (lf 1663051) (lf 1663051)) (lf 16577650871)) (node (node (lf 14026940557) (lf 1026938374864945204) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1130491477735243802) (lf 12819226791) (lf 12819226791)) (lf 14698602707) (lf 3162395)) (node (node (lf 1261021641035644936) (lf 981890277923356730) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136902151184565) (lf 138002266783818) (lf 136902151184565) (lf 136902151184565)) (lf 1008928926708973774) (lf 3318163)) (node (node (lf 53330676293663) (lf 126457259802696) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 1071957876451164182) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 475147))) (node (node (node (lf 352267) (lf 954863188104085558) (lf 352267) (lf 352267)) (node (lf 15637880997) (lf 1130488177992351752) (lf 15637880997) (lf 15637880997)) (lf 114912724033677) (lf 2105595)) (node (node (lf 12013723795) (lf 864791188308705334) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 138001058627616) (lf 1466419) (lf 1466419)) (lf 1761367) (lf 3260711)) (node (node (lf 828750302635262088) (lf 1008926169741606970) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581245) (lf 1130534361507938372) (lf 1581245) (lf 1581245)) (lf 1013431976714698912) (lf 3408249)) (node (node (lf 15100813457) (lf 123158993551456) (lf 15100813457) (lf 15100813457)) (node (lf 125907571876035) (lf 12349341728) (lf 125907571876035) (lf 125907571876035)) (lf 7449944113) (lf 1117012563684425818)))) (node (node (node (node (lf 1597573) (lf 94568201568280) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1117018066141511764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101705) (lf 12752191550) (lf 14430101705) (lf 14430101705)) (lf 2023635)) (node (node (lf 647199) (lf 1035945573582946390) (lf 647199) (lf 647199)) (node (lf 95668988559498) (lf 1130494775330652172) (lf 95668988559498) (lf 95668988559498)) (lf 1958095) (lf 3227907)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 138001058676774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9224371956933029609626) (lf 3391803)) (node (node (lf 990879889287708812) (lf 954868682575216704) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105565935550638) (lf 82472499068936) (lf 105565935550638) (lf 105565935550638)) (lf 1099004218327990436) (lf 11543863354))) (node (node (node (lf 4630683653) (lf 864774699795087384) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 1117010363788755030) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857751474184) (lf 122058542137406) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 8121147479)) (node (node (lf 2214731789) (lf 125356405637172) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1130493676490096662) (lf 4228243499) (lf 4228243499)) (lf 1008921229322158224) (lf 3293453)) (node (node (lf 118209782145171) (lf 1026943872557383734) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1130531061228175402) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825498701903) (lf 3195211)) (node (node (lf 10805829787) (lf 1116998269160849472) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 12349177868) (lf 106115691323553) (lf 106115691323553)) (lf 8121032777) (lf 112162400985142))) (node (node (node (lf 1122313) (lf 1008889887871205400) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 15436906598) (lf 11208532105) (lf 11208532105)) (lf 12175256455500754599946) (lf 206716307161192)) (node (node (lf 11879587985) (lf 1026940573888233524) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1130500273828397082) (lf 1450033) (lf 1450033)) (lf 14698569875) (lf 3293467)) (node (node (lf 88520954929289) (lf 1116998268757737530) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 138003608961118) (lf 16711688377) (lf 16711688377)) (lf 1004422578034032798) (lf 3490145)) (node (node (lf 53330676293649) (lf 1035944476218802260) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624713411) (lf 122055857782806) (lf 13624713411) (lf 13624713411)) (lf 8523735119) (lf 981890277923356679))) (node (node (node (lf 1400971) (lf 13691617338) (lf 1400971) (lf 1400971)) (node (lf 15637815433) (lf 1130496974085505032) (lf 15637815433) (lf 15637815433)) (lf 990906280989720716) (lf 2105533)) (node (node (lf 7748434236364146507923) (lf 981884780365168694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1130517866417356832) (lf 3959873587) (lf 3959873587)) (lf 1540295950055694358) (lf 3244331)) (node (node (lf 10404224882845061103626) (lf 125359358738490) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 1130525565817438282) (lf 1564735) (lf 1564735)) (lf 1153045214430625952) (lf 3506553)) (node (node (lf 8265006124671624741008) (lf 15302492286) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747322053) (lf 114359947362336) (lf 117111747322053) (lf 117111747322053)) (lf 663601) (lf 1867783))))) (node (node (node (node (node (lf 155653) (lf 15436177510) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8265105231896812109908) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 12349390886) (lf 125908377247941) (lf 125908377247941)) (lf 811091)) (node (node (lf 11611021453) (lf 900825490133680192) (lf 11611021453) (lf 11611021453)) (node (lf 1044936279761125512) (lf 1130517864806744072) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 6375989323) (lf 69826438225983)) (node (node (lf 10182836929063844724740) (lf 100064014319670) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388627) (lf 1130534359092019232) (lf 12282388627) (lf 12282388627)) (lf 135804653068439) (lf 3244337)) (node (node (lf 14698111123) (lf 15435874362) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 1130525566220091472) (lf 69823350956087) (lf 69823350956087)) (lf 15369789635) (lf 3359103))) (node (node (node (lf 1597587) (lf 1026920780799590424) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 9150566962934502342742) (lf 15369281699) (lf 15369281699)) (node (lf 117661570236610) (lf 13154844740) (lf 117661570236610) (lf 117661570236610)) (lf 1859795)) (node (node (lf 1433745) (lf 15033794656) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 1130514566540247052) (lf 846773498580123812) (lf 846773498580123812)) (lf 53331750363153) (lf 3482023)) (node (node (lf 7822230218758660702340) (lf 112162400878646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 16845684774) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1810651) (lf 3309887)) (node (node (lf 1302559) (lf 1026940574693539904) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1044936277747367944) (lf 35738356162593) (lf 35738356162593)) (lf 108203214782563847118798886) (lf 1409035))) (node (node (node (lf 13221568645) (lf 1035940074682630168) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1035953273251348570) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638077641) (lf 8191291225207982391364) (lf 15638077641) (lf 15638077641)) (lf 7986798679)) (node (node (lf 5435957257) (lf 109963242962996) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1130507970141470742) (lf 11879702699) (lf 11879702699)) (lf 5704933443) (lf 3293455)) (node (node (lf 963870386419859607) (lf 125356540411958) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12953526455) (lf 1130517867491098672) (lf 12953526455) (lf 12953526455)) (lf 105784551419033653416149022) (lf 3539285)) (node (node (lf 12819095707) (lf 1026938376207122504) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 1071957876316946452) (lf 141300197630113) (lf 141300197630113)) (lf 16712016103) (lf 105562444922938))) (node (node (node (lf 10268778629) (lf 10201579544) (lf 10268778629) (lf 10268778629)) (node (lf 12416508041) (lf 136354743697528) (lf 12416508041) (lf 12416508041)) (lf 927853687049044106) (lf 141303956185273)) (node (node (lf 1812111379) (lf 1008905281033994292) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1130525562596212762) (lf 106114751783085) (lf 106114751783085)) (lf 186922681532436) (lf 3178789)) (node (node (lf 101715094446217) (lf 15302492218) (lf 101715094446217) (lf 101715094446217)) (node (lf 32439015923739) (lf 1130517868430622782) (lf 32439015923739) (lf 32439015923739)) (lf 1585320401457250336) (lf 3285391)) (node (node (lf 10805829785) (lf 14362968150) (lf 10805829785) (lf 10805829785)) (node (lf 1859779) (lf 999900282681540634) (lf 1859779) (lf 1859779)) (lf 16040706222) (lf 119860458774618)))) (node (node (node (node (lf 286739) (lf 819749700382408728) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8265123246295321624660) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 1044936280029069354) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023669)) (node (node (lf 112711552835717) (lf 119860459044954) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 1103509461182251016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1712335) (lf 1720444884026638398)) (node (node (lf 12147925139) (lf 8043645207327418089526) (lf 12147925139) (lf 12147925139)) (node (lf 169328347856916) (lf 1130507971080994852) (lf 169328347856916) (lf 169328347856916)) (lf 52232909840411) (lf 3424565)) (node (node (lf 10403094669) (lf 1026930679088742464) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 16443572328) (lf 69823216705591) (lf 69823216705591)) (lf 1035953273856082082) (lf 3506559))) (node (node (node (lf 1409359877) (lf 125354526588952) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 1035953272982913110) (lf 12148121765) (lf 12148121765)) (node (lf 126458200178882) (lf 14899675230) (lf 126458200178882) (lf 126458200178882)) (lf 2040053)) (node (node (lf 1695883) (lf 136354744074360) (lf 1695883) (lf 1695883)) (node (lf 846773498580074636) (lf 1130534357749841932) (lf 846773498580074636) (lf 846773498580074636)) (lf 123709085556937) (lf 3178761)) (node (node (lf 47832447000599) (lf 954863185017077814) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 1130500274902138922) (lf 105015642841239) (lf 105015642841239)) (lf 14832804045) (lf 3506497)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 8191237149027105013768) (lf 175926222913568) (lf 175926222913568)) (lf 16577798375) (lf 112162266767412))) (node (node (node (lf 11074183301) (lf 8265105198911463276568) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 14630764634) (lf 12282290339) (lf 12282290339)) (node (lf 128106595131529) (lf 122059750096976) (lf 128106595131529) (lf 128106595131529)) (lf 16712130743)) (node (node (lf 9731940489) (lf 116560312827956) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 16845553686) (lf 11745452199) (lf 11745452199)) (lf 14698586323) (lf 3277079)) (node (node (lf 13745439023113) (lf 112163071459386) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 1130531061630828592) (lf 16711622839) (lf 16711622839)) (lf 123710025162959) (lf 3391835)) (node (node (lf 14966841503) (lf 15302459464) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595480224) (lf 8191120063133374562326) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15638241481) (lf 15301296139))) (node (node (node (lf 900803498022609028) (lf 12081004596) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879620745) (lf 1130480481410842632) (lf 11879620745) (lf 11879620745)) (lf 114912724082885) (lf 1121531563521933496)) (node (node (lf 12013707411) (lf 126455917625396) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 1130494776672829472) (lf 106114751766673) (lf 106114751766673)) (lf 1098995421161226388) (lf 3162407)) (node (node (lf 828750302635278484) (lf 116556688949306) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1414162721943142426) (lf 1130531062570352702) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123709890896033) (lf 3391859)) (node (node (lf 12953329817) (lf 125359359623264) (lf 12953329817) (lf 12953329817)) (node (lf 46734143692867) (lf 127553684439066) (lf 46734143692867) (lf 46734143692867)) (lf 909393) (lf 1117009265149542484)))) (node (node (node (node (lf 1138821) (lf 963864888458526744) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1008922873220038740) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 114361021104176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007219)) (node (node (lf 253969) (lf 125358554054740) (lf 253969) (lf 253969)) (node (lf 783720904639398026) (lf 1130488178260787212) (lf 783720904639398026) (lf 783720904639398026)) (lf 14966972619) (lf 141303889002688)) (node (node (lf 12147957909) (lf 9150449851752004452406) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 1130534359360454692) (lf 101716973625493) (lf 101716973625493)) (lf 120410684874907) (lf 3424567)) (node (node (lf 12684894357) (lf 112163071967296) (lf 12684894357) (lf 12684894357)) (node (lf 106115691372719) (lf 1130534363252768862) (lf 106115691372719) (lf 106115691372719)) (lf 1099005867797004484) (lf 83572212875288))) (node (node (node (lf 2483134469) (lf 8265006119719660945432) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 126458199326806) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 1071984267011932264) (lf 57729259970569) (lf 57729259970569)) (lf 2023543)) (node (node (lf 927837191354318986) (lf 1409150) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228259887) (lf 1130525562193559572) (lf 4228259887) (lf 4228259887)) (lf 8265082710607389065360) (lf 3178765)) (node (node (lf 84023517546408279781031942) (lf 8265123229802647207990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 1130517867088445482) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690034775) (lf 3408201)) (node (node (lf 4228112407) (lf 125357211500608) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 122054918258696) (lf 106115691389105) (lf 106115691389105)) (lf 1908841) (lf 12080734260))) (node (node (node (lf 73735) (lf 119856968712216) (lf 73735) (lf 73735)) (node (lf 1035927981531652258) (lf 1117018066946818144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175256455500754599946) (lf 130857453863016) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1117028512710705334)) (node (node (lf 10805715081) (lf 117659824472116) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 1130493676758532122) (lf 16040452263) (lf 16040452263)) (lf 14430134467) (lf 3195163)) (node (node (lf 88520954929301) (lf 1008911876090232890) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622745) (lf 138002669437008) (lf 12416622745) (lf 12416622745)) (lf 1008928926708973726) (lf 3375457)) (node (node (lf 35736342700049) (lf 136352864600136) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 104463671476246) (lf 5033730115) (lf 5033730115)) (lf 8523735143) (lf 1138746))) (node (node (node (lf 614411) (lf 963870387358842934) (lf 614411) (lf 614411)) (node (lf 15637717129) (lf 1130491476527284232) (lf 15637717129) (lf 15637717129)) (lf 990906280989769924) (lf 2056413)) (node (node (lf 14161207443) (lf 112162400321590) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1130507970812559392) (lf 3691421747) (lf 3691421747)) (lf 1540295950055694418) (lf 3309863)) (node (node (lf 1269787) (lf 125358956036154) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1130517869235929162) (lf 12685058221) (lf 12685058221)) (lf 1153045214564941984) (lf 3424633)) (node (node (lf 15101075617) (lf 126459139686502) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289283) (lf 1044936279357980704) (lf 117111747289283) (lf 117111747289283)) (lf 7449747505) (lf 119856096591962)))) (node (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 125358553677908) (lf 1351717) (lf 1351717)) (node (lf 15503843529) (lf 999903583229689918) (lf 15503843529) (lf 15503843529)) (lf 2023603)) (node (node (lf 647215) (lf 14362706006) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1130496974353940492) (lf 97318390292645) (lf 97318390292645)) (lf 16040845519) (lf 3252619)) (node (node (lf 12147925125) (lf 954875283403079734) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 1130507971215212582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9224362949183415074970) (lf 3440955)) (node (node (lf 990895282853200020) (lf 1026938375670251584) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105565935550622) (lf 87970057289736) (lf 105565935550622) (lf 105565935550622)) (lf 1099005867796758692) (lf 13691617419))) (node (node (node (lf 4630814725) (lf 918844285347495960) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 1026943874973302874) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077006856) (lf 127556100358206) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 8121147447)) (node (node (lf 3288473613) (lf 12080070708) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 1130494776001740822) (lf 7449468971) (lf 7449468971)) (lf 1008921229187940496) (lf 3162383)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1130534359763107882) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825364451415) (lf 3375445)) (node (node (lf 10805829783) (lf 954875284611039304) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 1044936278015803404) (lf 141300197744817) (lf 141300197744817)) (lf 136904835916005) (lf 954863185889493046))) (node (node (node (lf 9739988966106397196292) (lf 1035953268822163480) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 1117019166726881382) (lf 15637733541) (lf 15637733541)) (lf 113813212455107) (lf 25233924214)) (node (node (lf 14027071633) (lf 119858847760436) (lf 14027071633) (lf 14027071633)) (node (lf 4362477615) (lf 138001058578458) (lf 4362477615) (lf 4362477615)) (lf 46734814781461) (lf 3178785)) (node (node (lf 101715631349911) (lf 112163608395834) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184537) (lf 138004280049768) (lf 136902151184537) (lf 136902151184537)) (lf 1843297) (lf 3514795)) (node (node (lf 10625612834976808763408) (lf 14228750420) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 127553416003606) (lf 14161584323) (lf 14161584323)) (lf 8523735087) (lf 12885426187))) (node (node (node (lf 1663115) (lf 119858310889530) (lf 1663115) (lf 1663115)) (node (lf 15637880969) (lf 1130500272620437512) (lf 15637880969) (lf 15637880969)) (lf 1695823) (lf 2007261)) (node (node (lf 1220629) (lf 1008906378532044854) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 16442982432) (lf 12282405043) (lf 12282405043)) (lf 14967038163) (lf 3260715)) (node (node (lf 10404368998033136959498) (lf 123153758814266) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356244535) (lf 1130531063375659082) (lf 35738356244535) (lf 35738356244535)) (lf 1859683) (lf 3539321)) (node (node (lf 1335331) (lf 15436709990) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 122056528871456) (lf 125907840344261) (lf 125907840344261)) (lf 7047094321) (lf 1867787))))) (node (node (node (node (node (lf 286725) (lf 16644137080) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 1026938377012428884) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 8781587019075087368230) (lf 117111747289221) (lf 117111747289221)) (lf 811059)) (node (node (lf 13758505101) (lf 12886310976) (lf 13758505101) (lf 13758505101)) (node (lf 1044936280432230536) (lf 16442785800) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 7449731147) (lf 1720444884563640414)) (node (node (lf 10268876947) (lf 918839889314185270) (lf 10268876947) (lf 10268876947)) (node (lf 819754100241744018) (lf 1130496975964553252) (lf 819754100241744018) (lf 819754100241744018)) (lf 16577650839) (lf 3260721)) (node (node (lf 981871590588432522) (lf 1032250) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956079) (lf 1130531063778312272) (lf 69823350956079) (lf 69823350956079)) (lf 15369789603) (lf 3383707))) (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 1026943874704867414) (lf 99517413499043) (lf 99517413499043)) (node (lf 126457663258818) (lf 1044942878038360132) (lf 126457663258818) (lf 126457663258818)) (lf 1859763)) (node (node (lf 1695889) (lf 123156846067808) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 1130517865075179532) (lf 792728653582860428) (lf 792728653582860428)) (lf 114912858317001) (lf 3514795)) (node (node (lf 1237015) (lf 1026937275487518774) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1130525563401519142) (lf 101717107957911) (lf 101717107957911)) (lf 15101305045) (lf 3375425)) (node (node (lf 2214846491) (lf 119859653066816) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 1071957875511640072) (lf 175926223028272) (lf 175926223028272)) (lf 13208400238713586335782) (lf 1409163))) (node (node (node (lf 10000375941) (lf 13691453464) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 15302606938) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399305) (lf 122058944790596) (lf 14027399305) (lf 14027399305)) (lf 7986667575)) (node (node (lf 3288604689) (lf 125358017249332) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1130514567211335702) (lf 11879702695) (lf 11879702695)) (lf 6107619411) (lf 3227925)) (node (node (lf 963870386419851410) (lf 126456051843126) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719513) (lf 16443113520) (lf 106115288719513) (lf 106115288719513)) (lf 105785658228184424664121374) (lf 3359063)) (node (node (lf 14966579355) (lf 1026940575230410824) (lf 14966579355) (lf 14966579355)) (node (lf 7121298999747529801888) (lf 104463537258516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15638257865) (lf 13691347002))) (node (node (node (lf 13490004101) (lf 819754099771097140) (lf 13490004101) (lf 13490004101)) (node (lf 15637880999) (lf 136354877866086) (lf 15637880999) (lf 15637880999)) (lf 981897982156300426) (lf 1153058410315284712)) (node (node (lf 1812127763) (lf 1035953270701211700) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 1130531060154433562) (lf 12953460911) (lf 12953460911)) (lf 117112149942421) (lf 3195173)) (node (node (lf 101715631349897) (lf 1671226) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414164371814629418) (lf 16443228222) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 193520556703776) (lf 3457393)) (node (node (lf 12953329823) (lf 117661435412566) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 1044936278955327514) (lf 14161633475) (lf 14161633475)) (lf 131407076245678) (lf 15302492167)))) (node (node (node (node (lf 548883) (lf 864785696656195608) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 981901275455766612) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 936849889374634032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056437)) (node (node (lf 13758734477) (lf 123158993928288) (lf 13758734477) (lf 13758734477)) (node (lf 1342097980609806346) (lf 1130531058946473992) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 14966989007) (lf 17249018081)) (node (node (lf 14295408787) (lf 8265006136212335362102) (lf 14295408787) (lf 14295408787)) (node (lf 1387137825643986964) (lf 1130514568150859812) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1558297154224275530) (lf 3506485)) (node (node (lf 12684845205) (lf 109964048269376) (lf 12684845205) (lf 12684845205)) (node (lf 96111964126363120197550110) (lf 16443621486) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 128108474425541) (lf 3539327))) (node (node (node (lf 2483101701) (lf 1035911484024504344) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 15302574166) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 15570763880) (lf 1646665) (lf 1646665)) (lf 2007269)) (node (node (lf 1433759) (lf 15302230142) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1130488178797658132) (lf 1433647) (lf 1433647)) (lf 123709085556881) (lf 3211529)) (node (node (lf 84022336846697872777953286) (lf 8486466144289054965814) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 138001058709546) (lf 105015642742935) (lf 105015642742935)) (lf 1810645) (lf 3522881)) (node (node (lf 2080595991) (lf 1008911878103760960) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 114358336749576) (lf 106115691421881) (lf 106115691421881)) (lf 15638257831) (lf 125356406300724))) (node (node (node (lf 13221666949) (lf 1026938372985896984) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 1117012562812010586) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 127557308317776) (lf 128107132035209) (lf 128107132035209)) (lf 16577781975)) (node (node (lf 10805715085) (lf 8043744285419708792884) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1130525562327777302) (lf 12819226795) (lf 12819226795)) (lf 14295916739) (lf 3293463)) (node (node (lf 18143619768329) (lf 954868679756480570) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297241) (lf 1130534360165761072) (lf 136901614297241) (lf 136901614297241)) (lf 123710025162911) (lf 3277151)) (node (node (lf 8191210140627843104918) (lf 1117018065336205384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933327044768) (lf 12349259798) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16712016073) (lf 15301959738))) (node (node (node (lf 106507) (lf 98967590256692) (lf 106507) (lf 106507)) (node (lf 15637815461) (lf 1130484879457419272) (lf 15637815461) (lf 15637815461)) (lf 114912724082829) (lf 1153058410180968632)) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 1130496975696117792) (lf 12953460881) (lf 12953460881)) (lf 9003002017000365523092) (lf 3211559)) (node (node (lf 828746454143238280) (lf 125358687567930) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 1130534361105285182) (lf 12953559221) (lf 12953559221)) (lf 141302345375905) (lf 3252619)) (node (node (lf 15100813465) (lf 15034056800) (lf 15100813465) (lf 15100813465)) (node (lf 1459205866317692932) (lf 7674638256163890004000) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 909361) (lf 1008926172627337306)))) (node (node (node (node (lf 1204357) (lf 11543969816) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1035953272848695380) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 127555160834096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2056439)) (node (node (lf 385041) (lf 14228488276) (lf 385041) (lf 385041)) (node (lf 95669055742090) (lf 1130491476795719692) (lf 95669055742090) (lf 95669055742090)) (lf 16040714443) (lf 3187075)) (node (node (lf 14295441557) (lf 864791192469504054) (lf 14295441557) (lf 14295441557)) (node (lf 9002857885867424759972) (lf 1130496976098770982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224371956933029675210) (lf 3522871)) (node (node (lf 14832378005) (lf 1026937276158607424) (lf 14832378005) (lf 14832378005)) (node (lf 106115691372703) (lf 1130534363923857512) (lf 106115691372703) (lf 106115691372703)) (lf 1099005867797004452) (lf 98967590363188))) (node (node (node (lf 4630618117) (lf 1026926278357811224) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 1035945570495938646) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 114361960628286) (lf 57729796874249) (lf 57729796874249)) (lf 8523817079)) (node (node (lf 1187857) (lf 8486322028001467220020) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1130488178931875862) (lf 7449485359) (lf 7449485359)) (lf 941365585509941392) (lf 3195149)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 16845717546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701915) (lf 3457353)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 127552476479496) (lf 106115691389089) (lf 106115691389089)) (lf 8121032807) (lf 1116991672963498036))) (node (node (node (lf 188423) (lf 981868290106933272) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 125359358984288) (lf 11879637157) (lf 11879637157)) (lf 1486230763019452426) (lf 2039929)) (node (node (lf 11879456905) (lf 963869284760207412) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1130494776270176282) (lf 16040583343) (lf 16040583343)) (lf 14430134419) (lf 3244315)) (node (node (lf 84122774184073) (lf 125357210992698) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 2007224) (lf 16711622837) (lf 16711622837)) (lf 1008928926708908190) (lf 3408225)) (node (node (lf 53328528744465) (lf 13422805064) (lf 53328528744465) (lf 53328528744465)) (node (lf 6644342851) (lf 114359276273686) (lf 6644342851) (lf 6644342851)) (lf 7449927759) (lf 136348770959418))) (node (node (node (lf 1155211) (lf 12215222326) (lf 1155211) (lf 1155211)) (node (lf 12416589961) (lf 1130493675550572552) (lf 12416589961) (lf 12416589961)) (lf 990906280989769868) (lf 2056381)) (node (node (lf 12013756563) (lf 954863182198292534) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1130511269347491872) (lf 3959857203) (lf 3959857203)) (lf 12618104422856248672278) (lf 3162411)) (node (node (lf 50031738740763) (lf 14630469690) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548469) (lf 16443326538) (lf 1548469) (lf 1548469)) (lf 9445746397716005126304) (lf 3449251)) (node (node (lf 123708011454617) (lf 1867980) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311491) (lf 1071957877122252832) (lf 125907840311491) (lf 125907840311491)) (lf 860241) (lf 123154631475296)))) (node (node (node (node (lf 1335435) (lf 819738698957897752) (lf 1335435) (lf 1335435)) (node (lf 160531180961796) (lf 126458065109076) (lf 160531180961796) (lf 160531180961796)) (node (lf 15503909065) (lf 1044939579503476798) (lf 15503909065) (lf 15503909065)) (lf 2056419)) (node (node (lf 81605370723245044590002182) (lf 117659287928918) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1130500272888872972) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 3293443)) (node (node (lf 14295408773) (lf 981896881167351862) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1130514568285077542) (lf 1499191) (lf 1499191)) (lf 15101305051) (lf 3211583)) (node (node (lf 990895282853200012) (lf 117660629778496) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105565935485086) (lf 882806691161735176) (lf 105565935485086) (lf 105565935485086)) (lf 1892455) (lf 116559776407636))) (node (node (node (lf 9463472261) (lf 1026930676404387864) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 123159932829786) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399365) (lf 130854635290686) (lf 14027399365) (lf 14027399365)) (lf 8523800679)) (node (node (lf 5435957261) (lf 1026926280236859444) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1130496975025029142) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 3211535)) (node (node (lf 819742003801809042) (lf 1008906380545622070) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 106115288719541) (lf 138001058758704) (lf 106115288719541) (lf 106115288719541)) (lf 69825364451407) (lf 3391829)) (node (node (lf 12819112095) (lf 13691846728) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 82473304375316) (lf 141300197744801) (lf 141300197744801)) (lf 128108608659657) (lf 12214255627))) (node (node (node (lf 79791760533807327459983364) (lf 15302066200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 126459139047526) (lf 12416589991) (lf 12416589991)) (lf 120410416455883) (lf 25233924200)) (node (node (lf 14027202705) (lf 981883683269722164) (lf 14027202705) (lf 14027202705)) (node (lf 4362477585) (lf 1130507970409906202) (lf 4362477585) (lf 4362477585)) (lf 186922681647172) (lf 3211553)) (node (node (lf 101715094462601) (lf 125357747929146) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 138004682702958) (lf 16711622809) (lf 16711622809)) (lf 53332689952801) (lf 3309923)) (node (node (lf 10625756950164884619280) (lf 1008923977966157910) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235326147) (lf 130851950936086) (lf 15235326147) (lf 15235326147)) (lf 69826438291535) (lf 12886040640))) (node (node (node (lf 1155085) (lf 123156845822010) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 138001058430984) (lf 828759099600830600) (lf 828759099600830600)) (lf 5436465227) (lf 2007229)) (node (node (lf 46732801122323) (lf 125356539854902) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 16845635616) (lf 12148170915) (lf 12148170915)) (lf 14430134423) (lf 3309867)) (node (node (lf 10404369013426501148682) (lf 126459138850874) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35738356244511) (lf 1130534361910591562) (lf 35738356244511) (lf 35738356244511)) (lf 6913024067) (lf 3187075)) (node (node (lf 2617548835) (lf 16644669560) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 127554087092256) (lf 125908377215173) (lf 125908377215173)) (lf 1657385142991847472) (lf 1867915))))) (node (node (node (node (node (lf 548869) (lf 1032203) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 130853024677926) (lf 125907840311429) (lf 125907840311429)) (lf 679987)) (node (node (lf 11610988677) (lf 125357748748360) (lf 11610988677) (lf 11610988677)) (node (lf 1044936280432214152) (lf 16845438984) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 7449862223) (lf 1720444884563640382)) (node (node (lf 99516071190675) (lf 7822284278442500816950) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 1130500274499485732) (lf 1482805) (lf 1482805)) (lf 1108007568553951382) (lf 3375413)) (node (node (lf 10805797013) (lf 136347898544186) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956063) (lf 1130534362313244752) (lf 69823350956063) (lf 69823350956063)) (lf 15504007363) (lf 3408255))) (node (node (node (lf 873787397950750852) (lf 819738703521300504) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565667) (lf 123159664394326) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200129730) (lf 13960151120) (lf 126458200129730) (lf 126458200129730)) (lf 1728691)) (node (node (lf 1302667) (lf 126459139424358) (lf 1302667) (lf 1302667)) (node (lf 846773498580123788) (lf 16442818572) (lf 846773498580123788) (lf 846773498580123788)) (lf 123709085573325) (lf 3547567)) (node (node (lf 47830433718291) (lf 8486457137089800208438) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091751) (lf 1130531060959739942) (lf 105015777091751) (lf 105015777091751)) (lf 15101305037) (lf 3408193)) (node (node (lf 2214846487) (lf 981890280339488832) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 104462731952136) (lf 175926223028256) (lf 175926223028256)) (lf 15638257891) (lf 136350985707640))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 126458467762266) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012041) (lf 127556503011396) (lf 15638012041) (lf 15638012041)) (lf 16712130791)) (node (node (lf 5436088337) (lf 13691682868) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1130517865746268182) (lf 12819243183) (lf 12819243183)) (lf 5839151123) (lf 3162391)) (node (node (lf 1253401) (lf 12214845494) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 16845766704) (lf 136902151184567) (lf 136902151184567)) (lf 105785658223678075989245982) (lf 3424599)) (node (node (lf 12819095703) (lf 1026943873765343304) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545776) (lf 122055723565076) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136904835899593) (lf 116557561364538))) (node (node (node (lf 13490069641) (lf 900818893063913524) (lf 13490069641) (lf 13490069641)) (node (lf 15637733513) (lf 1117019159881777254) (lf 15637733513) (lf 15637733513)) (lf 981896882577490058) (lf 9445854497302812360888)) (node (node (lf 10134659219) (lf 15302295604) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 1130534358689366042) (lf 12953460909) (lf 12953460909)) (lf 1098999269653364932) (lf 3227941)) (node (node (lf 6789122479188201341064) (lf 13691240506) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414164371814629402) (lf 16845881406) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123710025113761) (lf 3482023)) (node (node (lf 15100813471) (lf 14631403610) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 114359544709146) (lf 15235375299) (lf 15235375299)) (lf 131407076245678) (lf 1671179)))) (node (node (node (node (lf 548899) (lf 900814493675225112) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1026943874570649684) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 12349472816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007267)) (node (node (lf 7527046280383705464964) (lf 1671340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1342104577880973322) (lf 1130534357481406472) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 16040730831) (lf 17249018049)) (node (node (lf 117110136283283) (lf 1026926280371077174) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347742228) (lf 16443015204) (lf 169328347742228) (lf 169328347742228)) (lf 1558297154224275482) (lf 3522869)) (node (node (lf 14832328845) (lf 125358017347648) (lf 14832328845) (lf 14832328845)) (node (lf 96114251527134608588390430) (lf 16846274670) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 125909316706469) (lf 94568201674776))) (node (node (node (lf 4630585349) (lf 10201022488) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 1117018066275729494) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 15973417070) (lf 57729796874309) (lf 57729796874309)) (lf 2007253)) (node (node (lf 1695903) (lf 15436447846) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 1130507970007253012) (lf 3288719403) (lf 3288719403)) (lf 123709085524113) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 117659958689846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 1130507971483648042) (lf 135801968320663) (lf 135801968320663)) (lf 1810637) (lf 3547567)) (node (node (lf 4228112411) (lf 1035953271506518080) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 8191291192222633558024) (lf 106115691421873) (lf 106115691421873)) (lf 16040911015) (lf 12080021511))) (node (node (node (lf 13221798021) (lf 963853891597418520) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 1035953273654001760) (lf 12282355879) (lf 12282355879)) (node (lf 1044949476249731208) (lf 130855843250256) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577781943)) (node (node (lf 11879456909) (lf 8265105214304626065460) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1130534358420930582) (lf 16040452267) (lf 16040452267)) (lf 14295916691) (lf 3490073)) (node (node (lf 18143619751945) (lf 963875879145439290) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 138001461477438) (lf 12953526453) (lf 12953526453)) (lf 122610245099727) (lf 3293535)) (node (node (lf 1318945) (lf 125357748371528) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 1044936278686892054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1117020816129425608) (lf 475143))) (node (node (node (lf 221195) (lf 900819992575541302) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 1130485978969063432) (lf 12416491657) (lf 12416491657)) (lf 112713566560397) (lf 2056411)) (node (node (lf 10403111059) (lf 12080627764) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1130500274231050272) (lf 864788446912544912) (lf 864788446912544912)) (lf 1098999269653250196) (lf 3227943)) (node (node (lf 828750302635278472) (lf 117656200593466) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559213) (lf 16443277380) (lf 12953559213) (lf 12953559213)) (lf 1153045214564942032) (lf 3375481)) (node (node (lf 12953329809) (lf 1117015866581385312) (lf 12953329809) (lf 12953329809)) (node (lf 117111478853827) (lf 936849888300892192) (lf 117111478853827) (lf 117111478853827)) (lf 7449944145) (lf 14630871130)))) (node (node (node (node (lf 1335429) (lf 1116987275789402136) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 15302557780) (lf 15235113123) (lf 15235113123)) (node (lf 15503794371) (lf 130853695766576) (lf 15503794371) (lf 15503794371)) (lf 2023651)) (node (node (lf 647175) (lf 116559776301140) (lf 647175) (lf 647175)) (node (lf 94569476931722) (lf 1130493675819008012) (lf 94569476931722) (lf 94569476931722)) (lf 1827023) (lf 3219847)) (node (node (lf 99516071190661) (lf 918844287360761910) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 1130500274633703462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9224371956933029675162) (lf 3359035)) (node (node (lf 846764701211852940) (lf 116561118134336) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 864796144030826654) (lf 81372987424776) (lf 864796144030826654) (lf 864796144030826654)) (lf 9003056068993060733092) (lf 100067101990966))) (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 14362329174) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477237857751474244) (lf 8781587032269226901566) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 8121147495)) (node (node (lf 1140957193) (lf 100067638165556) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1130491477466808342) (lf 3154468903) (lf 3154468903)) (lf 1008921229322190992) (lf 3260685)) (node (node (lf 118209782161559) (lf 981884782781349942) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1130525563669954602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825498701911) (lf 3539273)) (node (node (lf 6375858207) (lf 12885934144) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 130851011411976) (lf 141300197744825) (lf 141300197744825)) (lf 7047274569) (lf 100064886734902))) (node (node (node (lf 319495) (lf 1026943870544117784) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 1117015861346893920) (lf 12416508069) (lf 12416508069)) (lf 1486237360290619402) (lf 206716307161192)) (node (node (lf 14026940553) (lf 8265123228703135580212) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 1130496975293464602) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698569923) (lf 3277083)) (node (node (lf 101715094462613) (lf 12885426234) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 2056376) (lf 12953526425) (lf 12953526425)) (lf 1008928926440472734) (lf 3440993)) (node (node (lf 53330676293657) (lf 125358554316884) (lf 53330676293657) (lf 53330676293657)) (node (lf 1614019) (lf 8781587010278994346006) (lf 1614019) (lf 1614019)) (lf 7449927727) (lf 9329164346))) (node (node (node (lf 1269899) (lf 100067101884470) (lf 1269899) (lf 1269899)) (node (lf 15637881009) (lf 1130494775062216712) (lf 15637881009) (lf 15637881009)) (lf 990904631520952460) (lf 2105565)) (node (node (lf 14161240211) (lf 963870381587251254) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 1130514567882424352) (lf 3557187619) (lf 3557187619)) (lf 1540295949585891350) (lf 3195179)) (node (node (lf 50031738707987) (lf 119855223881786) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548461) (lf 16845979722) (lf 1548461) (lf 1548461)) (lf 1153045214564843680) (lf 3473785)) (node (node (lf 123708011454609) (lf 136354744336504) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 104464342564896) (lf 125908377182403) (lf 125908377182403)) (lf 860209) (lf 126459138850823)))) (node (node (node (node (lf 1597579) (lf 7084369463003828371480) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 14228111444) (lf 11611185315) (lf 11611185315)) (node (lf 15503909059) (lf 1071961177267748926) (lf 15503909059) (lf 15503909059)) (lf 2056403)) (node (node (lf 1187979) (lf 14631141466) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 138001058463756) (lf 95119232770189) (lf 95119232770189)) (lf 5436465225) (lf 3318163)) (node (node (lf 14295670933) (lf 125358017265718) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 1130517866820010022) (lf 34638307581975) (lf 34638307581975)) (lf 14832853205) (lf 3244351)) (node (node (lf 990895282450497676) (lf 963875881829974080) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015575691422) (lf 936849886690279432) (lf 105015575691422) (lf 105015575691422)) (lf 61029942616103) (lf 117659288035414))) (node (node (node (lf 10000343173) (lf 1008918476918358040) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 9150593986731289870426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 8560289153779092930622) (lf 15638012101) (lf 15638012101)) (lf 8523800663)) (node (node (lf 2214731785) (lf 105565196386356) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1130500273559961622) (lf 7449468967) (lf 7449468967)) (lf 5839167571) (lf 3244303)) (node (node (lf 963857191877664914) (lf 1035953270835429430) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416639157) (lf 1130507971886301232) (lf 12416639157) (lf 12416639157)) (lf 69825364451359) (lf 3424597)) (node (node (lf 14966595743) (lf 1117004871196672072) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 87970862596116) (lf 106115288670369) (lf 106115288670369)) (lf 15638257893) (lf 12214951990))) (node (node (node (lf 9740205138888510980100) (lf 125354527146008) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 16644866168) (lf 11879637129) (lf 11879637129)) (lf 120410282221763) (lf 141303956299961)) (node (node (lf 1204243) (lf 1026943872423166004) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430800) (lf 1130517866014703642) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 186922681647124) (lf 3244321)) (node (node (lf 88520954912905) (lf 119860458373178) (lf 88520954912905) (lf 88520954912905)) (node (lf 9150449853405433594008) (lf 1130511271360757822) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 193520556818512) (lf 3424615)) (node (node (lf 10625756967207516225552) (lf 125358688534614) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663171) (lf 8781695096670051434518) (lf 1663171) (lf 1663171)) (lf 16040902862) (lf 105561572507659))) (node (node (node (lf 1206973497100812292) (lf 1409082) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1044936280432230564) (lf 1130507969201946632) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 6376005711) (lf 1810621)) (node (node (lf 46732801155093) (lf 12214288438) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 1130525562998865952) (lf 12148170899) (lf 12148170899)) (lf 16577716439) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 1867834) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 16443375696) (lf 69823350956091) (lf 69823350956091)) (lf 1594330349826490402) (lf 3219847)) (node (node (lf 2885984291) (lf 1671294) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 130852622024736) (lf 117111478853765) (lf 117111478853765)) (lf 974931) (lf 15301853191))))))
set_option maxRecDepth 524288 in
private def p25056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c454f82df0dfe1c0434a86970dea1ad403f8005051900265c78d390122348c68582d1012e06f468b839d073e0cb459e8a9f074219bc004847b0902121c3d280b301b607dc2aa8b82812f0b4433a8671012e0f3c1cc839d063a0cb40e581c3167a01c456085f11936099c5ad4097857601c46918d0b05a2095c193826307320e7c1d081cb038e025c6998009152a2a4454b8cfd14d534ce5778b0714f633f455f400980e202ec00440978cde025c2428ca51a6534e60488d231a1634e45c74d4180b6000c0964b0980fe0b7c35a877f0e010246048825701220b4403a8d31171e19d43388b090346072c0e381c3037a0f3c1cc831d04b22b0459e8d3f193534f63b686c89a6b1b2467ac76d0d7d326e53e8055056a03045788adb1a7a053407286c1193604b2584c2d119ea024403a8d31171e19d4338839d073e02cc1d083cf065a06243378d351612350463a8d43035a17cc5634d438be62b7a6a0cd4115c606d455a4d41835a06c45664d35967a34fc23d80090182096412d85f11519002615a82df19fe1bfc00480550d2a34d455e4d3f80de01c456b409185a201d46988b8f0cea19c4048839d073e0e84193832d19ea0f3c0598189165a2b0459e8adb057606b4037847b00aa33fc0648d3b89162d4a584cad9035a2afa55cc77d0d8d024616880751a622e3c0d181cb038e070c0de8d3900e20aec0488b0715722b4c5748b11018a121c34d814d1612098c53a4091971e0b4403a8d311a720aec03881bd038e072c0d1809115de2afc5a4848719fa34ec53d469b80aa1a6a69dc263167933f602a802d017e053402d809d19fa1aaa048cb8f05a201d46988d3903fe0aec03881bd0386071c0e581a3015e19d415180911a760c9c1cc83a105be1bfc34a8d358dea0a32048c0750cde024406280c91a6a2be46868af69a7b2b045ac8055090e027269dc0750cde17cc5608b5300aa34d46868b509a732cac59682651a6f17c459c4d35857601c43378485113e0a3437b86970d7a02740628ad10a162bfa67ac6750ce202840668cf49a670aec0388b4115ee2de4062848719fd34c610782989a5f10f42074d2d876634ae19383989a530b1c173839c9a4f0e8418e83989a1319bc67d8cff170e33e46844ca385be328c1214d258a1605ea691c675054e0aac03c82cd1a3d34861558d1f84120a6268ec1bd0cde15642a880b103e60e7268dc09d0da61dfc35e4d19837a0b1c1dc839c9a2f06f41da839c8d37039404e86bb0d7a1afc34a86970d361b6c36986c903ba05ec299812e9a0f070c6784b7181ce04f224fc0c51a0e015c0ed86db0dbe1a5434d86bb0dd61abc04e824500c2016c2ce849f005e2e1c63b8b709a2b090c689c6cb0ec61bc2688c12d00b6343e363877d0d55342e03c8d0a9a1b11b42324c9180f6324234fc6f3013a1a7c3614d018cde3402685c2cd0529342663a8b929a0f068c33781a5034e2b9c5678d0580ee3402681c20304853406077818499ff0b7c04e86ff19fb1df435d4cfb8cde032416f86ff0d2a1aec04e847d19ed077e2ad81de99f319bc2418cf7994a2df23b2c0a101460e7a351c6a30ec933d61e7839c98c3318432b4cf3846627da678c66f19df01dc0c24c658c6a31921cdc61f0c2a109421384970a0d0e661cd80ad073133b616a85e7015e0e72657c4a10b7232ba38ac62f07f214ac27346a78d4e1c52675c62f0cd1084610882130c5132de1b8852f196d33a631585c10cc9339e26f8ce58e82196c352c6a50ef11aa6354878299c704dc19b4ce1810a11e266fc6350d1133761858cdb8ee233663c0870899ab18c466a46a98d521dbc32d4cd78c8613ca66ac2fb062d334e07d830a99a3192c315868f068e19a2667c6070615333631a865a9997325c0134cc98d521c9239fc561097e1d5c39f84de998f1d64352872b074d330631584c91981331632086889987075c1d34cc1823e13a2388c7850e2132fe31784c90a5a04542744cbd8f061e143834cbb85e60c2a65cc12b06451cfe3ba873e8d9f1a9436746a18d421c4c19147458f0a1d12385c7750e1532de0f78085033932d6322812b09e932ce1b8868099630b740e983aa995f195c656c55f09771dcc3ba8756896312c405284ba8b2718b42c94cab8c820e0c1904ca9897e1372653c01500461032652c07b09220f7c23449f78c620d3c1b6831493e727dc2da89f28cdb1a343364ca38dd632863be86fe993f0dbc3404c9d884a1934211415f81a6057c0354c9b8ec61b2a2d5c4910b4f10942d385ab0c5132660558026992f082c1068628992b12442114c9380f62a24648c49308d1323e33286470c9210aa646c49b0165322e29384749913185c3118506990f1a3c3364c858c8e19aa641c52708f13206315866c98ff123425c4c7d81b20bba2b5c56d0ad61a0263dca810a162a2263cc5070c9a31da230c07b07b2118263bc48b087a154e1eb84248aa3154c057855098df122c6374c75837e159c246855498e7122c222842498e3035c224806a88c311ac244846098df111425c4c6d847a08a401346118c3e1844635c52f06ee1a02634c52f0d01319e31386190692094419b44a9895212bc0594c658cb2318e3438c618ede317e3c2878298bb18e432d4c5b8c76196a62cc4cd099e009a62bc2f906f60d9262ac20f0596094a286c533098a14324f7c4a113dd) (q (ReplayFast.packedGroup 6 0xdfc477886305ea0dac38b87850e0e0c2c07d87d181fe13a450f44a990fe22cc1bf888486fb015c56b8d3f1a8d06a66648add105e19d433887d115aa06a41be83c707960d0c25447d195ba14fc33a86711a621f6c3e8887f11660dfc4428343078d1f4633a87d08fb72b7433a86eb0fa30a8c12b8ada8f7b371c4ab46eb9b9621fa1bec82f0a7e332433a8671048206a41d083c707960d0c1ab837c8a7f19d403c8075054e1e92254c66f037606fc0f48ab515c60c7c4a389350a6a24ea1bec057105e2b646648add056619bc1be84a9128e1ef449a85dd0dd61df437f82df016a03240598adf0a7e31d4573868315c512a61be882f19922b7433a838b063e22cc55a813d00420a64151822f14c10df64178cc915ba19d443f88ff063e2ad409e802105320a8c117897e83532b544178ad919922b7415986750352261443f87d30fa2255c1c185dd0dde1db437c828f15ae0a6410482ab011a25920d4c1a915a233b46648d0b15aa20bc56c8add0c4218546e3833306920df405a80c1019202ec0fc8a7115be2a4c69c807509510df66e3831d00ae0acc3ed837f06fa20242ee86f30ea21b0c6b388070139359e23d80b30bc6036c573848115bd177602b85dc8fb7015c3ee82df0e061db437785dd9a06090c54f8ad68353332456a8057105e2b6456e82b303520e8c06289570fb626dc16f8cff07161c0c23d876d0dde09242f185dd15cd33b66648d0b19da06ec5684d0b95aa2b743108615156a0cec18f8dc711fd33b60d18ad500ae20bc56c8cc915ba0acc33786210c2a0e8c06289570fb626944db8dc719fe0cec29e81c915c533264178d911b2e2b62572c257054520be3108615105e367c6648ad3012236ac0e18d71073a0cdc17382510bc236744574ad3905e2b4c1cc83b315b52b4e664882f1b3e183430a867115a60b9c1d98d0b15ae33b413082510cce2b9445785b5116133b656a82b71a9216746da4ad3905e34645688d9f0c1a188430e8615073a071c55a8ad3066e358c134827504ee29c42ca814d10b92b4e6cf839d03962b8c0e38ab50346029c68c8ad104aa097c6768d3115a629c45c78ad71a7e121c15d8cfc999320bc6cf860d0c42187430a88b305ce0e641ce81c71b9a371419b482f905e1834310861d0c2a332456e8dbd05ce371c6b3837f1b9a0ccc6e2c25504c237126e6c60d0c3a09a413b8dc58b2a29826b3c82f19922b746de82e71b8e0b8431086151ace09446e283329acf17846b38ae69b7b332456e882f0c1a188430e861511660dfc1c5888510ea0d0c199825504c216544544cc9905e188430a80911b7a097419d8cc91b8e0b9c6e5c8b31b930e2c43a4dc79b8e0dec1c589b69b8f251c1bf8910999318743068dbd04d209dc2ca80910c42185412e833b1b8a250441782d905f233241b34dc58c3a183413482770b2a370c4d84cc9874a332438b4dc385ce22a26dec091105e188430a83351b7a0b9c4598dc310e936f63108615066a20bc6de8911136e370e1c58b4e9b7b188430a8335105e2d3c1bf837b128d20be3108615130a21fc17382e112ae20bc6e280911b860cd46de4dc38c1a18746e14dc58c1a187456d8dc384d209dc2ca897e905f0e740e1882e9b6b17846ce482f95b634645688d9f1ac609d46c68db5105d37061c188fe9b7f336c1844dbd91fe0e0c5a74dbb83e60f2a6dcc2910df21db43778a971b6f16742ef4db5956a05345384db3838e0cda6c8cd9f038636446b88b3c9b6318fc29b86889b5f0bd41844dad96c212145b64da780ee369a6d5cd9f1b53070c1cf4da7852e0a5401080ad19e1369610d8359069e29a447783091b471c3c397877b18b53686387872f0ef6196a048c1c10121367e16a82c71aa936762e98b8e9b23070c04886210c2a0b646aa82d51ae20e7c6c883369b370b5466fc48f0bc51e0e3c2878319bd31ee63d8a708a7f11ec24a848f093614fc67f80c917062dcc2858ade8a7f05d429f8ae29b33126c2f14d9785b235546cac2d51b2712642f14d9184a21782676c39904a233b26c7c4831aed36360e38329073d362e0748d069b1302bc2f14d85838e36126c3c2d91aa93616194813c9abf357c55a81a5156d360e3378ca51661360601480809aff1db43774d7d8dbe35ee3b686ae9af319bc2428d77994a2c7269ac055013a34d40994d6f81be03946b74d75819202726b9c7850e2d2e162f985f1170935c61ce8343073d35be6838ad49a8f080c6a34d6d815e0e7a6b5c66f194935a606280c114e5351e6a38d029acf26d46b2c5d3136d358e1ab83490731358666d8658960309ec5804d5f834e06b4568415f807e057a6aec9470ba6251266eccdd0cb1356e3108615037a345c19b839e9ab31dfc35a4d57863a340a6aacb8f1aa717b45a34d5183ee2e0a6a7c00f08b135362228d389a9301c402b8d4899eb33d43774d4b83e60f3a0fbc49703ed35261018a971a8f1bb434bc6970dee0a326a2c09d01021aec3be86b29a7319d43398d3300d605640aa819a9a6719d4339803d007e067a34ac4890d29343635f809c9a0317cc5994c9b8be62c7a580c5f116012a7e0fd8298952f080c12247018b3e111c5a5469580ea19bc68643278ba6292a0fbc66f012f14042ac40938cde12146528b40812301dc6804009971e0b440488d390012068c1ce839f06862cf41d080930576) (ReplayFast.packedGroup 6 0x4946de80ad0cde188430a8ad515d6356c0df833b16362c940308389093f19bc6e3837b070625da030c0ad015e018424f490b8cde242c4d3838b12a101860008aeb037e2c9405681251ab62c6c6de8ad50cde1a0c0308b1506c225dc1c4c50b1aed01860008aeb037e2c9405681251ab62c6c34182c11b1e36f456a806f034602bc05380530cde0a640128469163a142c4d38b19077e2c5c0608cfe800337541c4800100c22a6418e87db16312a666ea8389000235bc357c14d155d127e2f18b2880c302bc05685e31aa900060a680bf00a62a646bd8dd70dbe1b843b687630d5e1b2437786c100b605340d18053000604bc278814d017e02bc056805300c210b40008d1f056e2a5c2ce84288003001400080bf034602bc05680530562027412285d50bc6127a6ebc14d017e068c0ed4d7b829a02fc0d18ce70d612c2e36f81da9533375c18e87db16ad1ac60298ddc871337540a68dbd07121ac454c8adc8d63068c1c48b0b029a02fc15e86b096170e246de8dd5029a2b5454cc0e5155d1a661b0838c8713073c0928dbd039a375434c838916351ade6bd870287131adc54c8dbd15aa37540a680bf034602b402981db0daa1b841c483610ec62c543828d3105be2c5a35bcdbd15aa01bc6ea814d017e068c0ed86e10ec61adc6c046d581ca01bc36a81788d33073c6de814d017e068c05780530cea19c418f8add169e12a403780e51bbe076c1e586df0eda1a6435786c9025e13c4585805d002210b41e88422961700b41348b0a9bab0e846ea8ddf164512a605680a703f6080c2544ddf863a0e6418f8b668dbb02fc02980608dab19bc36a86d30eda1dfc36486dd025e07760ee84f10ab615426eec02d00b5376e0a680bf05621ac26eccb3b05362c4a6eacdd51baf19d433981cf1b7a0674029814d0346375c66486c70efa1aac36587630de2053405f81a3015e02b402986b100b60ac415b82bf000a00b468f82471a6216742f38b3a9baf053405f8dbd034602b435882b1056e2b646988ad69bab36f40a681250346014c3378ad500de039466486c90eda1b540bd8d770c4218542858b2503960cec38b8b1a9ba70ae41578b3e9ba302bc0568485172616be2d785e69b1f19bc6c74dcf85822cea6a0c66f1a2332945b04a9f815a029c6818243153e2bb2358c0530d621d4437982430016001468846b180a61ac43668d409b9b121c67c4cf599ea09226e5c5e31605371e337893706fe23e26e2cca515ed370604e838f0d821c863b187209b7b05cc0184db58bc62b3a6d5cd311521369e3378483194a2b126d2c07f15413676241809c9b232cfc18f8abe9ae30b1c6d44d678e2e255a68fcb07165601e468f4d4986521f6a6a3cd4715cd0a6e104829a9a8f0d8459d4723835e01bc39147318eda1cc26a1c209054d34c603a829d0529348e16485e28e470e340bc87230ea21b62685cb2b06c22cfa67ec079041d33b616583aa853701e414d829699cf35f40ed4cc981ca04b2650c36105152b960e182c707392b7e67880e903412b2e33a82ab05520b0c14c47198f021c62557c053017e069c0ed812d1a7a1b7a556c7510d710b2e39e8728841f083c165829895271bf400887510d3920be3b186c090132b2c57e814d150d201e2608ce68d4b1a943a044bb897615823edc3b307311dce31a86588e971e043a5473d8eea1dca35acd191a4514fe3a4875b0f150df63c0873c83530524185418585ea0c2a018c66f105e332429f81a901220df459f8ac300aa00c457981a7030a02b405781c516d21ad459782991a6200941048b1b08d22c2c1588b6100e6120c67e8b4f14fe178c13d8b6d0be22daa35ac6b50fa3178c5b646b5890e1f6a0c2c09106fa2b0c0188af3034e015459f853f0cea19cc33781850042008c07481a10d6a2cbc3e88d9316da1f6c23d848508d22d823edc2af00e2031404e86bd169e17c43bf8b6b0dee0994146820316351f4659f8b2f055e02c43e882d3163636dc6a447d1967e2db416b86f5969e17c41328b6a8d6b024456181a70cde369c14c829f011a02c415682cf161611945b68b6100e6121467e8b4f0be229fc13d8b6a806314fc1be80911586015459f866f037206140c48021004603a45508aaf00da02ec018807f0d6a1acc3bf877d0d7a1bd43e8829901620ab4167846916da2d842f9848516c6027463a81b516d11f46550806d167e2cbc157828d040607fc58d8b0b04ae2d3a254c299165d0df604886750ce20df425486eb0f7a0f1c1e5834f03120aac117897f0fa223bc4a382f51b491f464bf838b128112a629f86750c42185419d8335049e34c412b8343054612a21bec53f0cea188430a83a109521c5c19d8335049e34c457241a999922b741be81a90e2f0e846e38dc1130906a66648add06fa1bac4178ad9056619d433887bd078e06a456b8d3f0fb60a8c56a826f040629c414680c10dea328416f41a98ce219d44178cc915ba0df43de83cb078e0d5c1a781a9015a2b64339860d0c3e0b2c1678ad515ce1c5c4778863128e0c7c55a813d01ce1f4455647178cde201a1bec1a9015a20bc56c8cc915ba0acc3108615063a093c56a833306760d0c19f834906fa0a241678ae70e2e2b441d189b70d0607dc571471795ce2b6433788090e2e201c4db480995ce2b643378985100f1a0c5718c751a851c5e339860d0c3e))) (q (q (ReplayFast.packedGroup 6 0x68c0298a9e955f0ae41b0800f05211bd605780ad0bc61bd23e8c48515691bd60008cfd00121a5c37a8dbd1a7e068c029866f0fa22abc5738b031a8e06ec0df8acf1726039467c809d0d7a1dfc369817f0a1633da557c0531b7a000437a800919fa1a5c55787d0956b19bc556848715692abe69f866f00622abc57681bf166e1a0c525850b1b052abe0d1866f06c226143418aaf051e1bdc3bf86bd013a2ab455ac1bf11e12abe2428a9f813a1af43bf86f7051d1f4667e8d3f03461f4456e8b2f16d2018404e86bd0efe1bdc39c8d410a161164007828c8deb000405780ad0bc6002454f83a30dea2db254fc001015e02b42f180090ce219d40e783cb19fa1a5c6de8aaf153e351c4ab4a9f9b7a000467e8d3f0346014c54f4aaf9b7a000467e8d3f0346014c5b68a9f99fe17644db4a99829a33223efcb6903922b0a34bcdd305662cba000c0af015a178c000459f86c225c2030c66f09063442000c001038e0184254c4a9057e0b0458d44a996520af45b64061971e167c00081c700c236f433784a9164a2da45718697166e0d843ef8a91890a23c66528b788fbf1a5c59b82031b7a2b8c03781a300a61ae604e869f8d7a1dfc37b82908d2f36f4571806f034602bc05680a700a619bc14c802503f608242348b1116f200b4242838f013a167435d877d0d9912a62cf80010376071c33a866f0ce21ae41e586970fbe1a7c2548aeb16362c7458b8683152112a647886710cea071c0dd83cb015a029c33781fb03fa12a414c8d1f0d062bb45988a918746142c4d348f1890e068c029806f013a1b043b1874d0d7e1db437786710cea071c0dd83cb071e090c18e8a990d0623c45488af70a16127a54cc59d090e068c05780ad014e2d84597850b0532009421584f10ba6151a478c68315220e8c478849e952301bc243866f134e3594478c50b16811f7e33886750002071c0dd83cb090e36f40d180ad014e2b5456e8ad115b22b5c34183a305321f7c0fd8d648d2f19c433a8001038e06ec35c83cb090e36f40d180710d2e2b5456e8ad115b2080c1d18d648d731ae401846cd8d56375a35cc697000206ec59a8dbd015a19d43398d3103391a7e05780ad014e19bc2288469004a0a646c14697890e167c0d1805300de027435e877f0dee00040e3806f0bba2c6c254828c8bbb1a0c1b08984871319bc1c48af28b3f00040dd81c700c236f4056866f017e030405b80c315a22bcc57f8aef152a2be4698869515da0e2657b83610a1625d2000c061000236f40d180ad014e014c55a8abb159a01bc2cf8da707122af414c80251a4a2b3c15f85dd071e030405b8dab157d177605786150c3e1674283842a871f1a7c1224389800202bc0568db500022aec15b8061159a369c2cf8dbd156a01bc0d180ad00a619bc6b58ac50a16292c3418ac31ab62adc05f809d0d2e1af2030c0010392072c56186210c2a0cec38b800103922aec2cf8dbd156a01bc0e58ac3057a06fc55b80bf0c42185419d81a3015e02b4029866f071209142ce838f0bce2afc5678ca5158a121404e86bb0d7a1df43bf86b30dee01846508abc871f2b0c33a867105b20e3a2cfc0ad014e07ec101829915790e2600081c903962b0c0df86210c2a0cec33a867107120e3e1e587bc871307240008dbd156a01bc55d81cb15860af437987510dde1db437c86b900c22af40f4c203194101866de81c9156a01bc0df8ab7017e02b46988d81152100063108615024a0004030859f15320de418f833b0bba2a7c6b7831f06f204946de81cd11e2039418f82bd015e02b4053805307120d840f48249048616740fd85e705322cec34181e5122907a60d1866f0de61bbc3a8876d0d9a1c7c099838f0a6e14ec48581e912652ab633784851b8923c61bc8dbd039a2d645a483bf155a23c254fc00100c2167c54c831f024a188430a83790676177402980c11a4a2a7c6b78aaf172535be18f8d6f0bb92abe03782bd155e2cdc684c36111fd2abe0d180af015a029c3378299004a11a467f848516f12a7e02982bd063e030469285dd00de068c54f8d090d06121c6e045dd857a36f40d180af015a029c55785dd0dde1db438f838f0d06178c57343898cde0e2447c4a9995322d9a6b2c2bf00a6030404e86bf0eda1bbc6b282449a4b02bc05685e2953302b409280011b7a356c5688dd5015e02b457883b31aa6372a2cfc001024a36f40568a990fa2167c56e8d5b15a11f460df81cb15e5167e056812500022a646e383a100c202bc6ea87d101ca01bc0d180530cde167c5b180c308fe027435e877f0da632946928b609baf1094216805e8b3f12a4072812500a6167c12286f30ea235ac5b0850b1bad167e05780ad0c2a187c2ce85e716da167c5b584430a0e10a26ebc06f03461b640bd476b8f021dac30447d1857e1f426eac0610002049405780ad1ab60e6418e8a9f057e372a54fc053024a068c02c8a9e9b8f2da46ad8afe9533018400081251b7a188430a837906762a645578d6f171135ee10482aa955b01bc15e80ad014e014c1b08b37053234c40fd8aa9048602dc014807f155a1bca6b7c31f057a04940d1805300b206fc54fc80919921b2c3b186f1153d2abe57181bf15a12a6618f8379024a36f429881cd1b8e185430f838906fe079c49e85330a0e24c21c4c531024a185430f89030a76141c47b40618002) (ReplayFast.packedGroup 6 0x19bc33884970aaa02cc06e80d90af133e6160806f035e00043378b1503ee125c67c8abc9a3f025454f8b8e99f31564072831f09e234d2358c6bf0eda1bbc35d877d0d562cec03c820f16520de4254800100a6376416181fd0d620a64121814700420c7418f813d159d33de16985e2953f126c1c48b348bcf0acc15e8b1682eb039418f8d34812b19bc65281750bce01bc0008a9f016a02fc06080b701862bfc5a48aa91706346403a8b69161a2cdc1b08095058a0a4624580b2812b26140608b49016e2aa45868b37012a2e4c592820305221be43b686ef0ba602540298a96961b0b0c6984a9f8bce2de454f8b6902ea179c6aa8a9380020b1c549839c953f05d42f38b93090a01bc02981af0582027435e877f0dee2c3467e8a9f166d2c360ba85e71726121403781af00a60b0404e86bd0efe1bdc5928b0d03d22cda586c5e702ea2e4c242806f035e014c160809d161a17b45a44b0d8d761df435985e700de0b0c6988d8115512ba603d848901ba02ca566cabd15da039435746cd811a11e22f3c66f194a142c5bb449596e619cc338857515ee15744bd42ad80a601e41078299163a00940fd8209057e2c3404e802d0d760e3c3be859d0d9905d63378ca50bce05d40378053159a123c57482ad05a60b3c5928495166d05de029817695d3337c566c5e716f201bc0298b83018611f46c980b1055a0b4c16a82cf164a2da459b8203035e05da549c3b316b1179e6c9850b02ea01bc3378ca50bcd1b5606080b71539179e16782d3055a02c40298b31163a12561018db882ef36dc1c7417582ea05dc54984950daa0b542f38b688dab2b3400085e716d20e7c1ce831d07421abc57f8d1716b1125636a849505aa2c4224ac4950daa142c549817700021f445b082d5073e0e7418e83a10d5e2bdc68b8b50952705d457485e716d20b546c68b588bcf01bc1b08b3700f2083c1678a9305322c945bc81fb057a179c66f8b828bcf014c061847d071e167424c85e695d31b5458882d50a162ba424ac4950bc52ba65b082d515d12bd616a85e295d336345a846d58a1605d4037836115ce01e410782cf053207ec5498cdf0da92a4e03c82cf05320094337849508d11b560298b73163a1264061847f057a179c34ac59d071d0e2616785e2800300c41c4866f000225d20eec5e3171d000600081dd037a0d845b34001800216be67e8b34871335ac5bb81dd037e142c5c44255966e2a6c599850b0d2a2cc20eec1dd018202fc0008aef04aa34b4578425583ba02fc05b8a9501862be434a8af7000233f45768af304aa0d841e98af508e2259212ac1dd017e02dc54a80c315f21a540008cfd15da030457780951b7a34fc579838906c22bfc0e48ab701ca16bc12a8ae88b5f014c01681ff15260a420eec0311b7a000467e8d3f034602bc056805303ba1b540dd81bd037e2b4467b809d0d7a1dfc36986f70e7216bc3378ca519f22abc072817f06c2115e22b8b6099f319bc5978b3716761bd63418a4a8dab07746de800119fa34fc0d180af015a014c33786f5039607245688d25194a1b5467c86d30efe1af404e8dad1a230d844ba4cf982f605f4072836115851b5605680af0002072c5688dbd19fa34fc0d1805315c61b5404e4aaf95862b1455784588deb000467e8cf91a4a02b40578ad1171e0aec37a8d2d165933e600086f519ee07746de8cfd1a7e068c029809d19f234b40e38dbd000233f469f81a300a6027435e877f0e7207743378ca51a220034072845915893446578866f194a36f40008cfd1a7e068c029809d0d7e1db436486bd0efe1ce435d877d0d5607745608ad7029a13c4688845916a13446057805307a2001c211842d00b933e635e877f0e721b4c69f81a30cde05f40bd800d166a0d84652845916c107766de800119fa34fc0d180af015a014c0ee81bd037e2c445688ae719ee2b7604e86bd0efe1bdc54fc361051d1f46566850b15891a6e5c9850b1941077600081a3015e02b4337869b0396072456881dd15ba32942d78dad06c22db454f87d096db2b3c2428ac4953f014c54f4add99fa16bc5714ad195a20ae415d85af16d92b4667e8b2f0b5e2b420eec69b1b7a000467e8d3f0346014c04e86bd0efe1b4c37b86d515ba1a6c36a86bf0eda1b2435d877d0db6072c29881a30cde05dc1b081dd15e51b5635f876d0d921aec3be86db0396000467e8b2f0daa2bb23e8c7d116052b8e6c1848516751f7e56887de8d3736f40008cfd1a7e068c0298ae719ee33e40e68d11171e0aec04e86bb0d7e1df43b686db0d921a6c5668ae315fd1a6e0008cfd15ce36f467c8d11171e0aec67b8d3f034619bc2858ca515ee2b140a6869a9a23000405780ad0b5d33e60008cf719fa2b9c6de8d3f0346014c0e38b1106c20ae404e86bd0efe1b4c37b8add95ba05e267bc0af015a19bc2f18dcd1ba223c2650c66f19ed2c463378b69194a142c5b04ae79b06142c59b47df965e0aec5b641dd8fbe05340ee8ad695c705340ed8d2719912b76005828a95b3027435d877d0d56017a56bc053029a04ba56ac25d04c22d6a36acdbd000233f456b81a300a6072455e814d19921b541bd81da95a30ae46e74ab58cea19cc0ce4a9f829a1b5237ac001015e02b437a8a9f167e16bc0044a9f8dea02bc0568a9f0126178c5a64a9f800233f437a8b2b057236f456c83611a7e)) (q (ReplayFast.packedGroup 6 0xc741968499171e2a4e0378053165a0aec04e86bf0eda1b245608cc9029a2bc23efc7df092e28f23efc00719fa12643ef809500de014c337809d0d7a1dfc39c8a9308af329422b4a93800e33f424c87df00de014c04e80950cde37945498d11092e2cda549c66f0de928f60d781b116d1001e0038095152628f41638001073a0ecc3378b530fdf03743f780b2947b2a4c0038001093a377c51e4a939526001c1638001073a0ecc69d4a93800e02ac16380011a4e28f6548849d1a3219cc3388575147a2a4a548c001058e0e741d98d1915e128f604a866f0d2b157451e400f99ea0272003c66f001e001c23d8d23058332946d64007800e003c5b1806f0002014c337869516d2375424681a51a46156425484f1013a1afc0fb876d15861b241604695800e003c5b180dd16360254037800100a606c434a8d230952027435e877f0dee24d405982c3165e080c14649358cde1fba34ac007001e0ab62458b62801f0254000866f0c421854007847b055a348c65281f706762db45c78d79063e24d2156c66f055a37345488b92855b11ec691400f9646003c0038497035e01bc0298001012a348c254809d0d761df436d866f0aaa156c2ac84f10a620164310861502ea35ac63a81f706762adc404849f03c1003e0d7806f00a6001c34a8d230952027436087630e9a1af43bf87390d761df435580950cde2abc688866f194a06bc03780011702003c6c182c305592e065c18b3701ba151a007c1af012a000433786830fe615142ad8b8101660b0c599800f085a12e2007c09500de003a5c0c1730cea19cc06780d903391a560d78007012a01bc029866f0d2a12a404e86bb0efa1acc2458b83170e1a0c4bb83611b0236d2557c1af00de014c6f2809c8d2b001c2478b80800f001c5b343d18efe1ce2003c00708f6120423e8d231941001e0d78007093a0254037800100a619cc337867107a215642aa84f11a4612a404e86bd0efe1bdc39c8b8f164632940fb8175155e15e467c80d90a8f01e416180b288cb01ec23243d1892e001a007cd4108a5001e04a806f00a619bc00386b10a8e2da458d81b1194a2d8469184a9013a1aec35e877d0efe1aac39c845307a2003c6a0842d0d291ac6337847f08fa23c22a3c1af000e0254037800100a619bc69184a9013a1b043b1874d0a8e2c94594868312ee1fcc2a283610aba2c5457582c301b202ca2a3c66f194a01bc0d78053013a1af43bf8739012a151c6eb86b106c225dc6d28b8e8d631af43bf8739012a01bc6ec86b09baf10b403781af00a60f4400786958d2a10922a3c6bd0efe1b4c0d7809500de375c6ee85469b4b11646f345478cde329435e877f0e7206bc04a806f0d622cd4161845305590016029809d0d761df4355805f000a0e3a003c09500de014c337847b0a8e2da40d88ca509322d84254809d0d761af43be877f0d661bdc39c8453000e003c6d2828d165d36965868da48a8f11ec04a806f00a619bc0d784990952027435e877f0e7232946f285471bb20d8422c89771bcf1a0c5bc4dd9893a19cc3378dd90d06114c4f48d83161a11d22a3c053012a126423d806f035e12a404e8de50d821d8c3a68de91bce10b435f876d0dde0f44007854709e2109c2ce82448a8f06bc23d8547171137a63378b250dea2ca26f3c66f194a1af43bf8739012a375c6f286f508f602540378dd89bcb1af43bf86d3035e025403786b11bbb0d840be4dd988b22de22a3c6830a8d375e35d877d0d5635022cfc49d0ce219cc2ba80950cde2e4c58186b10aba167a6a9caa1161a2cba680c00d02f502566eb80951aa50b060728ad6812b37746ec80950002340416081730cea19cc6e58ddf058e378e06e8de1816601d40ce4dd79a02375c5c74dd9893a02540008d011bb237746aa8ddf8cde155433986711a3215e26eec2c116cd37563378dd49bb334046ebc2c115ea2d9a6eacb6318ea2bca6e8c173034a357c5798dcf865a0e7a6e5c66f18ea34645b14dc58cde11a603d84689a03025424d8d55000202c41608095091a34045b1839d07662d4a6d3c9830ba62612680c095093617ac5c74a959a022caa160c095000219bc310861506f20b0405a80bf018202dc0618dc11b720d8454a8075092e37146d38c7515d607dc19d8dc7156d369e1bc85310c4218546a88d6b1b4e2c7a6e3c31f11fd371616280b2952b19bc5528c75152937063378aef18ea2d0a6dcc66f1b6a31d45768b0d152936d65528b0d166536ae59d8b0d15550b063378ca50581364e2408d5b99ee3282574c07b0cde11a41ec8465058a2ba405980cf19050b065bb80950582356c23d8361090a11f46c98cf7171d364e000847b06f2188430a8d931a462b3c59481f71b4f0c7c19d88fe9b270de400086750cde188430a867103ee0cec38b8957079631d45c04d8d8746255a6b7c2c50bc535ae6a88ac69acb014c34a4acf83ee2b3a0bac1af00de05d26adc2c1057201bc0d7805315b90a3e37b828e9a83014c003805e851f0d8415c806f051d34c624d8cf69a3f123424d8b86858319bc65281af012a00043378a9f1a3e0b04240848515c607dc5b98079041e2db463a8d79063e2bdc6ed8d3116810b062d78d1f012a33e46a08095035e01bc1608053013a1aec3be86ff06f20004310861503ee0cec5a3871705bd350603c8095000234c61618d278ce6) (ReplayFast.packedGroup 6 0xb2431086150676000453c8b2f162a2af406a831f09321efc059409b8ce619c405a80310582077406a81f70136056420c81f91a9a15ba04dc0b503d200c40fb82c101aa003c04d8b111a9a2da457986730cde19c42ba869516c5026e0fb80311a7e125404d85dd08b1026e1b081f7024a19bc24287cf12ea142c1478aff0efe1af404e80c71ad6111404d449583ee035434d8d4d064f2e4c3398671064d10660ac80d50c4218541df8333027a006c196c2e501650c9e2ba8327170d077605280b505820cb40ee84191a710e262f78b6a865b02d40f48d3f03ee122c1968b6116f22df41b0868309290cb633886730aea11ec007832d16d22c9457f8b8300ae031c56e432d8cde142c57883270d2a2bca193c66f06c22b444b8855d16050b06000866f14fe0d844ba81f718f507a624c8d2283bb05643108615028605f613a833282ef1bdc0008a7703d229fa05ac00114f209d4596409b81aa34e2007c00f05720adc58d400f801e2cba04cc50b16b102565728d7107660cda030c31f026500060008030801f0af458a4005891e348a000c001000a02d406080c3001e018436a8b4300ea355416a848f016501860078005017e2a42007c0050186030405f8095001e02640308dc1065a2d22030c001012a001406080b70186018405a866f01362a8403a848b01660b8444f409b82ee026600280c1168e001405b8d53000a02dc05f80c31b72003c6d58001012a19bc04c86f51701026604a8005018202dc061848b00c319bc5a18b631a2236d2007c0050182003c2478d23168d003e00280c3016e030405a800116862a941648075000f12640594005800e3554002800f08f62bd2002c0950cde07746888004805f0e8c4a84005801e001433782c0800b003c00282d308f6178a002c49f03ba003c04c809b08f60014000805300b219bc0be806116362da42ac8dd518ea14042788ac31012039456b86c70d961df43b186ab0de2016c54b802f0b3a0c9a0bec49f000e025400086750cde188430a8671071205f229cc1f7067505f65c481dd06c202543378977001e14e44b88d8f000e19d4338817d1b76083a0bec0950132026c0378053063a340c37987510db205f224fc1dd001e11ec0028095000219bc310861516c633dc1b08b1f194a2dcc2418d6b1aa20c7c19d88f8871331d40fb83cb0676083e24f890a83bb003c0038095000219d433786210c2a19c40ee8dcd01260e245c7848515c601e4107845918ea0f2c5568ca503ee0cec5b086978746242a22cc66f11e1115e1a483328713003c002866f170e12146528b728127024c5a641dd801e06c46c18483153e2cda0d8c47b0711003e0038d55001e0b5400281b119be025c58f41b183ba11641578001001e0b541cf831d000a01bc0298d030de61d44361809d0362115c2f1445983ba001400782d51b3600041cf831d073a0e840298b3300f2083c14c8b1f03f60ac4651400f83ba0014003809500de014c33787df001e33f434b809d0d7a1dfc36987390fde1bfc6528b611a02116237fc7df0dfd1fbe2d7800e8dff01bc6ee432798ee2d7a0bbc0950cde3442007cb67164600143ef806f00a605dc25481dd012a19bc0078327171d003e04e86bb0efa1bfc007831d093e0b7a0bbc0050fbe001c03784990fde374c49a8177163524d60378053013a1af43bf86d3012a37723f7c4990fde0e2459747ef800a1f7c24c81dd05660e246c18b1500de014c04e86bd0efe1ce424c80950bbe353c6b247df835e06946ea8a3c8d6316c45244005800a11ec240847d1942364c57a848108fa3284358847b012a000433786210c2a178c1678d83194a07dc5b08b1d06762b14229c361063e23e2002c0050fbe0772002cd95000a025e24c8cf6800b00043378499000a06bc0d68096800b1fbc24c806f000a2c6c1c482b102ee2cba002c06f00a61fbc159809d0d7a1dfc39c86d30932025433785df000a0d840bf800d001635942298d76800b12642ef85e3059e00142d4843516711fbe003806f167e06bc24c838919ee2cac58b85e702ef080c0bb400580de2c546db80048fbf17cc5c7432d967e2b445a642bb952a2cea0eecb47000f0254000866f000e0b140ee847b0576178c6e68b8f090a1fbc3378b8316e62ba42aa42bb88f6120423e8d5a83bb001c162800103ba0aec0d78dd11a32372c51e42bb83ba001c1628cfd00de05cc00080530cea19cc49a8d19073a0e7c1d0831d065a1f7c2f18b8f159a0aec04e86bf0eda1b246f18a988fbf01bc02987df15260aec04e86bf0eda1b242458a9980a62be454c8ac6926b077400382c519fa02540008af1155e2d8c06e893501652bc624b87df15260ab42cf8ad18cde0d843418976952712642458b868fbf122c59944578936123c5c141dd800e0b14000866f0fbe07740d781ad1ba2346404bca3d012e2b0a0eec457000e0004162839f065a0c746968d190fbe33f454981dc88af001c16280950002115c5578b69126a349a557ccfd012a19bc6888b348b3f19bc6888b3688af01bc02987df000e0b14568809d0d7a1dfc39c80950cde2abc22b87df000e0b1467e809502e60004337859f01b202cc3e487f30d06351a2cfc6c10ec61d34298800719fa0254337859f0d0625dc2a283610aba2bb2557c7df1ade001a3efc007058a33f400087df06f234641cf8d2d1ba2)))) (q (q (ReplayFast.packedGroup 6 0x3140d88cfe82ef003c04d82cf1b1219d403c82cf052a0a6410482ab0bce06bc0378001036205dc24d80b3019605e453d41778ce219d41e585e7035e01bc0bb81790196001a0bcc00114ee29cc6b48057074633fa0bbc0010ce619bc3388a7b15de2d24065850b0166123c2ba8b430aba26844b8837f1481026e692809a816b19c433a800f079600bc0f4409b801e179c0d7806f000219d4337809b15022c74598805704060d840bb81dd016a126c2aa8c750d2a0a8c1378b50816b0004540803d06c22c7402b8b410bce06bc0378b79016a1dfc35e825516e605e40b28b5082f3034c0bc4255819211fc04e40b580de1b4c0c880b5156107765988b410cea19cc33782a7154602ec43d828b11021bdc3bf86bd013a14f45bc8c7508f905de5988361168219d433883cb1b1a2bda04dc00f0136095406d85dd0d3605dc01e817f093e05940bc417f8a1619bc63a8b8882ef19bc63a800f0bce01bc0008a7703ba31ec02b8203093e05dc0ad877f0dda1c740bf8d57041d05fe1b081af00de0e8434c831d027a037c0bf86d70ec61bec145469b86c2003c33a82a710fd177606d866f18ea179c0d7800114f22cac58a8b3700ae120c285849f02ca177401e81788bbb01bc54d80bb013a1aec35e877d0efe1acc36980bb00de05ec001807e8b3f0d846c642558ce219d400783cb166a0d8412a8d8d15f911660008a8684ab003c5a3407d8d820272017c6710cea003c1e5802f156a01f41b0845904aa142c6c68afe84ab00f433886750796183433786210c3a185412a4459807a183433786210c3a18545a4850b04ab127c107833b02ba31c4137859912e501f601e807d01ae19c433a83cb093a188430a8b2b15da095434b849f067605740bcc44500d500be000866f14f229ec5398c7b06c200ba04dc00f0cea19bc0bc8459162a0d8404d82ad093615542cf8695054609bc58c459f8cea19cc153847d88ea21e2156c2ad1649026e22c8b1506c2003c58b86750ce619bc33883cb15d60e8c4a8850b01362c9222cc00f02f2179c0d7806f0cea19bc02b8459092a126c2aa859f166a0d84101869505461774145826f0dfa1d443618b5308fa35d234ac03d00ea034c339808f03da11cc220806a8bbb19d4151826f1679167e33a82a7166a0d8443f449580ae179c0d784950b3e0d841568b8308fa1772156c495007a01d406986750ce6142c24f816504de01ac15182ad011d17760378b490192027435e877f0da6064405a8ab28b3f2cac59b8b330a16127c13d85fb1671125633a8673054e11d424a836110f112a6285887a893f19d431086150ce20ccc1e3820e892b19d4153866f166e142c4454459801e179c33a86730cde19c41e5809b08a7015c0d7806f03d20d84101869f08a62d0c57c8b83018a3672229c47d013a03240638aee883300f406580750ce6023c69c82ad888211ca0f4c6710ce615d43378b2b15da2cdc59983a30a1615744d041798bce06bc037800114ee2a0c53c8a7b00ae032423e836104061ae205ac0e302f1026e24d85790aa9003e57081e9001e0004540827516a1003e00786750ce6026c0df82ad016905f64f98b94816b003c04d81bf0c4218540be833b0cea19c405a827507922cb40e6c3611acd026e310861502fa0cec24f800f034602b4053861d039a114c14d8b0d0532009404d81ad04f216c463941ad800219bc53b8a6f151e31ec544831f0831026e037861d0c2a026c13c85b10359114e2298361092a23fa229cb3b162a2af418f845282fb127c00780a1037607240be8d4d051f000433a8673151e31ec5448ad1055a29e20bec00f039206ec24f84a9034619d4339859f02fa0ab4037845906c20c9c5c98aff1706121414780c70efe1af43e7809c864f142c568832682fb188430a817c8b3f19c43398575000219bc5478c7b15122a0c53986830aba290224fcd25001d116633886730aea19bc5998aed15ce2cdc2ae893314820e2c4b843898ce219cc2ba80010cde31ec5448a8314e615744b841e9800207a2156cb0d0339055604c820e816b000453c83610169003e569849f001e01e4161800102aa29fc5c780d5016609e41c482ac82ab01bc24f800f00f20b0c586829b0c4218540d78d270b3e17740aa833b08b209e40d6c67308ea06b434a8d5d063e2c7c2f78b268d2b2ca418f869488b3187430a84588d2b19bc34d891c8bbb000404d8a808b3f03741484155801e01e4161829900422c3433a86730c4218540aa409b80022a3c2428a7700ae026a0aac275066604f40aa819e8a03037424680b2893f003c24c82c30bc506b633984750cde1f444af89e90716247204dc00114ee2a0c53a8a6b057a00cc05e8d44801f003c01881af035a28f40fb8ac2801f000404d8031001e07a4310861506760d8405a8d0916460c7c13a8ac0892b12542cf820f15a20efc5ae44958a161f4418f8b2483d307a453f40b5800229dc6e38a6e801f02d401886210c2a026c19d800f000219bc53c8b2f162a2af459d805701ca0c7c22984970ab213c409986cb0ec61bc41358b0503fa090a22cc2790b61114e3378b3715ce10663418936816b00c4164809b016a12642298d2708322d9a229c005059219cc33781dd01aa02cc03a847508322c443f1441986c21f4a0f4c275169d07763108615067600043378a7714de29fc63d8452816b) (q (ReplayFast.packedGroup 6 0xecc6a4839d1abe072c04e807f04ea00c404e8005058e0ecc1ce81cb1a320b641bc80010cde29cc63d8a79134a25d41b183a50e4e1e043848d63067e214c0d488da80ff0a6c5868275000229c45398c7b14ea29ac0728033017201fc0bd86b30efa1b4204ec0051a92000413a8a6e813701b405d803300fd024e011841280c301dc0e28500800f000453e40059b7a0004003800514e2098c56d4005800e00040498005039e001c67e8675013a035c030826704c609641518b51013634c406f866f18ea05fc5ae40df96962d342f78dc081370d8433784a916b1018606b8361013a00140038cfd0002026c06f806104ae29f2030c6750cde018206fc0011a6231ea04dc00114f619bc54780df18ea026a06bc5af000d0276003825f013902d60dd80b2813b000412e8a7c800b00140038001012729fc1318b4e800b19c433a80050796001c67e809316822bdc2cf8b30812719c433a80050796001c31086150126027405a80d7026611141318d39066a07320aac13501f104ce67e8b2b1676099c69b40b5800e001433886750796024c67e860d0c3a34cc13382590546165405a80cb0cea19cc03a808f08e6066c22083d700d6045420840b58cea001c67e80050ce20f2c04982590c1a098c30a82670cce027415d8361016a09440e640b58c3a18342ca867308ea369c0be409d800e0b4c00286710cea0f2c0498cf709361784128826302a9024e67e8001016a29ea002c0070002024c002800704be0004547800119fa29e41b086750ce2369c12e825107920732002c007058a36640038001000a024e12f8a7e800b001c002825f051d00160038cfd000a097c0008a7906c20e22003c00715c100be0e481f6801f010c638400796ce001c007866f005e024c63a8177013a04cc0bfc5f316a504ce0078007005e19bc0498c75026605da04ec09d167905de5a68b8716ba0004547827b02ed04ce04e809b04f62e1204ec1cf000229ec6e0827b0bde2d2a04dc0010be62a0a049c007001e00040498a8103622df404d8b408127024c0178007001e000404e8b4702662a240e9827b16b1037e0008a7918f62b44544409d8bce06bc03780010c4218545478b291726034c02b8dcd0a16127c107816504de0c7419d8b13037607f40fc82430ab61bcc3a886d90e9e05ec2a180df09e204fa049c007001e000433a8671078e024c5408b4116fa09ec04dc5f116f5024e338800f0cea0f1c01780070126026c04e81331649027604d809d0742015c0bf81ad04f604cc0e9c5f1172106b60008c7b15121a0c1a181ad02b606ec337885500f2000433a86730c1a188430f813d0042039c14b8a6d09d20a7c506831901fe23720bfc485013a179c0d7806f02662aa405d8cfe826719bc28586f4813702741d085e7035e01bc0008a8f16522e4c0b280571b9a026c555803d00022a3c069806b19f611145c3409b8176026a04ec079000229ec5a68b4901a60594137850b0d06027400b803d15960a5a04ec00114f62d3458b866f0c3a1854035827b0e021ac2049c671001e19d41e3802f000e00040498133013a29dc58a8b25055a05fc568413383ca00ba04ec00f000e00bc16b86210c2a027403a80cd02660cec0d68291092904ce017809d019a01d4003800f05ae19bc059813305820d8424a817f12e904ce0008a790916125204ec69b1669024e00086750cde2a3c6a38b9304de142c030c2a310f500be5bb802f0ce219d400783cb0c42185403081c90125026e0f48b2881270cec38b87bc80c319c433a800f0796001c00081d314f62c5c5778093169a2d2402b809a805f2ddc3388675001e0f2c00385e70cde00bc09981d300c22bac58181df03c2156427882dd0139078624685f315f1077e310861503ee0cec3de409d955a0782030c5e7035e01bc33783a3018a01845948d7903f615540ef86e10ec61b0404e805503ee2aea0fdcb29091a326a030c0c5074606bc0378061090a07a602b8cfe80c3015c06283a3035e01bc33781e90aaa156427881df0dbe1db43648acf01ca01820f4c05719f6347a0f0c17503ee2ada0e9c6710cea003c1e580070cde2ad40e981e9074607845948d79164a142c3ec809a83d32c0c57f850b1602127a0f0c0cb007a19c433a83cb03d206bc03780c500ae179c242809d0d761df436d86710cea0f2c04d83a303f61114035814703c2156c63741fb8be62e0a0f4c0c500ae179c0d7806f17263734285809d093e1a5c35f831d0eda1bbc137824303fa2c4a0e9c0010cde2a3c5398c7b15120e8c34189a6826719c433a83cb0bce06bc000866f14f62c5c5778093169a015c04d8b4903a6125c2ac84f103d207dc55f8d9101ca345409941e980f207ec0fe8297053e2c1a0eec0570489074e3378a9d017205e4058855909e205d40fb8abe82f301e433a8d210529026e2f381af00de19bc31086150a161a0c24f820f134e0cec0ae885503ae074c2a2809d105e1d32017c6710cea003c1e5800705ae026c01780b5156a01d40658497016505de2fd8b94816b000453c859f14e500be00780070ce219d41e580b5005e179c22983271649026e31086151a162d344c289570d061c5c29c8b48800f003c33a809b00f20b3c14a829904120aac0bb80cd02f2001a0d8c27b16a105e604d82cf1b1105de04d800f0bce06bc0378177163a2d0457b80570746) (ReplayFast.packedGroup 6 0xc8e25c847482ff1344147415b8f86006c053813d02b61f1c0bf801b014e04f43e18125015602a403a807706f20e5c0f586bf01be03ec08987b90f5618ec17c830b093e0c8a3f4c1eb07911f2603a80770a5207b40ce47c780f201dc5f08c0906c230620bfc01b014e04f40ad814502fe19e41bb87c682b701d403b815b02ae037a3e3c8090f4d05fe00d80a7028a01d403b87c902ee05fc3e3819e8f93006c053813d028a01d403b80df033a055c3e3c6770a5e20243f447c38036029c09e814500ea01dc417815702ee1f0c3ea88090cee19e40ce47c38036029c09e882f02ee03ec0a28cbf0f8e1edc03a80770c761f0c0ce8523100e1f223ebc6a509bd1f0e00d80a7027a20bc08987a90f6e18ec17980fb024a0dc418587c30e0e1c443eb8322905f20bc1bb8798905f01d403b819f0a5e1f12404c64903611d761b7875c8faf0e0c3eb412d9a1e04b23f7c049011d085610a82170c511c7e1bb871e8cd30f5c33447e38c7a1a1a3efcc230862309a3c1c04100d513fe3c1876e87c7134c27f83e30c511f6e02581228fb31a3434047d380f20b3405947d18182016a3e7c0f519dd020602d80810d591ef60e080ef02891e1624b84288e5f1244397478185f60dd40f4477f83860b341cb477d819e023a385c70b0e511dd6297808d03411db614683ce8ed3317c342428d851a15e23b3c4bf09bd1d8e29b8db10ac21d86231878a8ebf14a42b9475d85ce0f3a3adc35905891d6611581de8ea31a3c340474f8a4a07ea3a6c4d105291d261fd85928e8f07ec3a0c6230b251ce626587148e6b132c0fd472f87be1092396c66f0d01105604682aa8817102c00c84148e3f0344047471d8c4a095238dc5350ac11c5e28f84cb052d1c4e20181f6866b194419a470f8992083a384c5370ac11c061b6823303c11bfe03481708dfb0bcc1c183228df7132414b46f986da07a237bc40304a91bd638d870b03091bce0f983c88ddf1d542af46e98ca204dc28346e787fa164a372c585004d1b8629681fa8dbf075c2b246d98db20c2a36dc5850b06009a36cc6010cb51b5e26f84dd01f60fa40d08479039e12742b246d589960a2a369c62d0d011b4608f82ba8d97045414b46c985ea0daa363c2e7078d1b1639e865a8d870b346d446c180ea033405946bf8a5e32dc1b88de08d7b119423483d919051aee29481a08a9f153c268828a8aef029405185e28ae315dc33b85708d7306cc18f812c8d67134428e854905151ac60de81f88d57162c314469f8a5a1a0234ec3e307c218a234dc37503bd1a6624584248d2f048c296819c8d2b13240fd431b8e420c6a33fc61703a519b617d81de8cd7125c2154669887e1092333c56703f1199629586808c1b033c15082ee8bbb0ddc154428d858e072c28041ff8396177205dc1ff051a02ec10e460989921c522f3c0e70289177616a8c8c8b5f125c211436585ea0d922d5c52b052d169e24584228b3f0c2466c87270749166e05180a107390ede1db86808b330094207459782160884013459587ae10aa27ec4fd0b4d15fe64b823e8ab30b542f24545804204fa29ec1c716e114e61eb843f0821146e0d2802b02f914661eb841087bb11f41d343db87ba0f6c314449f8e221c1a05dc49f0df101b6231855e80670ac405d803300d9145e06d84b28103356404043398ca20cca198c3310c360ce2036c06d161114560368d44871f015c1c744ef87be16aa0bac2bd02e913b63158c8e89d7069c6ed44e9800231ea22ac66f1925017e029805e80b7014c02d405d80a60172121c05704850a36038828c82f701bc0bd407380e61152123c057048d092602b8248825f0154097413180aa04c2096c055025902060368080817318ac05c44e78eea1d7a254c7750e8d12963ba8712893f1db437344958eda1b1223ec72f0e59119e397870e88c71d6c3ac44538eb61d22220c75b0e8110663b38760879b1d9c39a43638f0a0d8a193c751064d0f163a886e887471d8c3a6438d8ec61b821c4c77f0dc90d8e3b48608864f1d742bf40118d3a00420bec0bf00a605f218dc361035e0ae41c643198c8e33a218bc52d19810c563248cea85bb18ac33642d78c563212162c62b190d023e03a808e858318b42ca42bb8c620c62156c07b08c50a7e03d8466853301e414c429380f20a4a14dc62b0cc90a5e31784e8852b19bc28b42918cde1462147c66f0a350a2e337851484eb18b42cd42578c5a165a12ac62d0b31091631784ee841f18bc27541fb8c5e139a0fbc62f09d907a6318831683c318c418d41df8c620c520e9c62b0ccd0736315866a836318ac334403188a200c20d6c3df192906a60008a808333000453d419780022a320bfc1bb02b604f20becce700b505de0dd815316e104ce349868081bf066433f819681af0f0434040b98c92199204ec2b3018a0e8c16f40998aaa155c268851a81230af402b81af0d32024468140958cee19fc1e340918dde1db438f407f879a19e41e24031800a188430a803101220252018c005058e01fc1cf80af0fb619bc30e86150062292c00382790bc616c406b8b8e806300c400282c700fe0e7c0e587db013101fe04e800500fe346433a86730172067206bc5d3148d02e606a80050c2a188419b81c7058e01d405980b9000a071c69440b9807a01d40478419094a34e204ec00700ff001468c82c700e6))) (q (q (ReplayFast.packedGroup 6 0x1dca2cfc3830b3d2c6616c8b18964714bc67044df81fe137a58fc0ff0bfd138e40384e28dcb09d416084070dc9114e229863f097e14dc2794b1d8c9e0cda568c4bf15a232ea584cb0918b52c6e403891c9633073c1d54b1785e60c22429c3e510a52c5607d85fe95470b6415145ff8bfe2a8a39fc5370e7d2b5e56b88ee96270f7c24882ac87bb0f743c64b11845e0a8a584c2f31b7d2c1e295846b091207ec26684cb08d12c1624484b895830dbc5604a6b94d6196a581c5ed074911e6234848908f11b1631a86c496030d0c1984aff86de1d42573c0ad015e2b9a57ec1c307392a1e54383aa8ddf1d2c3774af982e61b2257bc0230032048a579c08d06ee1b5c32e4af187f61b32555c377011a2aaa577c1cf074d1f6631587d889a7134c0134aed99da196a575c64107061a1a36bc52f0ee21de41be84630dad2ba625c80db0339085e0c28cdb0ee5082610b820905812b9e14c802508d12b8e2da8ab7958e2adc3c44ae187f62aba56ec3fb05212b6e2e985b518c92b5e1c188b695a732bc4614aa38cb61dc466c837d15452b463a184de959f036c25c4acd9b7e1972565c5c9155d29f62dd8a7c95570b9c5554ac78c7a174c3424a018a6a14dc5004a6b94d61dc23efc7df17412b1617582aa8ea318ac3a84ac3815a07e227fc4ff0cb52b0617382aa957f16fc1604a6f94de316a55ec407157708ec12a4ab78e7a1dca3f1c5d30fc52ad60dc80b29567101c23c4ab1845e0952557c22f04e92ab611782c0955708bc1554aa98b9609d2552c22d05552a8e66784de954314dc2d347f58a521fd22cbc2310b2d29ee31e8a7a953f13443744a678c72299a3f6c62f0fd9146e0a7851a8d9b14bc36641538376054a43cc1c710f12a761c18cc48e030d3c38044558002115207bc1c501ed1e5e1b9879695371a3440447a782261e9a023c047047d2a6631c8ce512391ea60f987a8952f16ec14d475b8b9a1d6a54ac1cb0aa925f62da897c952716d452c4a67897e13da4e6c525052d272632186390c7e299a49ac5b70b72296a3e8c9d50ba62742288c9cd0b6a2722040c029010103de07b85108263344c098451589960a5205ec0bd09021452302c589004d169e31a8c610d0902de1eb85a6810302dc040451381ee144c67745e186e624d22efc02b0fa1081e10382528b47177c05885e08643174c3438789094a139c19086050b452a4629781a0951f14ac0fb4a8d89821372354c6a90d092a2631687d28d4b197426086a4950f118c39543c5878a0872541c52d0df52a0631181f694ff0c7c2754a7d8b02164a53dc5d30b4129e62e983830fc51a9635284dc94ef345c002438f9b0e0662101c203071d29d6356838903fa0872539c4ff0ee506a66b08cba806300c40d44a719b420612537c77119b232ea536c58105812546318895094d733641874a4b8a561bea524c14d17791c4e264852b0e25291e31a8684921707f44854a41897619721dac3b50cb91e6632583470f31167e179859e947b0de419d49e98b9a07324d3c689134301b43c54977870633144bac3a512e311f43c6477586ee1dd24afccd9061525461ba8c68926f148c3404935847224ce38e81de923b03fc3b3490b85620e3a47cc523034123c60fe82bf03b9222e3708122910300f4065806a90f73264212487985a2373a288c51119dd214e1f3862882a7054c09f454f8a4211742a7482f8812012c12a47f586ee067435d80e919dd1fce31b86568fdb132432886288fa71a4464f47c38c960d2c0d846018ca2141a2ffc5ff0c0220ba3d4c5290ae91e9e1a087808f4306f43e942918b020a423cfc2ff021e0aea200c377011a0a9a1f8c3f10802009a049c01501251e7632387998d1e074a3c9c79301ad1e5e03a807904720aa23c9c07500f20b9c11582a48b7b08ac0f040d781ae1e62186c74509e9035e3da80d6852316f42c940d7861a035c3d3415b86da077a06bc0d70d1e20243cf815b0a621e7403d80770a460a420adc79706e213c406b868f02b602ac05480a7073e155c1e481eb00f201dc5f18c1b07160d843c9812b17951e763ce87ed0a6e1fca3cec5330a761fd2191c0ab013e01ec03a83228f2b07d41e7478f80d205ba35fc52f08e90c363cb830d0f3a18ec1b886bf09821ea429187a08d7f01d403b865b0ee20df426f80fb033e14bc3cd430d8f2e0c3403a807706e2067c07d811f18b61e541dac77119b20612186c52b0f35035e3e08359076a0c3435f879706ae0d3c06b852d0f2a1e3c17c879d01fe368c18540d7869e1e541ab878f05f218ec06b879d0f6f03fc1df40d7869e0d5c317837101ae1a5a3d4c07b00ee12f4260828f0f410efe6d0830a861b1e641ac83b50f6e1f0c10d83bf01f60c4c3d482f31b460c321dfc36f00ea01e403b80df077e0a9a3dac37100ea01dc3da47f18a4a1bea3f5c38b18c91f563b88cd91b5d1f0605480a700f60e7c00247b58a5207cc0ce47918982137a322c64519710ed63ea87c105f20dc403d80750036004c03b8357069e1e443da8697076a0f0400287eb033e048c31786808fd714b429187eb0fe2130407f882f89be201e185874388ce1d0a34bc0750036004c03b869701bd1f1e03a8079054d1f0e1b887b980ea01e415447ab84d20a9a24fc373093d1afe1b7807500f21a8617382a6893f08ac1544327864e00421cbc6a10f11) (ReplayFast.packedGroup 6 0x76c6be805c9863174c6184d798a5607ea6bbc149074d35d63128617066d0d8e17a83628faf1f5c32b4d7195020952097c149025d339e0468ce699f30dd467c46cb8a5a1b2a5cac37517291ea634887a88e9b14743a64cd38a46334a0a9c0e702a531c6325868d18e12a5e3238a96825f069c09742eb85d60b8c0594d6f8a4a15e2403c91d05ea201a6b5c03f00d535a62e1829a8eb30dcc3ac4d67809a10326b2c2ff03d1358e2fb83aa9abf01a46aec13702d92d3618183010b02105c1f88b4d1835052e5e08ba102962f326adc2ab05520b8c14c4ac581062b12019cc0f18022ee40198c0296bf01dc03a8b5e9aaf01d403d84769aa704e44c385068dd304e419b4335826e1ba431383349aa3100c2c94b438c9e09445a14d4f8196023a6a6cd1900091aee1b881f30d7520761bf881c9a93072c1ce4959881225626a3c52d16c204545b34a3f8b0a089c160420984120a62342c4bf0d0928d635a80049453028c5614a01837233ba3edc1a1033a03a43ed49b9809a048a4a4ca29140228fa05ec949137100d601a80bc9393272451a43a985960ea26a2c11503da15cc06f80f7052d34a611e8d288e9b15243a641999b2e06626a0c1150e2d34fe1fb84cd03ed06f60de859b03f134ee33c81a096bf027c0538b5e973301ec5cc4b858c322e12669c18319a53306660842295bf1a0456f819c9793070409f4bbf838203bc09e41c3838633ba5cdc19d034201dc68380e91b1601340028b9987b2009a5cbc29f0b060f6412a4a4997322efc5248b96825f03840974b9997362e640a78bc8973705240a58b9a9a730b3414c4d07804a00843378cef1a0e02bc69bcdc5000934ce19b83330573071c09f40e38572038a694c3751a512dce5b9828e81c70d840714987892e109237ec6410df925264c3837b129134c61bf83a6855b148c1564683983230ac3418c2e855b13640c182ad1a5b124c14742ad8a46339414a82ad030632625e2c181052913ae5e68ba1181e300c2758bf090a321445e24d2998da344c69449138c9e306c31449019202244a694c10b03d1349e1eb887a9a470f5c6894d21866e347e07986289a2f0b0431285830b0a0aec68ac10b004d344e17e82ff004d25661ba83f712b1306e1808c1a9a2302bc2124d0f89a2339260dc303004d12ce24684b2944718d460d46a98c6a1aa24acc11f0f3d244e4ac838b1225280629b8a22929b28044a64d0b8a6628223cfc79f05760bf40134d098ca21354181862899af131429d8cd69a0714b462c8027021a0a5a680c65119c533fe04686be99f704dc1984081974202045dc4cf982260782505c627066523de1bf838311ed21464288bd294070dec418494d940614ec505485182962e9a424c84910a214ec425485590aa213e299884e920f25341c5890692030e0c1bf89008fb314a43ec4cf781d603b4314473f81fe1cfa67ac0a5015e07e2676c303066533ae0df855699d306f41ce4ce78a5e11da672c523051533863ea877299bf0dfc3f14cdb81060672669c4d9052928d631b8a34999f0ddc046822f05511e3e09b83490f1d332623a86bd08b63242639c01b18e5330632685b09973244441b812b133932de30c81fa995b0f5c2134a3d8c7e28f2651c12b179932865c181de993f0e0c1d24c738026048c5b049718d1a31ca342c63f0a7e1a12343c9710d0d326e1c183dd15d53256323868d19d112b625684a701651c8e296829681c7038c3914c938c4613345a146058c9a18a42c3c5870c0928f63a28c5f098a14ec27a8689024a28f2647c63f02562a7429fc53f09e913fe31a84fe8d8b36c43628788861b0c343b74b83844208c401345438ca22e0a1d1c07d0746150a637c68f18dd323617980ff0615321e0b9819a990b0d6459e4c838a5a1a5263dc35d13d131d61ae81cc909314d429b884898e7173414d4c71869a06c2637c35906291c2e661870b061531a600b80210245318e2e680b898c3141c24b8554900f03fc4034c5b8336067402281229837318c32d4be381e605025e5c0db03f202bc25b4bbd8466095a5cac11b047a0aea5c8c537158d03360668b8f8092067a5c3c34b03992c6e07f8b1a8927124c1564b8589a22d0a5c1c34919c52e061ab817096fb075c1d54b7b995a196a066c19b033e03340474b79802e00942064ab387ea0952044c52f01122aca203c52f003202242038478864319041904b7782ee31e2548c0fb039e2a425b9c4930aad2c8e6268bfd0aba314246ec0db164523562c2822304a9233646688dd0a662352466c5370a6a23325b6c3c904d20f2a5b5c5b911852da6296824496cf027c05381f90d2d2d8e5fb8c350aba30e25b0c07700ea067a10cc58504312d7e0fc819c96bb066c0cf80cd03f111e623c847696b311dc5a9c0d109712d461618292969b08d412b4b4b87b20ab25a4c635077d1bbe29986ef0a19291e2dd81cc934314dc4d08a46968f193c12885810b7e16c259fc4bd0c0e2cfa4bac9750d0d2d0e2d8849908452d06575838312e90a461fe8290967f334c0fb41d38b86074a59ec5c30f392cee2e182d68e6b147c39a4b3987b20a7a3b4c63d0ba614dc3b44b378a6a2b1a59ac5b913952cce1c18db09663193c2c48628945314ec29a8a28897712ec32d4b2f87b22cb6026840e9657161411182c0965319343144b27809e012c0fb4b25995a)) (q (ReplayFast.packedGroup 6 0x1d7c5e8886b118e19bc171808d199201840ce450f89821e442878c8781f6321a56dc3fb155f172c557475f95b61d7a711c5cb09092b6e473886b104e23ac477868d11da1a4445f8adb06fe22ea6f4c6f70c462fb26b4c25116011d7e3af8c9b117d2f46473862d10d62f443e94c9b8a5237a23afc8ef0ebe35a42d98bf511da0a6c3258647116e23ac2e98c9a97eb2fd415b4d698ebe23bc6b488ed0c6a19643bd847d1a6222ea6b4ce230c8e35a2711c75f11de23ac2e9863d0d0e22ea3afc1cf0ebd38862e488e69c3f2b744734e1d91d62fd6473882710d52f4629388c696ef2ddc3a742d78b820b5a588c36f05ce2c42532c5d314c92e965fa8bd1029a2e926acc52108be0fd423b448f891e12e204dc6ed1ab2026a70dc58905312dde2b78b770ae52ca62c08b2883f303640fc4e199af61a7249bc66f126d385e13e82d185a2094a0efc36d06a2077c30d81b09c2b132437d81fb1c2701341eb840e9c231f546664e0f869a2022680c8290b61319e46988bf11760dfc6d8448587f609d2039c48500e5318634e842294af092c68044d381da134a309c54b091615c20fac349026e19441288a5718ce0cdc67d86210c2618941ca841f18c2244c0fa806380c605ba671c6db047209525f2c69d084d1c7638e82ba94af19341288ce319f604dc31386210c261894283859b092e072c20f80b312260b1c0318be504f9242647b8908926b252452b4511926a1442706c0690b8a0a1a305c60b0c2a1f4a67cc35319f1382e26484cd168532f658b8cbd15d530761b98d1305752a3e2028a8e867b0db456c804b0679302e1bb819a97cb012c020816c86830bec1a08d0086c33074605836117c938261b9822b0cd91bce34883710de50ade2da88ea80e30adc0384e0789922fb2702cd9f07391b9e30b86e68da30dd43684e038396155a700c3f3041d237646e80db0c8211d2414c6250c2e0cca413c22f157d11be2378b38903b20744138383071620a21e5c371079534ee33b8d3a87a70db419e407387a601ca6ffc0491731347e1eb842284871b0c03f417d863e090a001c14d034e000c0be4203842a0a620e3c1c7028903c60788d1e8017002c121407180e2080a5a5c46b16951bd637a8d7c94070ddc04181a092a726541bf89689203250c4d9837b130120e641c890f0716255241cc38306fe23f2413c81d140620e2103c207050d207640e8826817b240405e490d921a0e2c4a94ddd827618025e2c52317892d862978472933f06ec09f481f8092377240ec81d103d23ee1bf838311f52666495896b06f626624b7c96f12620dec4cf4a8783ae2a1c2b0480389922ca23fec11f16c11e963fe88030f4920161288284900708bc55f88050b6a200a5b0c3750a5a2d826fec11316c137ee1198abe893f01d403c849e9beb14ac2018d569be701ec03a8474900b20142d9801f1bf602ac21580b91be61a3c3248df51bf137ee6f98c850b66191c055801f1bea13b46fcc6770cf22d7a6fac29b039a19dc33c8df516c137de03a80790cf20aa26fac07500ee05840ce4df38156007c2d988051b3a108c64a842a970f192c5c34df186460fec6ab4def8a3a0a3a6f6c5b3077937ae33b80b88d4301d403c80d706de1a82363c36f0d8d35ee0128023060935861158cf8950314ac2018a810ded151e1548547055514061bb808d0306060401385011af61002280c2e305d61174145850108e92aee2048aba960f161411386f68f071b345838ce68d0f0dfc3438d308913099c0b3430981a61e0a102c1fd040a0c22236c63b1ac22c5a068c46d01a212226f4c1f30ae5379e0f583ce9bcb09e41e74de3856207726f0c0d90555377e0b4827b02d535761a48d5c9bbb18b431785189b270a8c4544b8183d62e026afc3491abd21566c98a549093212442a88589b23193c19d4aa386f6315c1d2828915451a7e31783770d3d166600b859897db14ac20181fa805300a402942f785ee0c2a061c0c3017e2fb229fc63f0a7e1a226a7c52d1b2100f601e8d4e9bb734dc1ec80049bb31fc42928dd7809a07ea336c33f0cd9375633e867b0335374e15e82489417186450542cf859e0a626e8c48b0851373e1a1870584a209fa189c36d06260f3a1c6c38d0e0937361b8819c852708541494dcb8bc616c2244c4890969371e21e80b69b8303cc0a24b4b89122d2a6dec0151b790d9e17c83669b7f07240a14dbd8046103a6ddc02500460c141ed49e98c960d2c4f44db98b9a22026dbc0d3037607e26dac5810b760b025aecb5d0376066a5e4c0ef179136b601f81229b57034c0fc414182860504050801500d536a624883df0855124e1ec8492957f160455f4da7910209f20abc1571b4b039c0a0495f81fe257a6d1c13702dd368620f8c1b1a01367634680b89b3719240e6467f86aa08cc6cd81df0cf219fc1604d9b8c4a0b026cccd13004e041c0f44d97823e1e026cac6270c36141a3f5c5d30b6a1faa6c9c979071624e26c8cc5903f5363e1ca807e95b30db456c4cd586da08cc56c4cc5868a07ac03f433d867a335256cc33d0cd919060278b98877b1a3414d43978c820e5c662405380a62b621d8c3bd07621a026c0cd810e4d145628f85149b1b0dc4317869e9b13300c18f8c1880bf030402f4d878c7229c26c1c63f072e36c2263c0e1098e13d26c0c7191afb0bd41b3405d817e) (ReplayFast.packedGroup 6 0xe7419a42cb874e0b2c3b946b9843629b2351c21f045a009a343c4c90e9d19fe1d387270e52336439e86d881f303e42c3436786f60d9a333c34b1011182e2e48aac855f0abc05d460390722402167c6250c361884313821519fa0b3c2d844f3898a14ec27945fd871636c22ecc63b0c6a24c22ebc949149917560848119004d16de0eb800c82fb0af40be45a78c5e200a2b0c1bf0ccd0ab601082ac8a7f0dc4562450f8ffa351a1f6c62307d9074630781d08a1b1a4464d45018a4e182a26ec3531ac1030e06080c2898f05646db42e38caa0b8a261c51f0da912ee2648dd88383070468244a98b9219fa24ac4990cde329457a800488eb0dd468b44518606348221bc36f1ab50ab600a82ac87db135c5c243af8cea2e6a1a3c5291a890b8e31a89c885b70c0459840b7835a02dc23a4207840e0a1215bc04b1995002e69e8d7f00161ae2148c5f3181d077e1c4821c83b30ebc1dd868083ab1494346856e83a3185c312861d17c9072608e810d0b0d040e34781de81df0f5c697400d9a620b2c66640019c3a000445f80ef11c20adc08181d10392076400641c981de238400088bf039223b414888c70fe61ddc35182db0bae17f4473849d094221ac57888c2820703bc47081c911da07544658291118e1fcc3bb84190c6e17544358377011a168430186d6801b1ebc3d88d0d0e62125421b800d05c500e625f86d6801b0724476829101de238400088bf03aa232c31b842d056e075c01c83ed001a130c08187d68073072447681d511960a443f98777083218dc01c83470fad10de0e488ed0522075446587f30eee10643b8837d09ba0d1e3018a7b11dd0b8e435859d07d2231c3978ce6856f03bc4708001117e072447682910fe61de423185650c6e17e4576429183922fd447641d5839223b40ea82b716d60a4447341d583aa234c4638e0711cd075607788e1118e075424e84a111860fe4366886a83ab231c0e488ed0c72195c3bb83cd10d6075421b88c307f21e0a0eac1c911da18e407788e10cae21ac3b8874b07d2339c228850d0e6a236a0e4c8e710d6075441388eb0b4616dc47785d30b92314a0bdc537134d01b61bd8bd0800303bc470800111a623bc29b806d11da231c0bd85a7024f17ac592406d918e01b440d800111a60b8c46d84c5024e0d1c0e488b6824f1e7400088d301de2384477863f0a6e049c47585a3186101b600088d311de03bc470853700da1d6c46142e385c6334445b42e38a42000446988ef0c7e03bc4708537024e0c7409581c9097a0a543de8bd883930004469812b01de238447785370a7e0e2c45d4001918e000447681c902f705ec15b41c990d6000447681c906e2231c47787730ee20df43a5877908c60b8c46d84d1178a343c22f852f052a153c3d9808d05d62a9428042e38c6a14bc07788e10a6a158465781cf1186143c17141d583aa230a229c37105da07bc1e740018eb6114c347862b118e14bc1b884f101de23844618c6f119600041f488e70d0229f433788eb0b4623bc46d863d0ba614d43438b92800303bc47084a10d1e18ac297837109521ccc21d80010ea112a61be8a8d0e5a236a229c68f0b6602e20eac8e70b9621ac57088c6818f12fc31c865b09761dc43b7877906fa1d142318767195213d4263855f0072069c0a48103018e125458541c98a6223bc31a812683471654227417b9c3e2daa093c4a90d0e114c46180ef11c2128440d84f10aa2142447787af0f62125c2ab80a1034606fc0e481c51a4a31fc5fc8bd517ce313c0ea812702f617642ed8d1a8953114c077868709e215444778ad311da12a43c588ca895312fc07788e1103613c4543855f0eae1d4c2548c5f196a2e4445b88eb0b821e646334a8781de238433788c70a4217e44358a8715fe22fa229c0ef0d0e13c42a8845311862b5c4768ad398ba1dbc3a28ad295af114c4618ad70eb622fa56bc453118603bc34384f10aa22b5c3c484a915a52b5e47780ef11c22e446d888eb15ae0d3416b4ad38f16232c25f84f28f171cd41fe88e688a703bc34384f10aa223844778caf11da01b4569878b08a635044654ad389e223bc0778c6711c101b607788e109420d6c036878b172223ac3cec79d0b76239a036c0ef00da238255bc3ff041d1a1e46988e70d0e23b44778ad311d60adc55b4ad38d0e23b407788e1083a2b4a343c6490d0e25de2e48c748d0f23bc34385c911d62b1c3c584631036192407788e105361a3c45f897183ae1582343c81b0c9218b407788e111de1ecc2dd8581083e13ec14d86710d1e36d453e8629117e013c60d81d711760e6445b8ad70d0e30ec2f8897685c7182446540ef85c623b45ef88c301de25c25efcbdf05c634744764bdf85c623b421680ef077a170c664475f8d1a06c2077c2e311da1924469875f05c623b4477864711d6174c2d1864901de234c32588b71b8217345ef82dd02560d7440d4dc18b66370430b88e7155a21aa6e0c2e31bda23b268ece211b391d7e27882e311da1d7c323878499931e143af4bd185f21912077c2e311da1d7c0e4852917a2008c07780e7199214a417188ed0d1a18ac340837710d5332633786751922066c68e800497a304fc63881448bcf37042f382968edb1a4429483710eda1bca186c30d0cad0b8e4778bf50ebe14c4539837911760dfc45f869103e60f2c1b881f30a52))))) (q (q (q (ReplayFast.packedGroup 6 0x105c03481710222306c30684568087010c4e385b5149e107402185b5149e031c46f89c7082e193c12887a50b66289431c823713520d0c0238a5512f2215c17a8c5d11de0efc708876f141e03ec10d8063050628ec0328c1b147908de0218a5516320dfc4bc40c78c9e1e9c1ba82fb0f4a1d4c45d833f0cda09442cb8333066e107c15c40638c5e19bc26582db041e0ffc1fc83ef055a009a021c0430f4e0dd42da85b90f4a1d4c45d8e090cda165c453833f05f6193c12884170666107c19b85b7072a04fa021c0630b6a010c4be88e514ba216c17a863516921cf447780fb1486285429186fb0bd228aa021c2370686018c2dc85b304a2031c20e895d139e230441e82f50c6a2d24708873d11de03ec10d89c51382010c1f6820e818f094411b834300c616e42d980c7139e0dcc4e140c7818e213451888d112da18d4538873d11de03ec51087171409031e06385e911d10dce3278372818f094432783430b66031c4c083738a6e1aa427f85d106f23402063c639082e094432787a5068616cc32d877119b236bc10d8dcf05060b9c0328c1b06660de436288ac80c708dc0f583450b6a1954031851114ba01a42f48da31455018e0f583450742018c063404784a2193c1b881eb068a16cc034880505060b9c1b986230c3a1894307858910520cdc2bf8047026a04440e14373868a16cc034880505ca09444d040c78b720dcc47488d10e7a14dc06387b311b1018e12887a5026e018c6d0437384a2193c2d983d504360a0c03489cf06e6270a1eac3d5146238444b643d584a2193c62e877119b236bc4c083738d8a2bc41bc85d10e96115a193c03718ba1dc41be8639097e03f4654876b07aa080419342378b6a08dc4be88e5135e19fc42d81d706e628ac342818501f603fc5418a148d0b075c66c87271ac519fe32a85110b6a1a1433f8a2a8d0b32fc6af8b15142919fe32a85b518ba361c3b8877b01f6336423e8daf0436229c0b689f2875304342de42378b7219fc1a485b714c218d439e823712aa22f441a89a311de29c44ca80fb0996083c1fc898e846f18d41d4837f046e20aa33fc5b90d0a16dc464837915fe2c2c1d4867f11d116de4ae89cf131616dc41e48c984a20cc4327833319da16cc3d28417083a306c09f8065015a028440282830d460bba342c2510c9e232422b833119f6282c2d982510e9617442dc868512ba273c4c5837f14451a162d982510e96174409287a5082e01a43658c1b050608b434288ad14462bc41bf896c8d0b1a144d948c98b720de430689cf1632262a306c2510f4a16cc20b8069100a183414147b39a822322342c99b132a14dc342460d8b360b1c68c8ae505de18343d986a28e7b18d429a86a90bde2dea11bc1d7046d19fe0eb867f074e03ec07f872914361cf42968c5d0df628c21d4c3a903ae2c2a58ccccd0ef611f451185f107490ea65118ccd0be20ea2585c85f0d8a10744264aff883a26cc362899a9343193c2d8841b0bc511462288d328bd317d42f489a0938f16e44e34af18a6e1aa207cc0f9184d1db61ab876c8bef17dc2f48b4095db32ec0004ae1899214945bb87f08af315243d845278a4e15e256bc37715a70234297819c958b04ac6c147518ffa1d423cac2e71b4e2b021e5c69103e60f2a3b6c6910f2914fe1a784dd02fa08ac173811b050e14fc035450d83e61ed43b6850c95732f4c5d3814d17ed1816264860491c7316414b43738c7208de2fb8aec844b0dcc0fb88e3099e133411b8225004d0ba617082e901650b4e05182d300d60a0255ac52d0e2e0a5c26789c99392067a552c21b02d92a1e58b8cbb0436078e07d816d8eea2c6420a414582e205b40f18144949b0ddc5264043850609fc0218a7d81aa01aa53dcbbf16b91d462968471823e1d4414b43479af6318207bc6231c15037e29683470d9604540f68b690af215cc024847101ee037a196c2ed065929a6089877494cb0b9c20a4a4d811a0aa2500c3a505120b6420049cd998e15924e4ca010341269e1f98d7892ef046c68a495b80422802480c0e7027d03c6078813e91f31a441b88d4a91df03fc53848e391c60aea368c11f0da2189c10748ed823e1b44313829691d70ef430c89cc91c7189c0fb48e184561b4238fc2f31635037e0cd871f01bd10561bb841491b70e0c3b148d783da05ba469cd891799233e119827c919b07bc66d48cb809a2e3a463c4a112b51d1e2e383fd053619dc3a348c38c9225da45fc62f19ee139415b48bb80461d4c2cb866c916f17bc2fd8c16907301dc55a47f3919a1fcc46b481b801200122ecc6390bb116f662c81f689af19bc314829189b20a4218fc1ed0a52302a148c4d7004d03e61488c2e813b188c07c400b863e0274159800b0e0505f61b985bc826306cc18f813102f9200e05080af09711fce471853b119d1f563ea86568ccb18bc33247d7930e32223d9c10501bd1ec626885068f5f14442e78c2c8f3b313c2f88c128f171cbc32685068f071e0c06f41c381be068429181c280b700ac05f814f00b51e0e47c81c08f03037425c475794ca29a23a9c33f0f011d4631384cd099e2e0c36843dd87ba1f8a3a5c61b0c4a16c23a1c08d08f11b660b986d88e6b1d0c3c8473387ae261a398c4c90df61754396c3d703f50a9610a82a48db336041d3412f957204ba2a6c54d1bb91b5603a82a4866b) (q (ReplayFast.packedGroup 6 0x16e411a86570ef611f43b88cd906ee143c1128579000108961bb8224895712ac0b6c65502da1d441af867f098a21d43df822908062482262c6550f5d08a611781118a5a09546b888d50b0604420b6c16d0cfe08a40008a6f01f614b44548d3f084d08a62e888a882db19fc0b685b9046a195c3b787451972267427b84f9097a131429889a5035a33920bec2a3055631546d3416d8cfe16e411a86570ef611f43b88cd902fa000458b8cbb043603ec0b689e3045204ac42242298a5a1dbc3a2877119b213dc6568b3e82fb1ff408f88e1045605f411485b513e91ede21387b387c207ea090c62702410fc62e583f0870b16041c245f786de2332114c5f70ffa08a22e8c7fd0ba11b9e29688ec8b8f171c373456181b61582156c02305590ebe33983ae877f160c1df479f899a38023cec08511b91df63cb8ce28edb34a430646d1932e257c41b46b98caa0d7c11a8c2c8cff19fc4a085bf0b6f209c2db467f859e000411a865d0ef611f433f8a6f161227d445480fb043605b44d8467f8b7e1ae458445f78ffa2562167c2cf0bee08ac33f82e18da208ac3ac82fd0ea50aa615582e105511d4e526841505c30b8414c46d184ee10522dac627062216d2209c04d08250b3e2fb82cf0bee38244138399046a180c61d467f8cfe17de6fd88a88beb18a41ed84e51acd08c6118804d03c116d6700812088e31ff4238412185fa04845478d1286a70d4c68986d0899f0d3c1b68627099e13346504541916e1e72193c1150a5a302a11ac5410b6616d411a832700862502193c7530bee0c9c31d865b0ef217d44fa88a911ce2944231856506ee02345488a6e8ed7061c2b843278a820c9c3a984aa864f17dc3a98a170ea62a4c2da854111ce1fec3fc82f3161229bc193841d14591d0642e88e7097e285a2fbc7530e8226c42fb8a608ea716d42a085b3046b08d456e8a6d045e223a11ac23513f51d2e173888e8da336640108ca084af19e4151423d94de2c2407d821b041e188c12b4229823e1b44107823d04511d064fa88a9045629921f8c62505fa0bfc1f88bbc8e7b04ac37e42a185421df2255c52513ea12ac1fc87390e790b3e1a7836d0c6208ac1738759059e0a8a354c16f0d52071a39ecca508e51c5e17c836a8dcb0dbc173876c8d9f0ff455746c5899a1d3a354c17101ce05ba342c85f10460e0c41a467f904e27d2112c52d023e08941ff83ef04561e7a31bc44f082e104a2dcc6370b7119b665f860f822a1b2c26781448c0b264c1bd89668443183411882210c0918361ba869b03c2046c689460586ea25dc68981e88bab0d5c706447588ea0b043128b948b7318e431d892c8a8316e42da854113a108a61148c588ba314b408f8d3f11da0a5c2678c6c8b6f16046a8888e8b2f08cc67c4579962e32ec10d80fb02da27d22bbc62f0c0907160e285568a832cd441385b911111476692839e89ff1c1c3888caa897f18ec25f44d58b0e16c225fc2f30f6d12561fb8d0280cf019c0d1448586ee1b4a22bc4d509c1088e2678222876f121444740f185122c42021c0f10b6a27ec1db85b5008608d656d88ae81e308d402184bf168e16cc327825109322bd424a87a5169a115c07844bf808616cc2c08235097e2d0a27ac5290d2232ca20dcb130d6508d6021841b045e010c11a85b5115d106e20d8043046a16cc24285b513f5106e0218235076f16d42dc89d0846b18b42c08b47083e125468483b6844708d41118026876f1e942d98abf165608d4013428d87920a342b940f18b02193c31685b10836193c6928af501e236421d6c3ad076d123e2bb848e89e713242a6403180620012270c6511aa512fe1eb859287db2e845e0814f17e10f56201874117d90efe1fa8592870f09d41fa86e4870b160c3eb437387de340a178c51d0d0108de11b8336833318bc3148673052d00c6018819885b707d4013423785f60ca409f80e703d104860908236857314ac2668c590baa101412240478a5a011a0facdd7052d054631a853516f5031e25d840f0d0d018e2458c60808f188c0e482968087010c0a880470b6a26bc2da806314b9011e32a8043008e16e40fa82b9139e20f41288635018e230416d89c111de257216dc5b3083e19443d2862f09921fc425d81c9122612542d842b9883a011a0fac13703ea14441a4806911ad07d632881370af21e940fa4237821e009a023c047008616d452e823706e21a440f98343079e0b9c45342378b6a26bc031c2b912f9011e02181510b72011c4e782371315011e02387a5082e0b6c4cd89b3132a18e462e80630ede0dcc4d142db882e011c16d82f10c6a333415c876f12da25cc1b9c74509e50bc63d28063057225a216dc043008e286c4fc83f909561b3445640638c5e19bc265806305b6044608e8d02808f010c023811102a30d0c2864111818e044445e8a991335044606382510c9e044415c8ccd0ef611f43bc86cf0ede1d143b8837d0c6a16e43e588b912da03fc4af84bf163232c453584e105e20de41c2838700760cec09284f502a2150402942b986fe2c62088cb1f11d1011e2dc80430f4a04441a186f311f20b1c1ca82ed0166011c20d883c808f010c1a188f905ce031c2dc8047110d04462dc80430572262c088883485730ae442f8b1906fe20aa15cc5b9008604444e7823796320dfc4ae4111869207b4128864f0f4a) (ReplayFast.packedGroup 6 0x1ac05282ed00fe043c11b8428821f040c3b2806a82171f445d2410382161a3c1a881b10c2a0b14081826d098a0db430d81e9032a18c41d883c68217116c238852f069e143408583f51be21db2085c10b08b60db4238834f021e013c28c410f8ffa047c090410b88e214bc087836d069e14340f0810b08be37c41c3445f86da116c1a782310dce1462087c45b069e1434238852f021e16441fa8df10c19043e22d834f08be11c42e7823706da08c43c9810f0a7111c61a7836d08b608c423885d1081911c626e84710815116e22d834f06da08cc499445b88b613dc25b89ca89ef13e43488677010b12c40d6808488b7116c22fc1131701116e27c84f70b9e0d3c11b879304421a44258867706da116c042c477010a122c25c445b900612c4011845f01a2116c6778ae889f313e422c895089f30db4318845909f21a0225bc4b70a3a10bc2188bb48a3b2eb42198c4c89f314a425884f793960d3c3ef44dd8a5a14bc20541dd91e207741588c16899f128441f423784a208da1b3c68f190a0d9a262c36d06a21a3c1e744c182be078225fcbfd176a05345ed44b7988e310421a8ba888db12a4454440d87ae10321dbc3f512650e062458780846f0db417d864f06660e5417d864f046d0b5616a851c86cf385c1e34353892e347a101c20306a610d42178b9c86a72e8c2188c2482430fcc1c0410f8a560db42678d79052e0fcc087812119410c7e20184b0813707f404d8de2857715046298c150be6313215cc0b11ad90abe06d84b682db1d5c0b6420398522e7c2198c2083a7191c1aa81d2826719bc29186d282331b6c60d87ec822f1fc434386b30e9a15245a5876a820f132c17083d9051d037e20a8a4d0586080a02dc11700b6041c08c80df097e21d206fc11700b6041c09980df125204640f6800110ea2c543ba4119822e2482083c11710ea04cc08b892100b60ddc0838117124224ec02d8119125e32fc4948911046a000432e8af30bfe1dec30380fb08fa2a945664119822e24ec11a86390cae248402d813310ea0ddc04682b9007224a206fccbf01bd04266fa8a810dee042408c86da8267250408bc117076e0aba08bc117000208d4442813310fd0abe08b88a883532bac2f68c9e826718ec32c877b08fa1dc438c846d05e6337401b837b18ae0abc1d241178c76016c11a8377022e19643b8877b19b21c6423e8353026614bc0468a87033e00040b982bb06ce25fa099c05b022e18ec11a86590ee233641a9871902660c7c0b9836712c904ce02d81170c7608d432c87710ef611f41be871906ee19540d489f502660004236821b15462592099ccbf13b60ddc11c8133098a279a1a9c0fb02262bb20d4c1170c7608d432c876f18be27b44ff8b3313c5045e31d805b046a06a411a805b06a632fc4cb89ab0c76195c4c88377011a1b5c4d884c1022e26921a9c63b00b608d44ce8353135606a60f68991097e06a43ba43538fba0ddc31d805b046a195c4c8852f011a00e44cb811513622a042018b07047616f208bc3770a5e19bc36986550d25041e3cb82bb022e041c3be83f506a50aee11c82bb09ba189455944dd84721e5c15d8c1d0c4a2af2262c791151a03ec1f4871c826708e41bb8113057618843168523026512fe0f68a688957137445442b99bea2c1c15c8bec81bf12ac33c80de89571f2429481ed0d9604540d0819b16d21ef4204840302d2316401e8ddf147d0ede2cb805a870304840f442e1899634b428a41a9800203ec0d442cf844e095214eca810dee089608e810d0db505f63668b9919fd02ee413822f054631540be85cb04fd016e02d82350cba1dbc62f80bb059e2514488894719be23fa05dc05b10ea016c4a089110caa0d7c11a865d0ef611f41bb822f104e08940be82d9074a251c1bf88fe80b70edc11a863b0cae1dbc62f80bb00b60b3c43f837b115e1f8c459405b817608d431d86570ee2336402d8001197603ec54182e081770edc11a863b0cae1dec23e876f18be1dc438c837701760b3c1158aa3130629e44c240bb86ee0edc11a863b0cae1dec23e877119b219541af8001162e32ec10d803701f612ac413822502fa0b641d583a5039e0e0405d8c2d181209e414e83ed010112ae11a863b0cae1dc466c83b700021dec23e8578876f0edc16789b5136e1fac4ab43b780b620dc11a863b0cae1dc466c8001136232ec25f899101f61c4c4cb42e1902a323444a416d8b4630ba0a0c4a113d5016e02d814102da21d4119823d05c224820b6c9410283016c11a82cf0b72195c3b78c5f028228cc4ce8a79146d05060b6805b059e08d42dc86570ede317c1db84ab028220da255c2350cae1dbc3a2812b14cd0ede4cb8a1d14f2287a0a0c86114f2218a02dc16d000212ac000805b0caa0d7c0b682350c76195c3b88cd9076e050464688148283211c0a08a06876f000402d82350c76195c3b88cd9162e086c26285cb076d016e000816d095608d426288270b72195c3bd847d0ee2336411780010caa0d7c0b682f30da22c5c65d803706ee08940be8c2d05b209e413083ab1742300c53a805a898b05b43a08940895724a458f882488eb315413e423d8f2e11d2112c5cb1859050611281411945089665181431b4a06ec1f6416d844a05b42e585d10d7108964a0816d044a172c1fe85d1155e08f44354225936222a4255816d0cfe))) (q (q (ReplayFast.packedGroup 6 0xc9c01381730496086414480010d92259209ac3f708121324279872f09c20fdc17e8118820b041406b8384820b08d4078836b0b96035c1c2888f06ee03c40f687c90626095413a837b0c4a185c1a48105026a122419b437b86ee0eda189c31305c608d432c877106fa0fa41bd431381e214a406b888f06ee0f1c12a86230b0a160c18982a918e6021c2708026878f106c1bb8529194e0f1c4dc89c9010e10321e3c1ed06260b043098668876f09542c286db010e0aa21c9c9fb13ce335c4f1436b869230b2112c623044a083a148c29101e2172c1a1888f06d62c421c2c9db00022c7c422437b93b632a44f1437589920fdc270836988120fdc08c42918e960a42193cdef09260a52148c0f105220c9c2df8704852303c411a829106e214b444782a305560a2467e834304fa220465f8115198a07ac0cd837902e60b8c32b87710e320da44b2436b99fa0b0451f8d3910510d9e1258218852303c41b8888f05460aac1a18291198a22041a2ccfd04f90a461c98290864f0d0c0784313826e0e120b5c13702d50be61a2807f02b22c020f4c1e51b1d041e1bb8b1105ce02ec0f58243064d03c6490823503d2223c078863b020d0a4610482990b962de446a41078cb21dbc62f882713da279c4fd8b3713fd03c644782ad00b60ddc0998df706f6095429180f1020e05cc11a863b0cb21dc438c8b1105121c5c4b240f1911e0ab402d8377026637dc1bd82c10b96223c156805b06ee04cc6fb837b04aa0b0411a863b0cb21dc438c862d0a46035c5bc84371bfe0c14043836705220a3c14581730316062418982f901e20daa189c655104e2c4417385a318aa194c69c807f0a0609ec1ab8a49062620b42e9883085ab2aec24a41e98a5218b41ba81e900b62e5c3e9800505aa0ec61738d5483d30dd41bb862d03d2016a1bac37500b50dee2c286db010e10da1bac1f306e218b427a81e90c3a2e5c12a8005075e1d943f741e98d2207a21b6c3db06a90c3631c830c86cf1b6c26b401f803a007c2c542ff895a0bfc360852686ab325c355409d8c4a02721a8c52f0e850d3e02482a885ff12b4645425984b20bfc035434195fa33a40ce409f813e01aa19fc3fd15510c465178767143108ce18885f481af08cc70480d6867b009c26980e70a0d0bee267883a846722a411980d7067e0bea189cbff180e2edc5ee8c1714fe30f217fc59b06650bf6702800485f70bec34d42f1889607ea11ec2fd11f6243211bc72f0986261c1f18784838b075c4e640d781ae0bc411981c506aa016c11b823d04ee10544fe42f181ae07141aa805b14bd09ae126828084570a5c37d8619192507161ba81c4828736fc0a181bb0ae507860f0838b0706252a0f0c8f306fe24120e9cb0508ed07160e984a9038a1d6445441c5838a074c31087d883a7074c2d180d700b60e640f041d381ae07140e9822180b60e6405e8c1883a71a340e941c581ae0714110826b0a5e0bc20e2c313004a071411582ff08da0cf2115c22b0ea50bfe20b841f062614bc17f83d7010b0214239433d81ae016c1cc80bd0eae30f2189c313095227d2189c0d700b627f20e2c0d705fe0714297826b04420f5c2d18417091e2d820e2c1c504420bc624f879a84d737f45af41c585e20f8417f80d70732016c2d180bd083e071413542ff80f60f7c11041c58a463394147849b03890bf64bd89ad06f624f2178cb3b0b450b4605180a50bc90a86150896e858b0064012807b09ae1192150c909071623dc4a74287942628243778a0c84d715440ad8c3884b72664483837f070623d211cc9ef137d08de02d88b083d319bc17841e1817a1d5c60f40d581aa0aaa081c5510205071e2d18d5504da09ac0cb41958b9a1e62087cb730529040e0ad8c2a81af035c11582331151035e06b834f06da043c081827f19fa0a8a0adc949126a175c2998a38821f0d3c067815b15b21e4c0874103819e111c081410f87e222a2081c0cf069e056c56c879307e20db406b828704fa171462a8d9281af033c1a7815b15b21e4c1f88dc2819f035c3108671019e0db41a789f703d209ac0af831281af0d3c067810306da18c406b8ad9067a0bec328825906820cdc0358139013e1a7465040d781ae165c25540d78f26088400c80cf06da043c03580a301420bb41cf807e819f040c1b68631069e035c56c833d032a07cc3da85290d2223e4379839507262b7c06782a1016612b42a587a8832b116406b8cd501ae040c1a78d9705f60cf456c8631032a027c05584b9003e1f84162865104b613f419b419581ae0bec0818651069e18c434e8220824306541d840d7869e143422c834f01ae048411c85e10f2e0f5c30641218f26035c1a7836d044208ac173853f004a08da06bc0d7069e22a43b6836d0206071c0f281eb024208cc6798701076e36540ca8187092e2c4c04c41c781ae0d3c454876d0206071c03f8025083e0b4446741c781ae0d3c454876d038e0d3c081841f05ca08cc0f041c781ae0d3c454876d0b060db41368cf3038e0952162c519096d08de1b3827d0b5a173a118c02308ad046e4c384250236141a0f0c15b05060bf412941c78462348a090c1771aca04f208dc0af16e1044e0118410821f0c242604103821e0d3c081836d07a607840f4826b05fe044c1e7807f1a76071c0b58880822707ac184410f869e040c089811b02be) (ReplayFast.packedGroup 6 0x170c30c829b0cf22ad2009c013013d03c611d8227004d03b63148c9701ea1902073c1a1033a03a46d640e3809e0d3a060c699096d02fe0d68dd1195a11ca059c347084502ae67a82d11586179204ac85910420e0c419409199ea145a047c1a10822067a038c015022501be10782450c3219dc14d40658c6208ca02fccf5159d017615588a880a719e433b8d3b033e06e46d5403d8a560e12019ce2301e100ae201827480532a0407840038686143401981950686000c014802b1b5a03b407380e900ba0cc41ca803d00a6040a02ec34304be099c0f48c2d0086040c01ec523021d00ae1a1803300522f040018065007a0d0c0158b550c9e105c128831b0682306c1ca84d70a460eda01ec033000606541a1803d00a7010c2238c2c807b0d0c0b6402b8aa230ac42487f301fe25345068d0b142500a6317803300060d0c296802900560b9c12f8095007a0764198403d9792054c6e68715007900ae1a18033000614b4015862f012a0bc403288a904fe0cfa015c0330006092c032833e805318bc03288e30496025414b4003806610b41a180030c9e09441c985c506820b9c141823f0055000e019842d06860e8418e802905ce014c02f8ba1005601741ca83b912022fc40018bcc80bb0dc419880ab1792054c073867718b500ae5d083a1178200ac03783b917e20fb40d2805c80df300c18e833118322f245f080910a3630245f88b510376151202fc34300a600a4019862f012a1c8c02f83bb1b19017e1a182ed05ce0cc45e4815306e20474296819d0e2a023a029c029006606541a1826100a603ec02f8c2d00860c4202fc053049601c401940538052098417282e7006606541a183a1063a2d546168bc10086205c1f6814b077207945e4832f027e30645f080f301c60a4c6044029806610b41a1831d00520e54029805f120201bc275405f86862e8460783a1178200ac02f86b708a1025630c83b280a700a41a183a1063a21e45d08bcd00a601bc0018bf080df2d540904053981e2f3405f81b51856380c246849b01f100a60198195068601fc04a802914160cc413e82851792054c0dd813f043616cc087829719da15443198c2b1782056c42487f301fe1f544b44029868601fc019842d049e014c60c8c0f17422f3406082b3036602fc0f7818717c207a4059819100de11ec0148bb8817f2f345d0831d02962f042ef80e1025901c608e833e80a70d0c04a807f085a2f240a981bb027e03cc087855100e230ac60c8c0f17422f845e081b710921fcc06082b300de00ac07f8053129a120c23f828680e30d0c04a807f037604fc0798153052d00ce668834307420dc422583950f5e1674327825106820924038888107c62c7418181c31b5a0474296806b01ee0bb4139803280e30d0c5f881a518062e840cd80bf05ce2d441968c0908f601c20d2c1a7034a2f345e48be083370dc418e83cf09d619dc0cd42498686300c1d0831d0772303c15882491afe1c0c2288881061200ca228cc03181e0ac45d080c105bd112e1a1831b0f5d0d9e0218c6486370d0c1288c030c9e0d042ce83a1063a30646b483671ba62f241738b510de22f8418d8c08886f17245c3431194a6296c5318311145e1da439d419b9792066a001c0030d5d106e51f802704760e1a167c585059d049e0938aa0882306e40fc43e18ca20f82206c22f162233f43ca43f18c961d7a084c1090221088e1468de904462fb21e4c537079107460e88cad0b250f262af8761158d08962c68224833724040cd43358ba62982055c33102a60f22054cc71015602a4053807b00ee383c338867701320cd20e9c1d309610f8e480878287c30c0c37443c7878e0cfa1e9c52d023a232c10743c7823a2ada1dbc6231aea2f2408743b38c46189c22843a98b9a366a1c2c28d1a06101408e824481ef03dc327834104a208ac1d481fb070a0f5c01343858606039c1c243a9802a07d43138d32826b128409a40b7835a02dc23b439f8a622a7a1c9c5c510090e161288b1c847f012c11f437b8602295a13fc24b043e09fa199cd3919fa0cca1b9c27904e610521b3c2510c9e01fc6b48ced133d0d1603c86d480a3021c116806507fe0474028434180420c041258d32867f0dcc6a74327868a0a8a189ccd90e320b22170c08d06ee14bc3ba82e103390c3610f822d07521a8a17ec53706190b8e5df850685c303a44dc42d595ee26e423c42d386e20d5c6f342c9830a321c6be42ad86ae01a4173836f0546175423a42918a3e0b82146c4cd134d08662e38746805f19bc6528d4d000a125c54a86710ce6072c33a82c71a920ecc14687a50c4200bc30a839f15aa0cda004ce05015e0e6412885590012097c6958006831f0b24169417b81ae15fa0aac52f0f3904d631f817a8267217458f8a16822303c4413888e820b0ddc09940f1820a0a4407886550d2604d429685a3111e0ddc34f81330f722e5c30e8621000a044416a8d551b3e0d045868366826b035c1c28655020a0a4411a80d70d26223c1bb81330cba1dc41be87b901e200044ed85ff026a03ec1f4825506f6188c30e86250b0a0554242818f055104d64ed8a8d13cd0416082833f01e20414148888f06ee1ee40888135043227fc11a82e30cb21dbc3a2839284330a4411a80f1020a223c1bb85290f72044409a82e30cb21dc438c840907ee306c06b82ad0996)) (q (ReplayFast.packedGroup 6 0x1cc203ac52d03d2194403a86710cde0a6c03c808d194a28d41d74079887e385203ac52d0696012c328862f03d20f6c3f686fb099207d41bb80d7021a006454d825916be083410a821301020a8c6ba82c702760e72025c62500ea2ac4180830300ea27d42958d570096009c1ef8ce680eb022c180830300f201d401383f30c420da44fa407980f21324044854d022e1fd2044c3010606038c4fa830106ee0222071c4c90c1214ac19181bc81170c041bb80e280f30c0403c826d00970ddc264808b151e012c154426d80f2189455d89f480f3188434f830306020ddc26482b10fe21a1c2b685690c020f5c19583250322306c0be82a90f8e09b403c42b186ee0ac460d87c70786143a158c67709921cb214ec07f0d25035644080d500d509665b3802683d31a5433b866680f31e9403c807706c21f120d8c895163e205209eca5f13fa008c45841138b5e125c33585c109d900661ac8112802b00646de8599002a349a00cc4c90e1e1ccc2834015802a0064688813c826b32b425b411382261a3c6408b3d101217346564113826a06c43478c810b921d6c08988091396096451641b18d1e32042e48a6082271d6c59e868f101206c40898dd10fbd044e08989ca83631a3c64081b104f20ac414e845303d10ac60d88b3d19a20ac40af8bc0856301fc15c8558853b044c09a85d30a1a29520f4cbc305a635aa09ac68f1902172459e8a5d0d1e202459e8c810a1a173452788a71456272c3638379026906c6158868f0362186c07d86f9167a07a464085c911c907a60f482b10d1e06c430a8b3d0c560a7463588ae853b0a741588b3d13b203fc42142b18d1e202416182b1036203ec64086190e46172450242c38d1e32042e485cd056203ec0d886190a1a0b0c2d58a111396096450f42c381f61a3c4048b3d036218641588c810b9a172428682c3195a083a161ca111376096450d42b1858603fc158868f190217240f4885e85870ac43478c810b92054a158c50d0d1e06c430d80fb0df20ac4161868f190220242e488d085870ac43478c81101203fc2e481e910990ac634781b10c3603ec37c80010d1e320407f81e90b9a172413a825910ad0a7634781b10c3203ec39141e986e21a3c640880919a207a40f58de50d510a4e0c281e6850f035c0004285809e05ea141cdaf03cd09fe06b835e84eb272c41d8023101d098637d86770629097e294848484b312841e440f98432320c12180f8849f1cd465d41a58c8606920b5c34d02d502a61a680a8846f18bc11b419581b60652019cabf0065088e6fa822284970d241bd424987be12446e284ee8083010412c424387fa0dd20eec1fd03b908de337823684772b143038c8e83d30d6c0f442339bd61bea104c11113f907c64e581f103f310dc0fc40299b5e061410d80fb005107e60fc89d280532afc01441f981d622220f8c9cb122e008c437417986fe05e2006c00d03cd07be26483c683d31a3c3f441e792f22584011887c83cb172c1ea41e38dee04420eccac10d25070e6dd8b2c8383160c12a41bf8c5a2ca20dec28d05b506ee36182a681cf220407340eb804603aa0dac36f03d614bc046819d06ae0b9c12184008267035c099800082df14bc1bb808d02de29320d9c0430ee61dec23e8b0306cd06962be85a0834314c4283419b870625d20cac5670965060e284846083030bcc27f8cba82df067c1448af8820b0bd432e83b5159a06543bd40eb845e0442074c6470535020660d8338801318743378675104e08bc55685a304aa0024002846f055609e4030c277000d00263108615076235547028399001209dc6d940238c5a0234011806118d618741d78ab080c3333c030867100461dd41bb8ad301d201dc046862d010203c41fa8d5919ce214c57387ce810310541bb802315a601dc3ba80e9070e0a74046827904ee035c0d0814701010186011837715a601dc30c8ccf045e105416180eb0302018422e82e880c314bc67f8061051503ae1bb802315a601dc3ba80e9045e10541c38279053a070406b827702de0682011c08d06ee03ac011822f06e628fc15440eb845e293420a82c304ee0822011c023028e02340404089845e0aa2011c08d0a5e0ddc06b8089004600641fa8d5919ce0f940cd408981ae03ac04683770c5a0224253856b0d6a34da044c22f011200843a94089811a1afc07580890a5e37cc082845d0d9a100c1bb8c9905aa256c0cf410583e2079c1bb862d0d7a24dc2b48cd301e2151a075caab19ea060c297808d06ee18b407580d70d2631ac0828611037a37142038ddb0046066e44589c881d72aac67a81830b920efc075418399fe036c0cd40eb8a5e37c40c18aab19ea11a46e280ea8307172420d40eb955633d4046852f06ee18b40c184d919a6067c6758561037e03ac32486cd03f218a42c7841483430ddc04682e1059e0aa20cdccff19ce0fec25c4195843611f40f140838cee0ddc0418de1140505e60bc80fb030a1c1c66c8d730e4e28041b241798a5e02341bb8775033e073c36c416d86861d72093c5370bd2049a0adc78715d5054e06b88e8827f14242a8412d825619141cb84a50a621ca457785728243170c4c341138d1e044a08dc647148d044e2e48c80821f0bcc1c1870a8207075c39f40f989921924641872301ef0fdc08d40f599b20df4185860709bd03ce0bc8400813f) (ReplayFast.packedGroup 6 0x10cc542410d8c5a18bc21e851882132dbc2198b8a81f303e4084410b8c5a18ac52f41098c5a18ac52f82351715041e31688a881f309dc5aa40f58c5a18ac45540f1939607e407880f5190a272c07c88830046262207cc9d5123203d407880f9139636d410d810701ae219a083ccbd0bda167a07cc0f5104e272a07ac9d101ea0c740f840f593aa18f4444859d1232035c00080f10fa203d400c898c81eb32f40cd821b05b210544de40f3870604b2078c88901e2272a04cca79013103c607589d280131a44004825e81c700041b281e680230f1400840df989231442858bea81bb079c5e88a2481ab2314584891e819700045848874818f148c3ed40b599ea02d2061c283000102665758a9d090e0e0c179847d08ce1a9c1d283a7162e32ac06281ab013102f651588990046278205dc379059102a63178c97050a08fc1074027804e0e8a04cc027121501f6013807c8023009c008408b804e34d2044c8c703cd0206117803280f308bc084407581fe03d2030c08d0d75015607d816e8097010c32e403581fe043a017c0ff1421009e3d187e700461fea003c293000100162648723197e00d400f800504fe0882002c4c90dc20f5c00f86a1000e13243708005023e04341bb83d3008218bc013802f056e085406f8b11038500be002852d008200bc5448501018d00be2828041005e02bc64e402f89920ddc00383d3021a007c3508027005e0a442a7808d05d60112017c041003e00bc15c8c9c805f19342d184c906ee001c1e9810d003e1a8401386e1008214b465f802f000a00d4278805518f21e2c0258c9c80ab168c2648377000e0f4c086801f0d42009c29685f70dc2010465f802f000a00d42788c9118fe0264025ccff08f6166434f8a3f044e044417381070eae08e413283c117d22ec45eb8c37180a030c0ba402f82be01ac065819c800b32fc020801f09921f043378615194a00143b2853d1ad6141c01781ff071d00d6020801f099218bc00c80350ce218841cc80b90492001201acc83197e14b437d801f099219241eb810d00320c5c1bb800707a60104317804b0d1a37e412c82b7042a29340e18db501f1001e264862f00ee2a0c08e810d0316061c003864919060ebc1eb8027056e0202003ca83023e062c086811d00ee32fc020801f099218bc03080350c9a161c02a8a7d000e169c182820b010101561bb801f1506062c0c38061006a015402d839900ea02f45a7407580ee2a0c08e810d0b0e193408f818b003e132431785a7060a082c1524055837601fa01ac0611506061c0c5811d197e007c5df807700820ddc2d18075011601e40448a7d017614446198bcf177630445f98c25185201540d382b50069022603a807900c22a0c0c38cbf003e2efc02080a9011101e634380611506061c0c5810d0a5a010400f8377100612c403c8cf108021994361829c8153010403b807501160184101408b8452173a044c5a3021609d203cc0dd03a501d603080410f5e2a0c08680771c0e0fdc078820880c332fc00f827f1506062c1738377054e32fc00f827f1506062c173811f021a01dc1bb8ac1008a1a8c20f8041003e0c1414c80ad046e33ba025c3770cca01043698e14808b350c15540418082320a00dc01d00360962020c60907fa27d200fc045003e010420e821f03de1e940e34041803e012c03c804519061944264862f083a0db200fccbf008a01e40258651099218bc030801f00821a741aa40418ce20d0c0b68309000d007e030804500f201d40258651099218bc00f82710116007c022807500f2018413880890a5a19440258045197e007c138804106ee035c34b80d506190106030804500f201d40258651099218bc020808b86da022628880888083007c2968cbf008a012c3288377099218bc343820f0a1e28a467a8191061a09a40208a770d39010642983e701e60b1200fc04500f213242968b270c5e19440258cbf0082325c030836d0fda007c6a740418082001a044cb5b04de065a030c045045a012c030808b003602a402580610c5e194404483770cca022c1288139067614ac1f083ad00ea1fc4349408b80c20ddc04486650a56012c65f85771be60c8c2b680d70d2d018633984c9083e10840fd8cbf06ee022c3d280130f8e01840cb408b899201143398b2700f2103c69b866f194a022c54a84c9008a19cc593861d009619440cc821f0679022e26486710a9a0bfc16382cd0801011665f80450c12022603c89f4808b14b4264829706ee022400b804505510226071808906ee1ee4086802681130224025808b0fda038c2c487d681c7012c045865101ab18bc34e408b81120ddc06a80e30992022a071c3770f7201e402584c90c020f5c2988497130e103c05486710cde00bc69b845505460b3454a81cb05fd02a60e487ec81130ddc3dc807900961944264862f0272320c02680d501120f6c2078027042a2932044c66f194a0222045c67303f502260038d850009020610a85dc80f31b3c004807506ee13241178079081212ec04086d303ee01140ec408180ea14ac07589fc80f30ddc11787b9009600243f68583099206fc118811880eb07a403a840307ee0ff403c86710cde0c5454b8b39000a0ca41cd407980ea07a4025837709921fb40df858f0f72090a03ac01900961944264862f0a5a01d409b8e0f01520d3419b86710422)))) (q (q (ReplayFast.packedGroup 6 0x360068c77104e000a02cc05901f1035629b83830475032e1fe831e818b03ec061c02b00b20a5a05dc43901e102d625180f0813710c40784081886a03c203fc42f01e101f621980f080f3128407840618a120a7a027c295009d016e147804e80b3147c027405589a2013a025c66f009d011651480b48087155c0bf8554807704d40784039818a0002014c40b1845000e00188b0801b000c52f4009827a000e001800d0052002403f804301ae26c400088a9020a25fa019c33514b100ae265804e801b00a4111800c805327d4075888e8013003402880090d9e27d2004c02d0019000e004802b00961dc466c8003001a035c014402d80a2223a015c009000600aa004c8a900070034001807f0102042402085d9005a002432d876f18be1c44420803312c6277c4fc85fd123d00ce42a80dd127100b6001800d00fe01041ab80690c1d000e1b782e701ae012c1a187710e32000c372802d04360a1c1518327051233f417c837906ca00cc071402d80061b94016804b0ee23364006801f01ae030c0198daf11a2049c0a94033805a003400f896d024e2602001c02d001a007c02180d70066086c00187cd0f5a338440040038686003400f80d716ae000a019c34306de0b9c06b83450006185431082a306820cca016c343001a1b3c03c840c801b00340758032801b04cc01980eb017600cc1438377008a012c3b88cd90e3200b404d80fb007602343ba8055039e07ac030800d007225b201dc0bb008a012c3b8837d007601f402c8ca913bd01664fc8045005a00ec05d809b01f601641a4806902ce294409284db00fa010c17e89de80b3011401d807d005a012c3bc8463039e016201dc02d008a012c3bc84630076073c030805993be27ac38489f8807702ec022802d01e200ec04d80fb00961ddc1e6876f0692010c0b880590196016c31a89f8819703c40a0843a80b7258c143810101fa0fac26d87e506c60804008403b80961dc466c82871b5e258a016c04500961dc466c8033050e07b4016830f01f61dd44fa402d808a0d24025877119b2016c021831d00660a1c32a836b0b9e16741288c03040a091c3768389043a00b401d8ba118460dcc205405b83da051c143842d00d2041c5f88ba101f61b7418782f70d5a00b40ef404580b6011401980d7036a0ab410d80d4817700cc0758a16806708d4065804b0ee200cc10d8cd9050e36bc43f4033916618d4454804b0eee106455f80bb04aa15ec3128033021622bc2a182410b49042e0d88286806722a401981c1157e109a05dc89511522afc45980bb01ae0fa4352810b009d032e454802b8056086c06b80ca817722cc11a88a9050e02ec015821b19c221fa05dc87f021a0d0c45982350ee61dc414385290e3233641b881f301761bca086c8b3110a21fc1bf81b2805700cc015409b8bfe0a1a040c081013500a643f80290001042e025876f18be000445188af03622e44571839f1135030606080f08213014403f410783da1bfa07cc28b009d03d628a804e81930c740f0860480fb1e3c030c1eb00b607b403081cf03d60032030c1cf197e07ac3d3806100961dec23e877908c61dc438c8cd900860c742b28a4108fe03d447487ff136617fc1d583a701f6032415981b700fa1c841c88daf043627e40b788ac81eb073c025877908c6010c5208531026e194438d87b1009d018602189971436254c165400d9352003452a4009801201844fa40559b5e061410d80548017002c70c40ed801603b2031c00b00c502ce00580b281cf002c63040d1801633da067c00b0ad5031e0058680818b1bd40f3405183ca014439c804e80a314ac1fc8d570a1222a41a88051004a0cfa04dc22f0055025e05b848b16a501fe02280eb111e0114015821b01ae008c065402b808a044403f81e3005637d4112407f808a04442978023046a035c32e877100b60dc400088b310fe06c40f58dc9062501ce290804e80e3002c593817a808b016c4548073012e0dbc173807f011a06d420a87c7008a086c116809b1c222944046836f019e031424e86cd19fe05f41ec8d0300e10316666877908c618d40a88b7b0aca013c29b81cf018e00144b6409b9612250a03fc9f9046a025c25880f1012e0b9c0a0807f13d6026c2f68c1281372a844ef8005026501fe1d0814703d60d5c03f8bef181a0de40628a7318ca06ac2ed81db071a0b7a04bc23514c2018429481f30d22025c07d8a0305ce0f2c1bc82b914e614c425a8574812f08d45308073042e25fa030c00b03e61a441b7806118d6023456b8d071b162db41544073819e239a013c0c5004d013e522889f0046279a005c00b009e03e40398b45171611142fd8b7e80e72d5413d804e801701cc5aa804f013603e433e810706ae0d2413182a302c605740a3809715f62d145648b2100162d943bf8dd4813709bc027407380e6025e04b8b55009e0594137888101f219f415580f4812f2d5411a804f04f62e2a039c04f0cf619f4317863101cd013e0278b7f0bf20422027c0f9168a01cc02785f1012e2e32027c0730b66013c0854073821e013c587862d0c562e2c2e7859d0b5a16a407c8b45171a2c840ee809b0dda2a9c1e880d1103e2dd40398b6e821703e4140410981f22d12027c109009e0432084c109046a042a084c109021f110c5c5410996aa09c4078810f02122a2a087cb6f01e2) (q (ReplayFast.packedGroup 6 0x1e4075805e80a7046c440815f00a501e6012810f0242046c0758113032e043c090811b0282044c2f182ba80df01bc14b80cd0312027a035c07b004901a603a872700bb1d54024cb7d0bf21b7a014c92701fe22d2012c0250152032c01280a9015500960128c27014e31dc01481350cee00946138139014e122c397806a8067046c2b94029804a309c0538dd0804b02b40148025027200cc42a8025035601e2019cc190052032a012c02500ee029c2d18c2d0bde30ba012c029093a00940538bf108521e1424c82b9185615c4341855d014100a605380a9005202b42148499006500a6056816d0006017401480490a7100a609b8025005234ea02ec025005205ac05680a9026e19e40b680c104f209cc0b2805c805302a405382310006035c01489b91b5a0302014c0030152029c11880ad026e19dc24e80251b46092c01f887b07be146423989f4804b02b4053806900ee00940588029016a04dc0d886770282022c06980d9017e14640268d5c81b303042458c2681a701a401280b1016a06c4045802900ee02b4258840b184e0306611809b1741022e133815d011502d601282b9015702b40ba8c18808b04540a0402980d201dc0538096804b00940348077005207b45674029805200940a3806900ee029c613804502b209cc1338c0318022f340fe842909e204c40604029804a01a403b80ad014e04dc0a88679159e309c02280d302ba09e4139826706621e846c9402580d201dc05380fd000604e409a8acf02ce309c01282310052099c022cba10136154c6114029822601a403b808b008a005c014408b83160cc2014c06900ee02b406c815d008a09f45d08155013600a2012c06900ee03f409c8acf184e04d433c86770226029c05584f1004a094c045809382ee063a012c0250849022e06e808b1832024c03c80948117300c60c8be1185e2f3446982bd035e0394240808b016a067207ec06900ee029c21440dd8eca0372049c1b9030e054c0a54069814e04b403480ab015a00ce0198c2e80d305b4053812d036a03f40348127012636a46e3848b19ce0aba093cdd1007501a603481b5014e049c33b80ad017e27d207ec8a9015b01c407e8617037606d405380ad03a103060658c18815b1d2444740a598ee030200cc0190332248a051c07901410086299853b014100760c980c6802f029405180250042007400b8425193a00f412685e309a9024e056809281cf14b40fd84970c4e13ec07341bf819605d461a41bd892e03262968003085616543d9401980320322022c0190089024600c809082270064514400982260022047c019011d06ee3058008813f027c00441b780322f2a02fc01900bd05ae0b58008836b366c00440ab803202aa04ac0190129014e00c805283670064342406f80de00220d8c3f1001106ae1d48008834f006444241a38032263a0cec0190479066e00c82a0833300640f04197803231f20c7c01914f5062e00c8ce8830b23ac004417f843200220becc63001105ee0ea800882eb00643014171803220720b7c01904b505b65c3800882cf00646fc41659b7200220b1c0190ac1057600c84c682a700646d5415198e200220a2cd9d0011050600c8cf4827b3254004413b9596002209cca9b001104de3e18008826b2024004413386320022096c2dd0011049e640800882430a6c004411d8cc6002208dc68d001104663308008822f197c00441118c920022087c6470011043600c89b082170064488410980322672083c019132d041600c88348203006448740fd839a002207cc019101903de00c891481e328c429a8a2481df008c42240eb86ba0022074c9251236008c43840d98032036402240dd80321ac2065c0190731024e00483a90032002416b8c7b00d2173430b844f034636a41eb80b1014a081c177860b19fe024c2098144817300644d740ad80d219b2054c9e90011029e59d80088037000c1a9801a81432954452802313e1025e2968003195a1eda033c009192a173405284af00cd0216004868d01d101fe34585eb0ac501f603c81c480f70d2c00440778b9a0022038c5c9001100be017800080d72d64258406580ca020403f8baa80cb2ebc03e8c428033006400440418082213c42c40418a76010202cc07300b5010e2968da517c60a5a020c535109500f62e18008803f00242e685c3084d006e0d6801580560162007c1ad0109001604b84b080070024001826106ba000c37d86770466318c2e180148007003c0208c831c26132429581f5051a35e40018649197e010400780190036141c29e8b71014e02b405080af000a340c177806b0aa634dc038824d0b860a0200dc28d003e132429581f50c9232fc020800f092e261c00d85c3053619c40028d03039201c41268cc1031e178a00fc0030c92010434683bd02422b8200dc07700f6007a00aca4b0e1e003c32480030029003e00788c30432192400184c9003603dc370401b8b9208ca007c8c31c0e0864324801902362a5c2dd8581083e19c433c868d046620bc2c982c100ca006c45f4003801e10dc001401f814e010a001c01f0005003e00f88a8801b16cc63b800d0c8e0ef4065800d01ba03ac2d98c770c8e003c1de87a51b8e10f407780b9062e001401e83810ce202a413540eb8992371a071cb4b09d1003e63a800e81bb16cc0068c770c8e0ef41ff84050961) (ReplayFast.packedGroup 6 0x36002806b01ed002e02a817d0cee0022002c003000a041c17984e307d2069c09d810c800b32ec66c87270e0e317c0d48003000a002c65d8cd90e4e1c342318a09028a0124508400b800632ec3838711025601b437e896a800f32ec66c87270e0e1c4462f86fd03022a7457583830252121c15f83a5004e0e9a002ccbb0e1a110466c87270e0e317c48e800519761c1c62f870d08c611043c882f309c6137c25e83e90e22051c18e8111028a048433b8007001214c44b88a550276228a004c11105c6013a003c1110dfa2a7409281a0800b06a44f28a3100462272001c06b000e156c00780090006001409981bc8007002400380cb000601dc0064003801614b400280070006066c299804b002e030a005c009000e032c001800b028e010c00a8b6300262ae200ac00900a20062005c0cb001630e2006c00d16c5004e2968005089a112465b8120801300140048121021e025a004c009000e156c00980cb0006006c09f801516c5005e063818d01e9004e004801b00c2001c001819b0a66156c09f8bfb00262f1c5c480590a5a035c5d9814f02e205a42f380af0165004e001802500c22f645d9814d0015002602c852d000e156c065800303f6187c313802b00c204fc004819b0a662ecc622809b00c6312a004c06316c5001e003819d0a4a005c0048012802f001c0ce8525000a007c003819d000a005c09081850c3200743a74017800e01c40ba400b811605c2003c017000e002c04b40078042001c29280088043004c003c003000e289a00bc003000e014400b802100262772010c52d000a007e001802d03f61864266801f0241005e0658020800f032c00380170043110c0064017800e032c00a800d800a14b4090861903f6003461d401580060164296801503f6187c3138062802b000c6e34009806600140018dc70d8a0022003c007002a002c2928005037a15ba00ac007001f002c007802d012d003e296800b048a01140644007850e004c0658307000e003c050853b1871003e00980f5018605cc07d800e802700146b74007800604fc2988307014218fc344878719b203140034005800a01440bf89f4801f2d8c01c400581160014009888100de000c33b805b012e02dc03d822b007e384c6b580171a9d0016045803b00f60014007800300d6010c338811b009a06b401082fb002a0d4c07340158236000c00a80411895008602986770ce2016c08d804d0006292425f8e1303f6039c0158065004203c2007c00500d600ec03d80030116010c029805b02360a340078d1f003616bc15c805f10ba2ae40ce819b0a662ecc0408c4a80bf12fc5918041012a30fa007c6770236003a002c0030cee046c002403b8006016c08d803b09620a34052405380b6046c001800b0116017c029803a80f7016c2db407985e61e1c3c4878d19b2129423e830b1aee1bf2016c08b005a0fbc001800b085610fc0c28140805b0fbc001800b005a10ac63b866b02f60502012c157004901be131802480c309ec012405b823a009202cc1190049013608b8024808f09dc012403184e20092016c16100490076005815f003a100c1fb802d009601842d180311a9a206a016c0250006061c00e84030326057c0b0852d001600b4023803b032a060c00680de808f009408e80c6805b00942968003001603d40b180c7023a00ea00ec0250006002c0af801d0076047401684590326199200ec025005a057c27281610a5a11ac0068163030e016406f84e9023a0072016c02502be13940b0852d165e064c0c3805b005a065407180cf012100b6001815f001600ec0168265004900b6012852d0006002c0af803b023a064c5978031018d002e01e802501d6043c090811b02ce0504089802d0cee0134023800b052e027c26680870112340a005c10f0242046c02681910282059c02380d7022600b433c86710bc6002c037404d804a00b406b810f0242046c0898679009a064463482990f560aa2037c025021e03442d886a304ba0aaa026c10f0242046c0b3806b0126044c0a0802d01ba01ec026806f010620e433c8677033e021c04e8079011309346e54079821e048408d8113028200b403580dd012601ec026806f010620e433b8679033e021c0b3809d004a043c2f182990b62097412b400b821e04840358671001501be0128827021e048408d826f045a18dc0df82fb0112028c428838b123d013608d81130cf219dc338810f011a1b3467f83d9009a023c0cf8415080206e42898e1b01d9013606b811b02ce19c4026807900de293203dc10f0242046c0b38141022600b433c86770ce2017c0db80db00a2023441c819f01ae31a457b807905322932037c671021e01bc0914079804a043c13486a3080201be70d80d0805b009403d807900de047c016406f821e048408d80790116000c0a086790cee01bc3cf8051084500b60878121023601e40458003028219c4059802d00f301ac03c808b014e10740548811112e041c43880d5112102a603c808b00d6107406b80a7039e02a405588191016236c40940ab815602b4439810310c902b646d803510d102ae43b889d0e3e21b2054c10f0242046c03c808b00d6024c20e80a701ba073c37580a917a60424095876301ed024e08d86790cee024a054c08b01f1029e0878121023601e44468add1141022e075802480f3009408781210236))) (q (q (ReplayFast.packedGroup 4 0x1104563891d09be1e442988109097a0022007c00d14c1002e1ee800b19790036038800480170e0c2e983210fc6015c0fe87870f12336425284e719761bf401b80e1043a004437181a5025d00160458005102a002c00280ee80172174002c0d700d6000c002800101fe287c001800f0002001407f8107001600340a4814f002601e457586fd0132129439b8729074a17c42f980ba801b000c002800101fe041c007800b001a05141ee83a70e521294042800301fe041c014873d01790036001807d005d002e001800f028e000400280ff020e00540178cc303ae1c9439583dd18be118c6d8807f0a6214d4005800d017a209c44840158006003c000800501fe041c08d8145027a019c00a82f300f229e405e852901e50056001811b020e051c3dd80290a52174c1ee8143039e05240198bd303fe2f72007c0030002001407f816e800b0014143400d8006041c49280d514090016006800500d6042a006c00d000a01ac43a400d801a003c0bc802312fd003e00a800f100e2592007c00f13c50056002806b0027000c494400f828a003c002806b1275003e002800300d6003c393807501d1003e001806b01d201d402e400d800600140078145001a01ac49580691279003e0018005001e01ac495400f800a003c03588071205003e002806b1261) (ReplayFast.packedGroup 2 0x16cc006806b0116000408281b3001500260048011000600344eb4011801a002400785d30002068c006806b00ea056c48f4009800600c4023800d0012105444940098002003c2e9800d001201ac03a878719be2bac47e4009800600340358107020203fc646824f00e6000c08380ff00d6022c383870d18be)) (q (ReplayFast.packedGroup 1 0x1fdc42d893f01fe00d41278006801f002452e400380062852003cad1000d002e00480b9000b00f40024009800a0034035808b0012208c004800f0ba6) (ReplayFast.packedGroup 0 0x6b800d000a0024001806b011600040058009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25056 : (runProg 6 (evenMask 217) (s25056,get4 s25056 0) p25056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s25056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4692 u50 50) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z821 1),Z5753,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1754,(R (R (R Z7527 u28 28) u44 44) u108 108),Z1754,Z1754⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z5234 u22 22) u93 93) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1019 84),Z6008,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u7 Z1987 7),(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨Z460,(R Z5429 u93 93),Z460,Z460⟩,⟨(R u121 Z1276 121),Z6344,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u99 Z2233 99),Z3546⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5576 u50 50) u93 93) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1558,(R (R Z6676 u44 44) u108 108),Z1558,Z1558⟩,(R u121 Z2535 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z5790 u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1808 99),(R Z7743 u28 28),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5292 u22 22) u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z6068,Z1114,Z1114⟩,(R u56 Z2047 56),Z3333⟩,⟨⟨Z486,(R (R (R Z5460 u38 38) u53 53) u117 117),Z486,Z486⟩,⟨(R Z1363 u28 28),(R (R Z6434 u44 44) u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2382 126),Z3610⟩,⟨⟨(R u78 Z704 78),Z5625,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1606,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1606,Z1606⟩,(R Z2634 u35 35),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4853 u38 38) u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5822 u127 127),Z917,Z917⟩,⟨(R u99 Z1848 99),(R (R Z7808 u44 44) u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z340 7),(R Z5357 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z6196 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2089 57),Z3386⟩,⟨⟨(R Z543 u67 67),(R (R (R Z5495 u50 50) u53 53) u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1423,Z6512,Z1423,Z1423⟩,Z2418,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5666 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1651,Z1651⟩,Z2700,Z4364⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4894 u53 53) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1003 84),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1919,Z3106⟩,⟨⟨(R u1 Z389 1),(R (R Z5399 u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R (R Z6280 u44 44) u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2160 u44 44) u58 58),Z3472⟩,⟨⟨Z584,(R (R Z5535 u38 38) u93 93),Z584,Z584⟩,⟨Z1461,Z6580,Z1461,Z1461⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3789⟩,⟨⟨Z783,(R Z5720 u38 38),Z783,Z783⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4492 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z5760 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R (R Z7648 u28 28) u44 44) u108 108),Z1758,Z1758⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1023,Z6020,Z1023,Z1023⟩,(R u71 Z2007 71),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z470,Z5434,Z470,Z470⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6364 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2295,Z3564⟩,⟨⟨(R u78 Z680 78),(R Z5587 u38 38),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1564,(R (R Z6692 u44 44) u108 108),Z1564,Z1564⟩,(R u121 Z2548 121),Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4813 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5800,Z899,Z899⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z7761 u28 28),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),Z6092,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2061,Z3341⟩,⟨⟨Z499,(R (R Z5469 u53 53) u117 117),Z499,Z499⟩,⟨Z1373,Z6448,Z1373,Z1373⟩,(R u126 (R u78 Z2390 78) 126),Z3616⟩,⟨⟨(R u7 Z713 7),(R Z5632 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z6859 u44 44) u108 108),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u99 Z2645 99),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z5831 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,(R (R Z7838 u44 44) u108 108),Z1857,Z1857⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z344 7),(R Z5376 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R Z6218 u44 44) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2112 121),Z3425⟩,⟨⟨Z547,(R Z5508 u127 127),Z547,Z547⟩,⟨(R u84 Z1428 84),Z6524,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2428,Z3722⟩,⟨⟨(R u71 Z749 71),(R Z5693 u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1655,(R (R Z7198 u44 44) u108 108),Z1655,Z1655⟩,(R u84 Z2707 84),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5199 u22 22),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1007 84),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z1923 u117 117),(R Z3120 u108 108)⟩,⟨⟨(R u65 Z418 65),(R (R Z5407 u50 50) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),Z6296,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2185 u108 108),Z3495⟩,⟨⟨(R Z594 u108 108),(R (R Z5545 u50 50) u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6592,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2490,Z3833⟩,⟨⟨Z794,(R (R Z5731 u38 38) u127 127),Z794,Z794⟩,⟨Z1712,Z7391,Z1712,Z1712⟩,(R u56 (R u54 Z2879 54) 56),(R Z4548 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4774 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5770 u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z7695 u28 28),Z1762,Z1762⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z303 7),(R Z5268 u22 22),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1049 u53 53),Z6036,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3306 126)⟩,⟨⟨(R u78 Z477 78),(R (R Z5439 u53 53) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1317,Z6392,Z1317,Z1317⟩,Z2334,Z3572⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1579,Z6704,Z1579,Z1579⟩,Z2602,Z4044⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4825 u93 93) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R (R Z5806 u50 50) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,(R Z7767 u28 28),Z1831,Z1831⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z6148,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2077 u120 120),Z3357⟩,⟨⟨Z518,(R Z5480 u127 127),Z518,Z518⟩,⟨Z1388,Z6472,Z1388,Z1388⟩,Z2401,Z3635⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,Z6877,Z1635,Z1635⟩,Z2661,(R (R Z4299 u53 53) u117 117)⟩⟩,⟨⟨⟨Z87,Z4876,Z87,Z87⟩,⟨(R u84 Z952 84),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R Z7849 u44 44) u108 108),Z1871,Z1871⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z364 71),(R Z5384 u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z6236,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2121 121),Z3441⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5513 u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1433,(R Z6548 u28 28),Z1433,Z1433⟩,(R Z2448 u127 127),Z3756⟩,⟨⟨Z768,(R (R Z5698 u53 53) u117 117),Z768,Z768⟩,⟨Z1659,(R Z7256 u28 28),Z1659,Z1659⟩,Z2825,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5212 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1011 84),Z5968,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z1963,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z427 65),(R Z5418 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z6312 u28 28),Z1235,Z1235⟩,Z2189,Z3503⟩,⟨⟨(R Z598 u108 108),(R Z5559 u93 93),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6628,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2502 u108 108),Z3859⟩,⟨⟨(R u78 Z799 78),(R (R Z5737 u38 38) u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1741,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1741,Z1741⟩,(R u56 Z2885 56),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4783 u22 22) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5777 u50 50),Z859,Z859⟩,⟨(R u99 Z1796 99),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),(R Z5280 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6052,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u99 (R u71 Z2022 71) 99),Z3321⟩,⟨⟨Z481,(R (R Z5450 u53 53) u117 117),Z481,Z481⟩,⟨Z1339,(R Z6412 u28 28),Z1339,Z1339⟩,Z2345,Z3591⟩,⟨⟨(R u78 Z700 78),(R Z5616 u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6760 u44 44) u108 108),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R Z2611 u118 118),(R (R Z4200 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4837 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z5816 u127 127),Z908,Z908⟩,⟨(R (R Z1843 u35 35) u44 44),(R (R Z7791 u44 44) u108 108),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5334 u50 50) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6180,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2081 u120 120),Z3378⟩,⟨⟨Z535,(R Z5488 u50 50),Z535,Z535⟩,⟨Z1392,Z6488,Z1392,Z1392⟩,Z2409,Z3663⟩,⟨⟨(R u71 Z733 71),(R Z5652 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1640,Z1640⟩,(R u56 Z2683 56),(R Z4328 u38 38)⟩⟩,⟨⟨⟨Z141,(R Z4888 u127 127),Z141,Z141⟩,⟨(R u84 Z999 84),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1897 u53 53),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z5391 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z6252,Z1182,Z1182⟩,(R u121 Z2128 121),Z3447⟩,⟨⟨Z577,(R Z5519 u93 93),Z577,Z577⟩,⟨(R u84 Z1438 84),(R Z6560 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2453 u127 127),Z3762⟩,⟨⟨Z778,(R Z5712 u38 38),Z778,Z778⟩,⟨(R u65 Z1692 65),(R (R Z7287 u44 44) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2833 56),Z4437⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1015 84),Z5984,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R Z1976 u118 118),(R u126 Z3203 126)⟩,⟨⟨Z436,(R Z5423 u93 93),Z436,Z436⟩,⟨(R u57 Z1248 57),Z6332,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2214 u35 35) u44 44),Z3521⟩,⟨⟨(R Z620 u14 14),(R (R Z5566 u50 50) u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1553,Z6664,Z1553,Z1553⟩,(R Z2506 u108 108),Z3863⟩,⟨⟨Z809,(R (R (R Z5742 u38 38) u50 50) u127 127),Z809,Z809⟩,⟨Z1749,(R (R Z7479 u44 44) u108 108),Z1749,Z1749⟩,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4677 u50 50) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4696 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5754,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R (R (R Z7593 u28 28) u44 44) u108 108),Z1755,Z1755⟩,(R u57 Z2945 57)⟩,⟨⟨(R u78 Z287 78),(R Z5235 u22 22),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1020 84),Z6012,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u7 Z1992 7),Z3231⟩,⟨⟨(R Z461 u14 14),(R (R Z5430 u93 93) u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1277 121),Z6348,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2234,Z3547⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5577 u53 53) u93 93) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1560,Z6680,Z1560,Z1560⟩,(R u121 Z2541 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4807 u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z5794,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),Z6080,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2048,Z3335⟩,⟨⟨Z490,(R (R Z5463 u38 38) u127 127),Z490,Z490⟩,⟨(R Z1364 u28 28),(R (R Z6436 u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 (R u78 Z2384 78) 126),Z3611⟩,⟨⟨Z705,(R Z5626 u50 50),Z705,Z705⟩,⟨Z1614,(R Z6846 u28 28),Z1614,Z1614⟩,Z2635,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4854 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R Z5823 u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1850 99),Z7809,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5359 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z6200,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2091 57),Z3388⟩,⟨⟨(R Z544 u67 67),(R (R Z5498 u50 50) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u84 Z1425 84),Z6516,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2423,Z3715⟩,⟨⟨(R u71 Z745 71),(R Z5674 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,(R Z7136 u28 28),Z1652,Z1652⟩,(R u84 Z2701 84),(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1004 84),(R (R Z5862 u50 50) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z1920 u117 117),Z3115⟩,⟨⟨(R u1 Z392 1),(R Z5402 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z6284,Z1210,Z1210⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3488⟩,⟨⟨Z586,(R (R (R Z5536 u38 38) u50 50) u93 93),Z586,Z586⟩,⟨Z1464,Z6584,Z1464,Z1464⟩,(R (R Z2478 u46 46) u64 64),Z3823⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z7359 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4524 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4769 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5761,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R Z7650 u28 28),Z1759,Z1759⟩,(R u121 Z2949 121)⟩,⟨⟨Z292,(R (R Z5260 u22 22) u38 38),Z292,Z292⟩,⟨(R Z1044 u22 22),Z6022,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u99 (R u71 Z2010 71) 99),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z472 78),Z5435,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6368,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2310,Z3566⟩,⟨⟨(R u78 Z683 78),(R Z5592 u50 50),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,(R (R Z6694 u44 44) u108 108),Z1566,Z1566⟩,(R Z2556 u117 117),Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4820 u50 50) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R Z5802 u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z5301 u22 22) u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),Z6100,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2067,Z3351⟩,⟨⟨Z503,(R Z5472 u127 127),Z503,Z503⟩,⟨Z1379,Z6452,Z1379,Z1379⟩,(R u126 Z2391 126),Z3618⟩,⟨⟨(R u7 Z714 7),(R (R Z5634 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6860,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u99 Z2647 99),(R Z4272 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4869,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1860,(R (R Z7843 u44 44) u108 108),Z1860,Z1860⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5378 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R (R Z6220 u44 44) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2115 121),Z3427⟩,⟨⟨Z548,(R (R Z5510 u38 38) u93 93),Z548,Z548⟩,⟨(R u84 Z1429 84),Z6528,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2432,Z3735⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1656,Z7235,Z1656,Z1656⟩,(R u84 Z2708 84),(R (R Z4399 u50 50) u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z5204 u22 22) u53 53) u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1008 84),Z5956,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1951,(R Z3121 u108 108)⟩,⟨⟨(R u65 Z421 65),(R (R Z5408 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z6300,Z1222,Z1222⟩,(R Z2186 u108 108),Z3498⟩,⟨⟨(R Z595 u108 108),(R (R Z5550 u93 93) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6596,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2495,Z3835⟩,⟨⟨(R u78 Z796 78),(R (R Z5732 u38 38) u50 50),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1714,(R (R Z7393 u44 44) u108 108),Z1714,Z1714⟩,(R u56 (R u54 Z2881 54) 56),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4775 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5773 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R (R Z7723 u44 44) u108 108),Z1763,Z1763⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z5271 u22 22) u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u117 117),Z6040,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u71 Z2018 71),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u78 Z478 78),Z5441,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,Z6400,Z1328,Z1328⟩,Z2339,Z3575⟩,⟨⟨(R u78 Z690 78),(R (R Z5607 u38 38) u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1584,Z6708,Z1584,Z1584⟩,(R Z2607 u118 118),(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R (R Z5807 u53 53) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,(R Z7768 u28 28),Z1834,Z1834⟩,Z3018⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1137 7),Z6160,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2078,Z3372⟩,⟨⟨Z519,Z5481,Z519,Z519⟩,⟨Z1389,Z6476,Z1389,Z1389⟩,Z2402,Z3653⟩,⟨⟨(R u7 Z722 7),(R (R Z5642 u50 50) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R (R Z6878 u44 44) u108 108),Z1637,Z1637⟩,Z2666,(R (R Z4300 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4879 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u67 67),(R Z5841 u50 50),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1893 u38 38),(R (R Z7851 u44 44) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z365 71),(R (R Z5386 u53 53) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z6240,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2123 121),Z3443⟩,⟨⟨Z573,(R Z5514 u93 93),Z573,Z573⟩,⟨(R u84 Z1434 84),(R Z6552 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2450 u127 127),Z3758⟩,⟨⟨Z775,(R (R Z5703 u53 53) u117 117),Z775,Z775⟩,⟨(R u1 Z1666 1),(R (R Z7261 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2830 56),(R (R (R Z4408 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5213 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1012 84),Z5972,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R Z1971 u118 118),(R u126 Z3198 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5420 u38 38) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z6316,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2210 u35 35) u44 44),Z3505⟩,⟨⟨Z599,(R (R Z5560 u50 50) u93 93),Z599,Z599⟩,⟨(R u126 Z1544 126),Z6656,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2503 u108 108),Z3860⟩,⟨⟨(R u78 Z800 78),(R (R Z5738 u38 38) u50 50),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1743,(R Z7451 u28 28),Z1743,Z1743⟩,(R u56 Z2888 56),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4795 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5778 u50 50) u127 127),Z864,Z864⟩,⟨(R u99 Z1797 99),(R Z7738 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z6056,Z1103,Z1103⟩,(R u71 Z2023 71),Z3322⟩,⟨⟨(R u78 Z483 78),(R Z5454 u38 38),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1340,Z6416,Z1340,Z1340⟩,Z2346,Z3593⟩,⟨⟨(R u78 Z701 78),(R Z5619 u50 50),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6789 u44 44) u108 108),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2612 u118 118),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4838 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R Z5817 u50 50),Z909,Z909⟩,⟨(R Z1844 u44 44),(R (R Z7792 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z6184,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2082 u120 120),Z3382⟩,⟨⟨Z538,(R (R Z5490 u53 53) u117 117),Z538,Z538⟩,⟨Z1393,Z6492,Z1393,Z1393⟩,Z2413,Z3707⟩,⟨⟨(R u71 Z736 71),(R Z5653 u38 38),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,(R Z6999 u28 28),Z1641,Z1641⟩,Z2694,Z4332⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4889 u50 50),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R Z5855 u50 50),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1898,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5393 u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1191 56),(R Z6256 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2145,Z3469⟩,⟨⟨Z578,(R (R Z5521 u38 38) u93 93),Z578,Z578⟩,⟨Z1439,(R Z6564 u28 28),Z1439,Z1439⟩,Z2454,Z3763⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5713 u38 38) u53 53) u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z7288 u44 44) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2834 56),(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5227 u22 22) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1016 84),Z5988,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1977,(R u126 Z3205 126)⟩,⟨⟨Z440,(R Z5424 u93 93),Z440,Z440⟩,⟨(R u121 Z1265 121),(R (R Z6334 u44 44) u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u99 Z2226 99),Z3522⟩,⟨⟨(R Z621 u14 14),(R (R Z5571 u93 93) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1554,Z6668,Z1554,Z1554⟩,Z2507,Z3864⟩,⟨⟨Z811,(R (R (R Z5743 u38 38) u53 53) u117 117),Z811,Z811⟩,⟨Z1750,(R (R Z7483 u44 44) u108 108),Z1750,Z1750⟩,(R u56 Z2897 56),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4716 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5755 u50 50),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,Z7626,Z1756,Z1756⟩,(R u57 Z2946 57)⟩,⟨⟨(R u78 Z288 78),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1021 84),(R (R Z6014 u44 44) u108 108),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u7 Z1993 7),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z467 78),(R Z5432 u38 38),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1282 u93 93),Z6356,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u99 Z2235 99),Z3548⟩,⟨⟨(R Z651 u93 93),(R (R (R (R Z5583 u53 53) u93 93) u117 117) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1562,Z6684,Z1562,Z1562⟩,(R u121 Z2542 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4809 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R Z5796 u50 50),Z895,Z895⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7746 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5297 u22 22) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),Z6084,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2057,Z3337⟩,⟨⟨Z493,(R Z5467 u50 50),Z493,Z493⟩,⟨Z1370,Z6440,Z1370,Z1370⟩,(R u126 Z2386 126),Z3614⟩,⟨⟨(R u7 Z707 7),(R (R Z5628 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6847 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2637 u35 35),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4855 u38 38) u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1851 99),(R (R Z7812 u44 44) u108 108),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5367 u38 38) u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z6212,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2095 57),Z3415⟩,⟨⟨(R Z545 u67 67),(R (R Z5499 u53 53) u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1426,(R (R Z6518 u44 44) u108 108),Z1426,Z1426⟩,Z2425,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5681 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1653,(R (R Z7141 u44 44) u108 108),Z1653,Z1653⟩,(R u84 Z2702 84),(R (R Z4380 u38 38) u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5193 u22 22),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1005 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R Z1921 u117 117),(R Z3118 u108 108)⟩,⟨⟨(R u1 Z398 1),(R Z5403 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z6288,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2171,Z3489⟩,⟨⟨Z589,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z589,Z589⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6586 u44 44) u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3829⟩,⟨⟨(R u78 Z787 78),(R (R Z5724 u38 38) u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1703 65),(R Z7360 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4529 u38 38) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4771 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5767 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R Z7692 u28 28),Z1760,Z1760⟩,(R u121 Z2950 121)⟩,⟨⟨(R u78 Z293 78),(R (R Z5261 u22 22) u38 38),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6024,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R u71 Z2012 71),(R u126 Z3302 126)⟩,⟨⟨(R u78 Z473 78),Z5436,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6380,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2316 u46 46) u61 61),Z3569⟩,⟨⟨(R u78 Z684 78),(R (R Z5594 u53 53) u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1574,(R (R Z6698 u44 44) u108 108),Z1574,Z1574⟩,Z2589,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4821 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5803 u50 50) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,(R (R (R Z7764 u28 28) u44 44) u108 108),Z1818,Z1818⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z6108,Z1129,Z1129⟩,Z2071,Z3352⟩,⟨⟨Z514,Z5476,Z514,Z514⟩,⟨Z1384,(R Z6456 u28 28),Z1384,Z1384⟩,(R u126 (R u78 Z2393 78) 126),Z3619⟩,⟨⟨(R u7 Z716 7),(R Z5637 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,(R (R Z6874 u44 44) u108 108),Z1633,Z1633⟩,(R u99 Z2649 99),(R Z4292 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4870 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z5837 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1863,(R (R Z7844 u44 44) u108 108),Z1863,Z1863⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z362 71),Z5382,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z6224,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2117 121),Z3428⟩,⟨⟨Z551,(R Z5511 u93 93),Z551,Z551⟩,⟨Z1430,Z6532,Z1430,Z1430⟩,Z2434,Z3754⟩,⟨⟨Z754,(R Z5696 u50 50),Z754,Z754⟩,⟨Z1657,(R (R (R Z7253 u28 28) u44 44) u108 108),Z1657,Z1657⟩,(R u84 Z2712 84),(R (R Z4400 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5207 u22 22) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1009 84),Z5960,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1954,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z422 65),(R (R Z5413 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z6304,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2187,Z3500⟩,⟨⟨(R Z596 u108 108),(R (R Z5553 u50 50) u93 93),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1539 126),Z6600,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2500,Z3854⟩,⟨⟨(R u78 Z797 78),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1735 u38 38) u50 50),Z7439,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u56 (R u54 Z2882 54) 56),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5774 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R (R Z7728 u44 44) u108 108),Z1764,Z1764⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6044,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u71 Z2019 71),Z3318⟩,⟨⟨(R u78 Z479 78),(R Z5442 u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1336,Z6404,Z1336,Z1336⟩,Z2342,Z3579⟩,⟨⟨(R u78 Z691 78),(R Z5611 u50 50),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1585,Z6712,Z1585,Z1585⟩,(R Z2608 u118 118),(R Z4192 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4832 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z5810 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,(R (R Z7787 u44 44) u108 108),Z1837,Z1837⟩,(R u57 Z3019 57)⟩,⟨⟨Z334,Z5322,Z334,Z334⟩,⟨(R u7 Z1139 7),Z6172,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2079 u120 120),Z3373⟩,⟨⟨Z522,(R (R Z5484 u53 53) u117 117),Z522,Z522⟩,⟨Z1390,(R (R Z6480 u44 44) u108 108),Z1390,Z1390⟩,Z2404,Z3656⟩,⟨⟨(R u7 Z723 7),(R (R Z5643 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R Z6879 u44 44) u108 108),Z1638,Z1638⟩,(R u56 Z2671 56),Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4882 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5842 u50 50) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z1894 u38 38) u53 53),Z3071⟩,⟨⟨(R u71 Z366 71),(R Z5389 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z6244,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2125 121),Z3445⟩,⟨⟨Z574,(R (R Z5515 u50 50) u93 93),Z574,Z574⟩,⟨(R u84 Z1435 84),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2451 u127 127),Z3759⟩,⟨⟨Z776,(R (R (R Z5704 u53 53) u117 117) u127 127),Z776,Z776⟩,⟨(R u1 Z1669 1),(R (R Z7283 u44 44) u108 108),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u56 Z2831 56),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),Z5976,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R Z1974 u118 118),(R u126 Z3199 126)⟩,⟨⟨(R u65 Z430 65),(R Z5421 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z6320,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2212 u44 44),Z3517⟩,⟨⟨Z615,(R (R (R Z5562 u53 53) u93 93) u117 117),Z615,Z615⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z6658 u44 44) u108 108),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2504,Z3861⟩,⟨⟨Z803,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z803,Z803⟩,⟨Z1744,(R Z7452 u28 28),Z1744,Z1744⟩,(R u56 (R u54 Z2890 54) 56),(R Z4672 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4799 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5779 u53 53) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1799 99),(R Z7739 u28 28),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5284 u22 22) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z6060,Z1105,Z1105⟩,Z2030,Z3325⟩,⟨⟨(R u78 Z484 78),(R Z5456 u38 38),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1341,Z6428,Z1341,Z1341⟩,(R u126 Z2377 126),Z3608⟩,⟨⟨(R u78 Z702 78),(R (R Z5621 u53 53) u117 117),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6840 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2613,(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4843 u50 50),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,(R (R Z5819 u53 53) u117 117),Z910,Z910⟩,⟨(R u99 Z1845 99),(R (R Z7793 u44 44) u108 108),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z338 7),(R Z5346 u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z6188,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3384⟩,⟨⟨(R Z540 u67 67),(R Z5493 u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1421,(R Z6496 u28 28),Z1421,Z1421⟩,Z2415,Z3708⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,(R (R Z7049 u44 44) u108 108),Z1642,Z1642⟩,Z2695,(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4890 u50 50) u53 53) u117 117),Z163,Z163⟩,⟨(R u84 Z1001 84),(R (R Z5856 u50 50) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1899,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z5396 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1202 56),Z6260,(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3470⟩,⟨⟨Z580,(R (R Z5526 u50 50) u93 93),Z580,Z580⟩,⟨(R u84 Z1440 84),(R Z6568 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2463,Z3773⟩,⟨⟨(R Z780 u14 14),(R Z5718 u38 38),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1695 65),(R (R Z7289 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2842,(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5228 u22 22) u93 93),Z247,Z247⟩,⟨(R u84 Z1017 84),(R Z5992 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u7 Z1981 7),(R u126 Z3206 126)⟩,⟨⟨Z450,(R (R Z5425 u50 50) u93 93),Z450,Z450⟩,⟨(R u121 Z1270 121),(R (R Z6336 u44 44) u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u99 Z2230 99),Z3524⟩,⟨⟨(R Z623 u14 14),(R (R Z5572 u50 50) u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1556,Z6672,Z1556,Z1556⟩,(R u57 Z2521 57),Z3866⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R (R Z7484 u44 44) u108 108),Z1752,Z1752⟩,(R (R u56 Z2903 56) u64 64),(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5757 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R Z7629 u44 44) u108 108),Z1757,Z1757⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z290 78),(R (R Z5252 u22 22) u50 50),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1022 84),(R (R Z6016 u44 44) u108 108),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u7 Z1997 7),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z469,Z5433,Z469,Z469⟩,⟨Z1288,Z6360,Z1288,Z1288⟩,(R Z2238 u108 108),Z3563⟩,⟨⟨(R u78 Z679 78),(R (R Z5586 u93 93) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1563,Z6688,Z1563,Z1563⟩,(R u121 Z2547 121),Z3882⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4812 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z897,(R (R Z5798 u53 53) u117 117),Z897,Z897⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z5298 u22 22) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R (R Z6086 u44 44) u108 108),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2058,Z3339⟩,⟨⟨Z497,Z5468,Z497,Z497⟩,⟨Z1372,Z6444,Z1372,Z1372⟩,(R u126 Z2388 126),Z3615⟩,⟨⟨(R u7 Z710 7),(R Z5631 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6852 u44 44) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u99 Z2642 99),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4864 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R (R Z5828 u53 53) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1854 99),(R (R Z7813 u44 44) u108 108),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z6216,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2099 57),Z3422⟩,⟨⟨Z546,(R (R (R Z5505 u53 53) u117 117) u127 127),Z546,Z546⟩,⟨Z1427,(R (R Z6520 u44 44) u108 108),Z1427,Z1427⟩,Z2427,Z3719⟩,⟨⟨(R u71 Z748 71),(R Z5687 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1654,(R (R Z7167 u44 44) u108 108),Z1654,Z1654⟩,Z2706,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5196 u22 22),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1006 84),(R Z5868 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z1922 u117 117),Z3119⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),Z6292,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2183 u108 108),Z3491⟩,⟨⟨Z593,(R (R (R Z5541 u38 38) u93 93) u127 127),Z593,Z593⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6588 u44 44) u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2489,Z3830⟩,⟨⟨(R u78 Z788 78),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1704 65),(R (R Z7388 u44 44) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4772 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5768 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R (R (R Z7693 u28 28) u44 44) u108 108),Z1761,Z1761⟩,(R u121 Z2951 121)⟩,⟨⟨Z296,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z296,Z296⟩,⟨(R (R Z1047 u22 22) u53 53),Z6028,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,(R u71 Z2013 71),(R u126 Z3303 126)⟩,⟨⟨Z476,(R Z5437 u50 50),Z476,Z476⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6386 u44 44) u108 108),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2318 u46 46) u61 61),Z3570⟩,⟨⟨(R u78 Z687 78),(R (R Z5602 u38 38) u50 50),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1578,(R (R Z6700 u44 44) u108 108),Z1578,Z1578⟩,Z2596,(R Z3984 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4822 u53 53) u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5805 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,(R (R (R Z7765 u28 28) u44 44) u108 108),Z1830,Z1830⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z6136,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2074,Z3353⟩,⟨⟨Z515,(R (R Z5477 u53 53) u117 117),Z515,Z515⟩,⟨Z1387,Z6460,Z1387,Z1387⟩,(R u126 (R u78 Z2394 78) 126),Z3620⟩,⟨⟨(R u7 Z719 7),(R Z5638 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,Z6875,Z1634,Z1634⟩,(R u99 Z2658 99),(R (R Z4297 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4875 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R Z5838 u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1870 u108 108),(R (R Z7845 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),Z5383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z6232,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2119 121),Z3437⟩,⟨⟨Z557,(R Z5512 u93 93),Z557,Z557⟩,⟨(R u84 Z1431 84),(R Z6536 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2438,Z3755⟩,⟨⟨Z758,(R (R Z5697 u50 50) u127 127),Z758,Z758⟩,⟨Z1658,(R Z7255 u28 28),Z1658,Z1658⟩,(R Z2713 u120 120),(R (R (R Z4405 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5210 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5964,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1957,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),Z6308,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2188 u108 108),Z3501⟩,⟨⟨(R Z597 u108 108),(R (R Z5558 u93 93) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1541 126),(R (R Z6614 u44 44) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2501 u108 108),Z3858⟩,⟨⟨(R u78 Z798 78),(R Z5736 u38 38),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1740,(R Z7448 u28 28),Z1740,Z1740⟩,(R u56 Z2884 56),(R (R Z4636 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4782 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1794 99),(R (R Z7729 u44 44) u108 108),(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z313 7),(R (R Z5276 u22 22) u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6048,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u99 (R u71 Z2021 71) 99),Z3320⟩,⟨⟨Z480,(R Z5443 u38 38),Z480,Z480⟩,⟨Z1337,Z6408,Z1337,Z1337⟩,Z2344,Z3589⟩,⟨⟨(R u78 Z699 78),(R (R Z5613 u53 53) u117 117),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1600 u93 93),(R (R Z6744 u44 44) u108 108),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2610,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4834 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R (R (R Z5813 u53 53) u117 117) u127 127),Z907,Z907⟩,⟨(R (R Z1839 u35 35) u44 44),Z7790,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z5323 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z6176,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2080 u120 120),Z3376⟩,⟨⟨Z529,(R Z5487 u127 127),Z529,Z529⟩,⟨Z1391,Z6484,Z1391,Z1391⟩,Z2407,Z3660⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5649 u53 53) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,(R (R Z6880 u44 44) u108 108),Z1639,Z1639⟩,(R u56 Z2672 56),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4883 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R Z5852 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z1895 u38 38) u53 53),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z5390,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1177,Z6248,Z1177,Z1177⟩,(R u121 Z2126 121),Z3446⟩,⟨⟨Z575,(R (R (R Z5517 u53 53) u93 93) u117 117),Z575,Z575⟩,⟨(R u84 Z1437 84),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2452 u127 127),Z3760⟩,⟨⟨Z777,(R (R Z5711 u38 38) u50 50),Z777,Z777⟩,⟨(R u99 (R u65 Z1689 65) 99),Z7286,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u56 Z2832 56),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5221 u22 22) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1014 84),Z5980,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R Z1975 u118 118),(R u126 Z3202 126)⟩,⟨⟨(R u65 Z431 65),(R Z5422 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z6328,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2213 u35 35) u44 44),Z3519⟩,⟨⟨Z618,(R (R Z5565 u93 93) u127 127),Z618,Z618⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z6660 u44 44) u108 108),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2505 u108 108),Z3862⟩,⟨⟨Z804,(R (R Z5741 u38 38) u50 50),Z804,Z804⟩,⟨Z1746,(R (R Z7457 u44 44) u108 108),Z1746,Z1746⟩,(R u56 (R u54 Z2891 54) 56),(R Z4673 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5785 u53 53) u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1805 99),(R Z7740 u28 28),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z6064 u28 28),Z1108,Z1108⟩,(R u56 Z2036 56),Z3326⟩,⟨⟨(R u78 Z485 78),(R (R Z5458 u38 38) u50 50),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1358,Z6432,Z1358,Z1358⟩,(R u126 Z2380 126),Z3609⟩,⟨⟨(R u78 Z703 78),(R Z5624 u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6843 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2620,(R Z4220 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4852 u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,Z5821,Z915,Z915⟩,⟨(R u99 Z1847 99),Z7794,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z5348 u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z6192,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2086 57),Z3385⟩,⟨⟨(R Z541 u67 67),(R Z5494 u50 50),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u84 Z1422 84),Z6500,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2417,Z3710⟩,⟨⟨(R u71 Z740 71),(R Z5661 u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R (R Z7078 u44 44) u108 108),Z1649,Z1649⟩,(R u84 Z2696 84),(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4893 u50 50) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1902,Z3104⟩,⟨⟨Z387,(R Z5397 u50 50),Z387,Z387⟩,⟨(R (R Z1203 u20 20) u22 22),Z6276,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3471⟩,⟨⟨Z583,(R (R Z5534 u38 38) u93 93),Z583,Z583⟩,⟨Z1443,Z6572,Z1443,Z1443⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3787⟩,⟨⟨(R Z782 u14 14),(R (R Z5719 u38 38) u50 50),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7292,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1018 84),Z5996,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u7 Z1986 7),(R u126 Z3209 126)⟩,⟨⟨Z456,(R (R (R Z5427 u53 53) u93 93) u117 117),Z456,Z456⟩,⟨(R u121 Z1271 121),Z6340,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u99 Z2232 99),Z3545⟩,⟨⟨Z625,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),Z625,Z625⟩,⟨Z1557,(R (R Z6674 u44 44) u108 108),Z1557,Z1557⟩,(R (R Z2530 u50 50) u53 53),Z3868⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R (R Z7485 u44 44) u108 108),Z1753,Z1753⟩,(R u57 Z2940 57),(R (R Z4689 u50 50) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25056 ok25056)
