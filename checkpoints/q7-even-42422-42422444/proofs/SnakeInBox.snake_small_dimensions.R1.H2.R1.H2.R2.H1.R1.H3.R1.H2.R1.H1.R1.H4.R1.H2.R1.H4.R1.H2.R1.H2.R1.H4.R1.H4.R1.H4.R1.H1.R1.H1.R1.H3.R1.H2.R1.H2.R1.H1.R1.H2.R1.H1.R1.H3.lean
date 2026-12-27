import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 7674728324857902694426) (lf 90117)) (node (lf 53330676293661) (lf 1117019160485757030) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 1144019866924679232) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 111055640723464) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1400971) (lf 3383707) (lf 792724798580326438) (lf 1400971)) (node (lf 12416589991) (lf 981901273039798296) (lf 12416589991) (lf 12416589991)) (node (lf 12175256455500754599946) (lf 8043744303011894837332) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657385142991847472) (lf 5534689831825006821388) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1812127763) (lf 1035913685262712860) (lf 8781695118660283990078) (lf 1812127763)) (node (lf 12953460881) (lf 8043744272225569259548) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 134702523580428) (lf 14430150867) (lf 14430150867)) (node (lf 69826438225983) (lf 7231799298206673846292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527668744) (lf 125357211574336) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136902151184565) (lf 12080185396) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853197) (lf 134703730999366) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 7231817313704694988822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1138823) (lf 3342673) (lf 882802288551657504) (lf 1138823)) (node (lf 11476967587) (lf 1008892084880637976) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 15302393920) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 855775192826560520) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 136348502523915) (lf 936839987327451174) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 125359358738456) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 9371954913417183887446) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 675616912067182604) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 1409159) (lf 8560226109981379395658) (lf 29139004497941)) (node (lf 1482805) (lf 126454307012636) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 1103503964563554326) (lf 14295916741) (lf 14295916741)) (node (lf 17249067233) (lf 81368558338068) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143888236565) (lf 139647037456456) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465551409306) (lf 8265123228703135580212) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364418639) (lf 792710503452475400) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 7674584207470803320854) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 999906875724562464) (lf 1409392645)) (node (lf 125905692565667) (lf 963869282075574296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 1144031961552699464) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 1071953475719790600) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433745) (lf 116557292929048) (lf 8191237171017337569328) (lf 1433745)) (node (lf 1433647) (lf 981879287236476956) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 15302656096) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 76970511826956) (lf 17114800375) (lf 17114800375))) (node (node (lf 810733704834072708) (lf 1008905281637974068) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 1409096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 1103496268921569316) (lf 14430134423) (lf 14430134423)) (node (lf 3482023) (lf 792714902975676436) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 981902375571374166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732417495893667069982) (lf 1026926280371077174) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202699612319) (lf 936830091722391560) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244331) (lf 855766397270605846) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3359091) (lf 8781442902787499622436) (lf 319495)) (node (lf 56628540203047) (lf 1035933474257109016) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 14228750420) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654017630414) (lf 936856480001851400) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 5435957261) (lf 94568469200907) (lf 122058139484230) (lf 5435957261)) (node (lf 12819226795) (lf 7896071240443822080028) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 134700106678280) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956299961) (lf 1071957875780075532) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84023517546408279848181766) (lf 981884780365135883) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 1867948) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103509463866605616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7674728321559367811092) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 1144034160575987723) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 117659958689846) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212113) (lf 1044917583901540360) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244351) (lf 8560289131788860375062) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 1044919782925189146) (lf 155659)) (node (lf 87045020344130017658339344) (lf 16643981323) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620096901296) (lf 8043744292016778559552) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003056068993060733092) (lf 130849265942536) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 101166210400294) (lf 9887580933094851559428)) (node (lf 15637815461) (lf 14227767320) (lf 15637815461) (lf 15637815461)) (node (lf 120410416439491) (lf 119860995244116) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1144000076319801372) (lf 7674755369545411149892) (lf 10403094675)) (node (lf 3557187619) (lf 8265123215508996046876) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 1103503963892465676) (lf 14698602707) (lf 14698602707)) (node (lf 141304358953199) (lf 8559964871516177481748) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10404368998033136959498) (lf 1116998269764829248) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819341483) (lf 13691682868) (lf 12819341483) (lf 12819341483)) (node (lf 15101304989) (lf 134706147213382) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 738672804677025814) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3473749) (lf 1044931877552914464) (lf 1204363)) (node (lf 12013854883) (lf 1116978477548142616) (lf 12013854883) (lf 12013854883)) (node (lf 46734143692867) (lf 9371981922920320254016) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726957799) (lf 999890383049900040) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385041) (lf 85771235328024) (lf 8560289140584953397286) (lf 385041)) (node (lf 97318390292621) (lf 126459138850840) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 136353804124246) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007253) (lf 7231799293808627335180) (lf 2007253) (lf 2007253))) (node (node (lf 46732801155093) (lf 864790093561856052) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347742228) (lf 981883686356729908) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295802005) (lf 134701180551200) (lf 14295802005) (lf 14295802005)) (node (lf 17248821441) (lf 1044916484389994516) (lf 17248821441) (lf 17248821441))) (node (node (lf 10477894764999764770828) (lf 15302492295) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1548445) (lf 9371927873127721943092) (lf 1548445) (lf 1548445)) (node (lf 105785658223678075989245982) (lf 1044912086343319560) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 7674593214670058078230) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 122052099489824) (lf 4630683653)) (node (lf 15369347237) (lf 12080021528) (lf 15369347237) (lf 15369347237)) (node (lf 47833655337027) (lf 1117015860944044104) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 111063023042568) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695883) (lf 117653515730955) (lf 8781695110963702595632) (lf 1695883)) (node (lf 7449485359) (lf 6715425576528734748700) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 136354475212896) (lf 14966989007) (lf 14966989007)) (node (lf 17114783975) (lf 828752500785184780) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957683957892) (lf 12080021515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 981901278542774356) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255893) (lf 1103489671985922086) (lf 15101255893) (lf 15101255893)) (node (lf 3178761) (lf 855785094202769428) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 125358687969366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1116992771199664182) (lf 12953575607) (lf 12953575607)) (node (lf 8265145767599913156766) (lf 693636807732150280) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244337) (lf 7674728322658879438870) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 999900283352629284) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 116553870278680) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 1144031966787518550) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712428351662) (lf 111055641034760) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288604689) (lf 819740903148535836) (lf 1044946176573243466) (lf 3288604689)) (node (lf 16040583343) (lf 9371810766343270563868) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199888) (lf 134701314785288) (lf 114912791199888) (lf 114912791199888)) (node (lf 141303956185273) (lf 8560172032700990390284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 819742003734659206) (lf 12214951990) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 16644407416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 134703731900490) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 999880487445512212) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 15033171979) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 119858981978166) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305041) (lf 101165404733448) (lf 15101305041) (lf 15101305041)) (node (lf 3375425) (lf 936833390257373210) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 101166210138144) (lf 548883)) (node (lf 1335331) (lf 94568469200920) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 1026940574693539904) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616135) (lf 882795691481792520) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479126669) (lf 98965106622475) (lf 1044936279760633894) (lf 112710479126669)) (node (lf 1044936280432230564) (lf 1008923970718318616) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 981896882577490058) (lf 126458065109076) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 7010429357724455305228) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 105564659515403) (lf 8781695121958818873412) (lf 12013723795)) (node (lf 1482931) (lf 1026943870812553244) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 7674539170375017906196) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10537361555) (lf 116557292929096) (lf 10537361555) (lf 10537361555)) (node (lf 12819259563) (lf 8486457135990288580660) (lf 12819259563) (lf 12819259563)) (node (lf 8265136760400524181660) (lf 1103509466953613406) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293467) (lf 855766396733489174) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3408215) (lf 114361557975072) (lf 1597587)) (node (lf 8338730055520019054755) (lf 13691617304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 15302492232) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 93463186325512) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385031) (lf 98965375057944) (lf 936842186350706730) (lf 385031)) (node (lf 97318390243469) (lf 15435874328) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1035953273251348570) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 8191029985643268849676) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840616371454885892) (lf 112162266054667) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447589) (lf 981884785868357686) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 134705073340448) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7674584206371291693076) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 981901276059746388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 1035953270701211700) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 738671705165299720) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 792716002487304214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 1044946171204288544) (lf 13221601413)) (node (lf 99517413499013) (lf 963870381587218456) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 136354743648328) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 130854232637448) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433759) (lf 123151744958475) (lf 107764488126532) (lf 1433759)) (node (lf 4228243495) (lf 8486313007608072929308) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1144040764491153510) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 765688907164893196) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830433718291) (lf 864791193073483830) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091751) (lf 14362706006) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475983060) (lf 1103509463195516966) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293449) (lf 936849887495585812) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1144031962157006934) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117047) (lf 7896161326730020814902) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371950412022486253726) (lf 765694402843820040) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391797) (lf 909809593067552790) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 8781532974780047196196) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 139646433034264) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 15034056800) (lf 57729259970569) (lf 57729259970569)) (node (lf 909361) (lf 130849266253832) (lf 909361) (lf 909361))) (node (node (lf 14026940557) (lf 954848891969896476) (lf 1071978769453793374) (lf 14026940557)) (node (lf 4362477585) (lf 125358017052700) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 134703328296968) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 8191264172823892541452) (lf 2105589) (lf 2105589))) (node (node (lf 7896026205551422750854) (lf 105557948629003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 8486322028001467220020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 134706147819630) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 8560199058696801173524) (lf 3277077) (lf 3277077))) (node (node (lf 18144022470681) (lf 1144037459110920203) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421881) (lf 15302311990) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 1044919782924828680) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 747682205236772890) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 999890383049900064) (lf 1138821)) (node (lf 2886000675) (lf 112160655245336) (lf 2886000675) (lf 2886000675)) (node (lf 97322144410151951708749891) (lf 8486511185782886891584) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808365607) (lf 1044925280483049480) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552835717) (lf 117656804573195) (lf 7674728331454972461094) (lf 112711552835717)) (node (lf 127555698294948) (lf 125358956036120) (lf 127555698294948) (lf 127555698294948)) (node (lf 121509793849541) (lf 1026940576169934934) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 117659287601163) (lf 1071971067906097222) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1035953269090598940) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647124) (lf 1103472078725873686) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708849987774) (lf 747678904554356756) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14698143899) (lf 15301926984) (lf 14698143899) (lf 14698143899)) (node (lf 104466222563498) (lf 8043744285419708792884) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825498701911) (lf 693631310173929480) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 999881586956828694) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3391835) (lf 104458302767136) (lf 872488965)) (node (lf 1315079680977813508) (lf 15302230040) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125907840311429) (lf 14227767368) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108013067185963174) (lf 96761721257992) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81605370723245044590002182) (lf 9060286488) (lf 1071957878195994672) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 810742501396086812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 126458467762266) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 7453178237092054122508) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626117) (lf 963869285364187188) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1008911881190768704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 1103486373316771876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 747678906701889556) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 14227767307) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356211759) (lf 126455917625396) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099727) (lf 855765297221763080) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 936849887629803542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882795696851353733) (lf 3441009) (lf 1071984262045827104) (lf 882795696851353733)) (node (lf 8412526040113556504708) (lf 954868679756480536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 17046683720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735119) (lf 999903577189629960) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 1105944) (lf 1044942878038360132) (lf 1187857)) (node (lf 11879702695) (lf 7822239228152575868956) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 136354877866086) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161192) (lf 882806691430170636) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832446984211) (lf 954863182198259723) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 1035947772606201946) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644833494) (lf 1103489672657010736) (lf 16644833494) (lf 16644833494)) (node (lf 3244301) (lf 855765297758978068) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 14630838362) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 116560447045686) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818464) (lf 82468069883912) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359031) (lf 1071939182068809750) (lf 3359031) (lf 3359031)))) (node (node (node (lf 352267) (lf 3187075) (lf 8191291207615796346916) (lf 352267)) (node (lf 8486322024707295297670) (lf 15302492184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077023240) (lf 136354744336504) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 860241) (lf 1044949469739221000) (lf 860241) (lf 860241))) (node (node (lf 1543675923) (lf 963856087935844363) (lf 909831583300108350) (lf 1543675923)) (node (lf 12953460911) (lf 8486457122796149047324) (lf 12953460911) (lf 12953460911)) (node (lf 5704933395) (lf 134705073340424) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 6051207677487115059220) (lf 2007229) (lf 2007229))) (node (node (lf 18143619751945) (lf 963875879145439243) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 8486367063997741006900) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 134703328313412) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 8560289130689348747284) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293663) (lf 1867915) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744817) (lf 136351656640566) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 12348293128) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 101165405093914) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8560172040397571784730) (lf 155653)) (node (lf 35736342700049) (lf 1144040758250029158) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231151800) (lf 125358017347648) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474179749) (lf 114354578259976) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1663115) (lf 3408255) (lf 8781442903887011250214) (lf 1663115)) (node (lf 15637815463) (lf 1008922871206674456) (lf 15637815463) (lf 15637815463)) (node (lf 113813212455107) (lf 1026938377012428884) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931))) (node (node (lf 3422740499) (lf 10469212171) (lf 936856480001867844) (lf 3422740499)) (node (lf 864788446912544912) (lf 8265105201110486532124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 1103489670241091596) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 675621312663830548) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1035933476472012864) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1116991671688036404) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 134704133701702) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 693636810684973078) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204359) (lf 3375445) (lf 96761721258016) (lf 1204359)) (node (lf 12013838499) (lf 125354794778648) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1117018064799334464) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 882796790993436680) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 139647037456395) (lf 1044926379994955814) (lf 7527046286980775231620)) (node (lf 11745452195) (lf 1035951066443415576) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 15302574166) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108019663920054450) (lf 6124994649384040972300) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46731190542357) (lf 1409035) (lf 8560289163674697580624) (lf 46731190542357)) (node (lf 29140480991253) (lf 136349911810076) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916693) (lf 1103509462121775126) (lf 14295916693) (lf 14295916693)) (node (lf 17249067201) (lf 909808493555613716) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143888236557) (lf 116561923440651) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581245) (lf 1026940573888233524) (lf 1581245) (lf 1581245)) (node (lf 105784551419033653416149022) (lf 101164465094664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 1044942872669356064) (lf 2483134469)) (node (lf 125906229436579) (lf 981883680853491736) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276495052932) (lf 1008926169741606984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274569) (lf 104465953177608) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695889) (lf 116553869885451) (lf 936845484885590064) (lf 1695889)) (node (lf 3288719403) (lf 1008900885000749084) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1117018066946818144) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 936825693675978764) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 1035926879402246196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 136350985551944) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 1103503965503078436) (lf 16577716439) (lf 16577716439)) (node (lf 3514795) (lf 7453277320681902964756) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 981902372551442443) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732696719620923834398) (lf 105565330604086) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202699579599) (lf 999880487445102600) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309867) (lf 7674701301061115166742) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3391859) (lf 882806693040783396) (lf 581639)) (node (lf 10846928735012479320070) (lf 12885426200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 981902380201885782) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017630382) (lf 999906875724562440) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2214731785) (lf 810733703893778460) (lf 127555697705030) (lf 2214731785)) (node (lf 16040452267) (lf 1026926278626246684) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 134700240912392) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130793) (lf 855760899712466956) (lf 16712130793) (lf 16712130793))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 136354744074360) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 134702926594110) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 8191237155624174780436) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 125359359058016) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833759) (lf 9371909859828724056118) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321425) (lf 1071939182068416520) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 8781695096670051434518) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3490121) (lf 90164651393056) (lf 286731)) (node (lf 87046200935750735069642768) (lf 16644137080) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 1026938375670251584) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 747687700647411720) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1206973497100812292) (lf 3539327) (lf 909828290939273254) (lf 1206973497100812292)) (node (lf 15637880997) (lf 1117009263874179096) (lf 15637880997) (lf 15637880997)) (node (lf 8043708269824413548682) (lf 123159530176596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1144000075715018763) (lf 8191291225207982391364) (lf 12013707411)) (node (lf 3557187603) (lf 1026940572277620764) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 1103509461450686476) (lf 14430134467) (lf 14430134467)) (node (lf 141304358953183) (lf 693635708623208468) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 87421711769747) (lf 1144019867529101376) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819341467) (lf 7896161325630509187124) (lf 12819341467) (lf 12819341467)) (node (lf 14832804045) (lf 1103496271471706186) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 747680004065984534) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3490133) (lf 107764488110112) (lf 1335435)) (node (lf 15235080355) (lf 1144000075715018776) (lf 15235080355) (lf 15235080355)) (node (lf 11953868501719538221060) (lf 136352327729216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777063) (lf 1044926379994693640) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 11543830552) (lf 8781695105466144456742) (lf 647185)) (node (lf 95119232770189) (lf 1867800) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 139652339056726) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007221) (lf 675616914617319436) (lf 2007221) (lf 2007221))) (node (node (lf 46732801187861) (lf 864790088797028363) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447603) (lf 125356406571060) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002017000365523092) (lf 16443179040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1157564758855778496) (lf 1071938082556870676) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10477894764999764770828) (lf 1671179) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559221) (lf 1026943872423166004) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195735) (lf 675621309442588680) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 8560036930209727168534) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 127550328717344) (lf 4630814725)) (node (lf 12148056197) (lf 1116991671687872536) (lf 12148056197) (lf 12148056197)) (node (lf 56629748359235) (lf 1144037459110920264) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638257893) (lf 114361557975048) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302663) (lf 119855827861528) (lf 882809992917844030) (lf 1302663)) (node (lf 3154468903) (lf 810733699665920028) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 139653010145376) (lf 16040730831) (lf 16040730831)) (node (lf 17114783959) (lf 828753600296828940) (lf 17114783959) (lf 17114783959))) (node (node (lf 954862087519248516) (lf 12080734260) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512784544503578662) (lf 125358554054740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711868629) (lf 134701315047462) (lf 16711868629) (lf 16711868629)) (node (lf 3211529) (lf 882806691967041556) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651824268) (lf 125358688002134) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575599) (lf 954875283403079734) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194654) (lf 82465519747080) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3260721) (lf 8191237156723686408214) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 1071957877390688292) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 123151745351704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1008926176989413466) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712428351662) (lf 114354578571272) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5436088337) (lf 819740897712504843) (lf 999913478834339920) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 954848888547246108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322190992) (lf 134701985955848) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018041) (lf 936825693676290060) (lf 17249018041) (lf 17249018041))) (node (node (lf 963857191810515078) (lf 1116992772206690358) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 17047060606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 134704134553680) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 1044916484390305812) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 1117015861950873696) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 1026943872557383734) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821457) (lf 84667093172232) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 1044919782924877850) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 882796790993436704) (lf 548899)) (node (lf 2617548835) (lf 819740897712504856) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 119859653066816) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 90164651393032) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 100064618266635) (lf 1071957877524906022) (lf 112711552868493)) (node (lf 127555161342116) (lf 125358687567896) (lf 127555161342116) (lf 127555161342116)) (node (lf 981897982089117834) (lf 136353669906516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 13691617415) (lf 1044946171204288582) (lf 14161207443)) (node (lf 12148170915) (lf 8486511165991677591580) (lf 12148170915) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 134700107087892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773386943) (lf 8191048004439824875540) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407060603027) (lf 117656804573256) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259547) (lf 116560312827956) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 1103512766159634536) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 882787994900365334) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3424599) (lf 122058139484192) (lf 1597603)) (node (lf 1351717) (lf 116559775957016) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1671240) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996386) (lf 101166881308680) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 385055) (lf 100064618266648) (lf 1044928579018211370) (lf 385055)) (node (lf 103915728511117) (lf 1144040757645852696) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 15302606938) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 8559964867118130970636) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 954862086109429812) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 125356540788790) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317907527) (lf 134705744511008) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 8191093040436098662420) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305586188) (lf 981901273039798283) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058205) (lf 15302295604) (lf 12685058205) (lf 12685058205)) (node (lf 140202833862871) (lf 747678904554258440) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211559) (lf 7674638250666331865110) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 999913472794427424) (lf 11074183301)) (node (lf 125906229502117) (lf 125356539822104) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 15435874376) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 882809985133166600) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 15301926936) (lf 909834889216999492) (lf 1695903)) (node (lf 7449468967) (lf 98966515908636) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065200842) (lf 16644866168) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577650871) (lf 7453250294686092181516) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650343447) (lf 100064618414134) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 1144031964640034902) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034138836) (lf 1103512761730449446) (lf 15034138836) (lf 15034138836)) (node (lf 3326217) (lf 999900282278887444) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 1144031961552699403) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117039) (lf 8043735279319965663286) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 792716001010696200) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 936831191234428950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277830) (lf 3473785) (lf 936838887815823396) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 116561923440664) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 1117015866581385312) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 936859778536783880) (lf 7449944145) (lf 7449944145))) (node (node (lf 14027202705) (lf 954848888546885643) (lf 1071984267011932264) (lf 14027202705)) (node (lf 1369129474381430800) (lf 13691486236) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839167571) (lf 16442245128) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 8781559983183671934988) (lf 2105565) (lf 2105565))) (node (node (lf 18143619768341) (lf 954868683179196480) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 100067638165556) (lf 106115288719541) (lf 106115288719541)) (node (lf 999920078253867210) (lf 1103489673596534846) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293461) (lf 8191291198819703324692) (lf 3293461) (lf 3293461))) (node (node (lf 35736342749213) (lf 126459139121254) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421873) (lf 1144039661892517942) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 90162369658888) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 765696603746287642) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1044926379994693664) (lf 1204357)) (node (lf 3422871587) (lf 954848888546885656) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 123158187999296) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 1071946878649925640) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552966797) (lf 123154362793995) (lf 8191237165519779430438) (lf 112711552966797)) (node (lf 1342097980609806346) (lf 1035947767908483096) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 112713566560397) (lf 119861129461846) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 8191020978444014092300) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 123156846141536) (lf 1044957166320730182) (lf 1220629)) (node (lf 12282388627) (lf 15302098972) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 134702523662358) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708313116862) (lf 792714901499150356) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14698111123) (lf 126452897726536) (lf 14698111123) (lf 14698111123)) (node (lf 104466222563482) (lf 8265105214304626065460) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701903) (lf 76967961526280) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 1044917583901622294) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1044939574134423584) (lf 1409359877)) (node (lf 11611185315) (lf 1409048) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 981902372551442504) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996326) (lf 936845484885409800) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1187979) (lf 4832034827) (lf 855780690921766960) (lf 1187979)) (node (lf 846773498580123788) (lf 864785696924631068) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302214727) (lf 136354072559706) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 7674539165976971395084) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670533) (lf 963869282075574283) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 125357211877440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 1103489671851704356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326211) (lf 7674593213570546450452) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230797) (lf 1117009264881107028) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956087) (lf 136351522422836) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612375) (lf 882786895388639240) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326247) (lf 999900282413105174) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3457393) (lf 828753601907441700) (lf 1105927)) (node (lf 30239724199971) (lf 963875879145439256) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821732469624815622) (lf 1144050653250650184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735087) (lf 1044939574134423560) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140957193) (lf 136348502523928) (lf 1071964475802632260) (lf 1140957193)) (node (lf 12819243183) (lf 8043600157037493141532) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 139653412798566) (lf 6510223433) (lf 6510223433)) (node (lf 25233924214) (lf 101164465569804) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 963870384875814966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 14631141466) (lf 135802102669463) (lf 135802102669463)) (node (lf 16644833492) (lf 134701986136112) (lf 16644833492) (lf 16644833492)) (node (lf 3260685) (lf 7674701299961603538964) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 14630469643) (lf 6375596059) (lf 6375596059)) (node (lf 17114325175) (lf 9371900852629469298742) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457250336) (lf 909809593067159560) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 7674755344256643710998) (lf 3424567) (lf 3424567)))) (node (node (node (lf 614411) (lf 3219847) (lf 8560226089090658467876) (lf 614411)) (node (lf 11879637157) (lf 1671192) (lf 11879637157) (lf 11879637157)) (node (lf 12101532530700077006856) (lf 15436709990) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 860209) (lf 1071971067906097160) (lf 860209) (lf 860209))) (node (node (lf 1812111379) (lf 981870486713761803) (lf 936853181466984510) (lf 1812111379)) (node (lf 12953460909) (lf 116558702215196) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 134705744510984) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 6124994653782087483412) (lf 1810621) (lf 1810621))) (node (node (lf 1261025489527685140) (lf 981890277923356683) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136902151184567) (lf 105565196386356) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 1103496271069052996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 8781695095570539806740) (lf 3277079) (lf 3277079))) (node (node (lf 35736342732825) (lf 136354743771256) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171377) (lf 139650191573046) (lf 106115557171377) (lf 106115557171377)) (node (lf 1035953273856082082) (lf 104457765650440) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342661) (lf 909828290133966874) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 909811792090808346) (lf 286725)) (node (lf 53328528744465) (lf 16643981319) (lf 53328528744465) (lf 53328528744465)) (node (lf 1153027620231151792) (lf 13691781184) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1099005867797004484) (lf 122052099178504) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1155085) (lf 3441023) (lf 855785095410728998) (lf 1155085)) (node (lf 15637880999) (lf 125358553333784) (lf 15637880999) (lf 15637880999)) (node (lf 120410416455883) (lf 117661971955796) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 666609712812425228) (lf 974899) (lf 974899))) (node (node (lf 5570224147) (lf 1116978478555529244) (lf 999906875724578884) (lf 5570224147)) (node (lf 1466419) (lf 1026938373254332444) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 134699570216972) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 7674521155976508391444) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404098780955983101962) (lf 12886007872) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 981896881033134132) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 134705073340486) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 7674539171474529533974) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3391829) (lf 936845484885409824) (lf 1335431)) (node (lf 15235063971) (lf 1035913683047514136) (lf 15235063971) (lf 15235063971)) (node (lf 1017928978064244931) (lf 1144039662563606592) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407277777123) (lf 91264163037192) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 139275) (lf 85770966892568) (lf 1071947978161831974) (lf 139275)) (node (lf 783720904639398026) (lf 15033171992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1144039664040001622) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040053) (lf 6493929530858903093260) (lf 2040053) (lf 2040053))) (node (node (lf 29138736029701) (lf 1409163) (lf 8781695128555888640080) (lf 29138736029701)) (node (lf 169328347856932) (lf 139648446742556) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832804037) (lf 134702523695130) (lf 14832804037) (lf 14832804037)) (node (lf 17249018081) (lf 936830091722489876) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 117661435486294) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548469) (lf 119858847760436) (lf 1548469) (lf 1548469)) (node (lf 105785658228184424664121374) (lf 76970511663112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 7231871356900223533078) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 111055641034784) (lf 4630618117)) (node (lf 12148121765) (lf 125356405587992) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 14630469704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 107764488110088) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 116557561364504) (lf 1071953475719970864) (lf 1302667)) (node (lf 3288719399) (lf 125355869569052) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1144039664711090272) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 999876089398689804) (lf 16712130775) (lf 16712130775))) (node (node (lf 954862087519248530) (lf 12080021511) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 30239992635415) (lf 1671340) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 1103509463061299236) (lf 14967038103) (lf 14967038103)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873428) (lf 1008923973335646294) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96114251527134608588390430) (lf 1035927976699035702) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699579551) (lf 1044916484389896200) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178801) (lf 8191210135125922136086) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3506547) (lf 101166076182564) (lf 1237127)) (node (lf 10847144907794593103878) (lf 1144019866924613656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1008923977966157910) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 1044942872669356040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473609) (lf 810733698323546123) (lf 130854232637510) (lf 3288473609)) (node (lf 12819226791) (lf 8486367050803601473564) (lf 12819226791) (lf 12819226791)) (node (lf 123159329751244) (lf 16441933832) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130745) (lf 7453340366678639755276) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782145171) (lf 1008906378532012043) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 15436447846) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275482) (lf 134703329247300) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 909808493555925012) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1035951068658057312) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 8265123229802647207990) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17248821471) (lf 84664543035400) (lf 17248821471) (lf 17248821471)) (node (lf 3309887) (lf 101165404782618) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3539273) (lf 936838887815544864) (lf 548875)) (node (lf 87046201075363972919820304) (lf 17046683659) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 117660629778496) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867796758692) (lf 792723697592205320) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1206980094371930122) (lf 9059893259) (lf 936849888703545382) (lf 1206980094371930122)) (node (lf 15637881009) (lf 1144030862041055256) (lf 15637881009) (lf 15637881009)) (node (lf 927853687049044106) (lf 15302557780) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1666396739890462770) (lf 6493920523659648335884) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 98967589650443) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 3691405347) (lf 8486484144393913319452) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1103472078591655956) (lf 14430134419) (lf 14430134419)) (node (lf 141304358756543) (lf 828747003763834900) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671595675) (lf 1144019866924613643) (lf 10671595675) (lf 10671595675)) (node (lf 12685041819) (lf 8043735278220454035508) (lf 12685041819) (lf 12685041819)) (node (lf 14832803997) (lf 1103509465611436106) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 792716001010778134) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3539285) (lf 12348604448) (lf 1597579)) (node (lf 12013887651) (lf 98967589650456) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 139650862661696) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805324288167) (lf 1071947978161569800) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385035) (lf 11542921227) (lf 792726997603581994) (lf 385035)) (node (lf 103915460059277) (lf 136354743648280) (lf 103915460059277) (lf 103915460059277)) (node (lf 990904631520952460) (lf 1026943874973302874) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122309) (lf 98965106786356) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973740181) (lf 12081004596) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 134703328296992) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 6493992585651732906004) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635348) (lf 963886874261880843) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559213) (lf 123157382692916) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 693635708220506120) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260709) (lf 828759098526138390) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 130849266253856) (lf 10000375941)) (node (lf 15369412773) (lf 1144013269854748696) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 126459138850888) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 122058139484168) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433735) (lf 119852807421963) (lf 104465953243198) (lf 1433735)) (node (lf 4228243499) (lf 8043591149838238384156) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 15436906598) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 747674508655378444) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237015) (lf 1116991672695062580) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 14228488276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950551) (lf 1103496269055787046) (lf 16711950551) (lf 16711950551)) (node (lf 3227913) (lf 101165002440724) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1035945571099918422) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 981896881167351862) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161129118) (lf 738672804676943880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 8560172038198548529174) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 882795691616272420) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 15301410840) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874309) (lf 14631403610) (lf 57729796874309) (lf 57729796874309)) (node (lf 909417) (lf 122052099489800) (lf 909417) (lf 909417))) (node (node (lf 5436219409) (lf 85771235688476) (lf 1044949475108126800) (lf 5436219409)) (node (lf 1450033) (lf 1035913683047874588) (lf 1450033) (lf 1450033)) (node (lf 123159329751184) (lf 16443179016) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712016057) (lf 1044912086343794700) (lf 16712016057) (lf 16712016057))) (node (node (lf 963870385950048390) (lf 1144014369970962486) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 7822239241346715402292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 134705074077790) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 7674755343157132083220) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 1117015860944044043) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 123157516910646) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 909811792090447880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 738675005982015514) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 91264163037216) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 864776894657298456) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 9150566950839874437184) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 936838887815544840) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293049477) (lf 105562176487435) (lf 855775193363628070) (lf 95118293049477)) (node (lf 127555698213028) (lf 1144031961552699416) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912724082885) (lf 139652204838996) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 666609715362562060) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 116559775957003) (lf 999913472794427462) (lf 12013756563)) (node (lf 12148170899) (lf 123155772080156) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1103503964429336596) (lf 1744981) (lf 1744981)) (node (lf 1153061708850118878) (lf 8559982885914686996500) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14698127515) (lf 119855827861576) (lf 14698127515) (lf 14698127515)) (node (lf 12819194011) (lf 9150539922645040398388) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034775) (lf 666609712007053320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 82468069965846) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 127555697704992) (lf 7158066364012550996100)) (node (lf 1315079680977813508) (lf 119858310889496) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125908377247941) (lf 136353133035592) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 855780690384781320) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 105562176487448) (lf 8781587021274110623786) (lf 647199)) (node (lf 103915460010125) (lf 16643981336) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1117018066544164954) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 954862082686615563) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 1035927981396901942) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1103478676735262756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 6494001592850987663380) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1008922873824018516) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 1117018063994028084) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 792714901499052040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 882806692101259286) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 1044949469739221024) (lf 13221666949)) (node (lf 125905692565637) (lf 12214255640) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687948871) (lf 1144040757645852744) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735143) (lf 104458302767112) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695919) (lf 15301959704) (lf 936856486981271620) (lf 1695919)) (node (lf 7449600047) (lf 9150395794262824747036) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 17047519358) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7231916387398939181068) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 100060390408203) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505339063) (lf 1008926174841929818) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354475983060) (lf 1103503965905731626) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178765) (lf 1044936278552674324) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1008926169741606923) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117023) (lf 1026937275487518774) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332689952801) (lf 101165136265224) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 999881586957139990) (lf 3506485) (lf 3506485)))) (node (node (node (lf 106507) (lf 3506553) (lf 999889283538534436) (lf 106507)) (node (lf 15503646887) (lf 119860458373144) (lf 15503646887) (lf 15503646887)) (node (lf 12101532530700077023300) (lf 1144037464345657440) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449944113) (lf 1044946171204288520) (lf 7449944113) (lf 7449944113))) (node (node (lf 114361021636748) (lf 954848892238331932) (lf 882809985267433534) (lf 114361021636748)) (node (lf 11879702701) (lf 8043735265026314502172) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 134703730999304) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 8560289126291302236172) (lf 2105533) (lf 2105533))) (node (node (lf 13745439023113) (lf 954868679756480523) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 8043645206227906461748) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253867162) (lf 134702925660222) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 8560226080294565445652) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749209) (lf 126459139154022) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389105) (lf 126456051843126) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 91262015504392) (lf 15369789603) (lf 15369789603)) (node (lf 3359043) (lf 792718201510559770) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 93463186325536) (lf 1335429)) (node (lf 6644097059) (lf 963856087935844376) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 9371954901322555981888) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 792724797103849480) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 126452897726475) (lf 8781532975879558823974) (lf 6346382602072256233604)) (node (lf 1342097980609806346) (lf 14630469656) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 121509793849485) (lf 1026943874704867414) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 8559955859918876213260) (lf 1859795) (lf 1859795))) (node (node (lf 29138736029715) (lf 123156845821963) (lf 1071978764487606342) (lf 29138736029715)) (node (lf 1466531) (lf 1117018062383415324) (lf 1466531) (lf 1466531)) (node (lf 1531270608053633044) (lf 1103489670912180246) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1148553160883421374) (lf 101165002129428) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043492070650799079562) (lf 1105992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222497946) (lf 117659824472116) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825498701855) (lf 747674506507681800) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 1071939182068498454) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 107756837699616) (lf 2483101701)) (node (lf 12148056227) (lf 819754091852234776) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839618) (lf 1008923970718318664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720846502) (lf 999895880608120840) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187975) (lf 13691314200) (lf 882802288686039088) (lf 1187975)) (node (lf 846771849111306380) (lf 112161730035740) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 139652607492186) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 8559982881516640485388) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 981883683873701940) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 12886310976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 134701180829732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3350935) (lf 8191102047635353419796) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 1144030862645379156) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956079) (lf 139650057355316) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245099679) (lf 81368558239752) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162411) (lf 1044936278686892054) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3482023) (lf 747687702794911780) (lf 73735)) (node (lf 56628003266595) (lf 981890277923356696) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821735768226848774) (lf 963886882180743252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773452495) (lf 1071961172301299720) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 139647037456408) (lf 111063023042630) (lf 2214731789)) (node (lf 16040468655) (lf 100066027552796) (lf 16040468655) (lf 16040468655)) (node (lf 5436416017) (lf 139654620758136) (lf 5436416017) (lf 5436416017)) (node (lf 25233924200) (lf 909828289194442764) (lf 25233924200) (lf 25233924200))) (node (node (lf 84023517438318590189256710) (lf 963870381587218443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 1117012565899018330) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1103496269726875696) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 8560145015501272629268) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 1117012563415990362) (lf 4228112407) (lf 4228112407)) (node (lf 17114325167) (lf 8043744286519220420662) (lf 17114325167) (lf 17114325167)) (node (lf 193520556703776) (lf 936831191234035720) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522871) (lf 8191291199919214952470) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155211) (lf 3416479) (lf 828755801064947750) (lf 1155211)) (node (lf 12416508069) (lf 136353133035544) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 16644669560) (lf 1663051) (lf 1663051)) (node (lf 663601) (lf 1044957166320730120) (lf 663601) (lf 663601))) (node (node (lf 3422724115) (lf 1008892087498440732) (lf 1044939574134489150) (lf 3422724115)) (node (lf 11879686289) (lf 9150539909450900865052) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 1103463281961631756) (lf 5839151171) (lf 5839151171)) (node (lf 140753864720572) (lf 6493929535256949604372) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1261021641035644936) (lf 1008911878707740736) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622839) (lf 954862082686779444) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1103503967650562116) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 693636808134836246) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 139653278687358) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695665) (lf 12885491776) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474425541) (lf 107756703186952) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 936849887898239002) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 936833390257684506) (lf 548869)) (node (lf 53330676293657) (lf 16644104312) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231119024) (lf 116561118134336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099005867797004452) (lf 127550328406024) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 882806693175001126) (lf 9887580933094851559428)) (node (lf 12416589989) (lf 1035944469373550616) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 9371909876321398472788) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1116978478823964700) (lf 1044942872669372484) (lf 10134659219)) (node (lf 3691421747) (lf 117658213859356) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1103496267310956556) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 8191029990041315360788) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590831888008332066826) (lf 12885426187) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116998273120780468) (lf 125358017249332) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305037) (lf 134705744511046) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 8191048005539336503318) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597575) (lf 3424597) (lf 999895880608120864) (lf 1597575)) (node (lf 11476983971) (lf 10469212184) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 126456722931776) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 936839987327189000) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 253969) (lf 85763786211339) (lf 8560226090190170095654) (lf 253969)) (node (lf 97318390292645) (lf 1144037459110920216) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 126458199326806) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007269) (lf 828744804203675660) (lf 2007269) (lf 2007269))) (node (node (lf 46730922074117) (lf 819754097288069172) (lf 8781695136252470034526) (lf 46730922074117)) (node (lf 169328347856916) (lf 954862088592457780) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832803989) (lf 134700509741082) (lf 14832803989) (lf 14832803989)) (node (lf 17249018049) (lf 999880487445200916) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 119860458373131) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548461) (lf 9150566944242804670516) (lf 1548461) (lf 1548461)) (node (lf 105785658228184424395685918) (lf 936825693675814920) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178789) (lf 747680006213517334) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 114354578571296) (lf 2483200005)) (node (lf 11611185285) (lf 1035926877187244056) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839556) (lf 1144034160575987784) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121032777) (lf 12348604424) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 117656804573208) (lf 8560226095687728234544) (lf 1433739)) (node (lf 4228259887) (lf 11544002588) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 126458870415456) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 1044912086343483404) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087049461892) (lf 12080701492) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 963886880033259604) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 134702523793446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 8560081965106489327636) (lf 3383707) (lf 3383707))) (node (node (lf 990895282651873420) (lf 1008923970718318603) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732696719070564040734) (lf 12214403126) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9371954918371161194702) (lf 1071938082556772360) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211569) (lf 882787995034877974) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3539315) (lf 936849888569327652) (lf 1368199)) (node (lf 10847144912192639614982) (lf 13690798104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 14362968150) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017433774) (lf 1071964470836232200) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 5435957257) (lf 810733704162213916) (lf 936859785516154954) (lf 5435957257)) (node (lf 16040452263) (lf 105563585773596) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 134701180551176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018089) (lf 7674728317161321299980) (lf 17249018089) (lf 17249018089))) (node (node (lf 118209782210711) (lf 1035927978913873974) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 1144040760733057126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 16443179078) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 936830091722801172) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 15033491552) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 1026940574022451254) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 792718200033984520) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 84667093221402) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 1044925280483049504) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1144050653854679160) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 8265123235300205346880) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 101166075904008) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 85770966892555) (lf 999900283486847014) (lf 95118293082253)) (node (lf 101166882275492) (lf 981902372551442456) (lf 101166882275492) (lf 101166882275492)) (node (lf 981897982156300426) (lf 1144039663905783892) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 100067101294603) (lf 8560289157077627813956) (lf 10403111059)) (node (lf 12282405043) (lf 119857237147676) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 134702523645972) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 693635711173345300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194837147) (lf 13691314248) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684976283) (lf 1026937275353301044) (lf 12684976283) (lf 12684976283)) (node (lf 14832738461) (lf 1103509466014089296) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 101165136347158) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3359063) (lf 111063023042592) (lf 1335443)) (node (lf 15235113123) (lf 105564659515416) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 116561923440712) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 101166478606344) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647179) (lf 98965106622488) (lf 909820588183830570) (lf 647179)) (node (lf 103915728511141) (lf 139653278580760) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989720716) (lf 123159932829786) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523817079) (lf 7674521151578461880332) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980732527781374738436) (lf 98960878764043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517816152213) (lf 954863188104085558) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 16442245152) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 738671707447132180) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635340) (lf 963886877818667092) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559197) (lf 9371954894725486215220) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862875) (lf 81366008102920) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309861) (lf 7231916392896497319958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 936859778536783904) (lf 11074117765)) (node (lf 15369281669) (lf 954863182198259736) (lf 15369281669) (lf 15369281669)) (node (lf 56630151028807) (lf 1867848) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016101) (lf 127555697704968) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695879) (lf 123154362794008) (lf 1044939579503476798) (lf 1695879)) (node (lf 7449468971) (lf 1026919681556381724) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1117019166726881382) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 828755799320117260) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238247673875) (lf 1144013270459334708) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957911) (lf 125358688272470) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950549) (lf 1103503965637296166) (lf 16711950549) (lf 16711950549)) (node (lf 3260681) (lf 909828289731313684) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 13691699254) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918370892693662) (lf 747680004065902600) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3375413) (lf 8781532967083465801750) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 7674728330355460833316) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 589848) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1117012568046501978) (lf 44535120437257) (lf 44535120437257)) (node (lf 909393) (lf 127550328717320) (lf 909393) (lf 909393))) (node (node (lf 11879456909) (lf 112160655245323) (lf 1071971072872398928) (lf 11879456909)) (node (lf 4362477615) (lf 10469572636) (lf 4362477615) (lf 4362477615)) (node (lf 123159329734800) (lf 134702925594632) (lf 123159329734800) (lf 123159329734800)) (node (lf 9445854497302812360888) (lf 1071933684510670860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963870386419851398) (lf 105562176553024) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 8043600170231632674868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 134705745166440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 8191264177221939052564) (lf 3227925) (lf 3227925))) (node (node (lf 999903581552459926) (lf 1144037459715145824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926222913568) (lf 1035953270835429430) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 936833390257324040) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 828753601236353050) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 936839987327189024) (lf 1106053)) (node (lf 6644080675) (lf 85766739034136) (lf 6644080675) (lf 6644080675)) (node (lf 6644359235) (lf 1026943873228472384) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 999889283538255880) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112710479093893) (lf 13691314187) (lf 882796791127900198) (lf 112710479093893)) (node (lf 127555698294950) (lf 1008926169741606936) (lf 127555698294950) (lf 127555698294950)) (node (lf 114912724082829) (lf 8265123247394833252438) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 7453151215494289850380) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 117659288002646) (lf 1044949469739221062) (lf 14161240211)) (node (lf 1499315) (lf 9371954881531346681884) (lf 1499315) (lf 1499315)) (node (lf 186922681647172) (lf 1103509461987557396) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153061708850118846) (lf 738671705165398036) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671579283) (lf 123154362794056) (lf 10671579283) (lf 10671579283)) (node (lf 12013887643) (lf 9371900851529957670964) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701915) (lf 675616911396012040) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 936831191234117654) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3359067) (lf 130854232637472) (lf 1089541)) (node (lf 160531180961796) (lf 123156845821976) (lf 160531180961796) (lf 160531180961796)) (node (lf 117111747289221) (lf 1035944469373550664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071984270166999206) (lf 882802288551657480) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647215) (lf 105557411430411) (lf 936849889374634032) (lf 647215)) (node (lf 846773498580123812) (lf 17046683672) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 1144039664308437082) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 693631313126834188) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283283) (lf 954862086377865268) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 12215222326) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 134702523777060) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 828753600833699860) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 1035944471588290644) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 1144039661758300212) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 101165002031112) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 101165136658454) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 1044957166320730144) (lf 13221798021)) (node (lf 125906229436549) (lf 105557948629016) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 16643981384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 936853181466918920) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574581133446) (lf 126452897726488) (lf 999906881764573252) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 9371756723147742019612) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 1144050660095803512) (lf 5436465225) (lf 5436465225)) (node (lf 206716307161192) (lf 792710504929165324) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832447000599) (lf 954863185621057590) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 125358956707930) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644751572) (lf 134702523875376) (lf 16644751572) (lf 16644751572)) (node (lf 3195149) (lf 1071957876316946452) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1035947770123173978) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 8486457137089800208438) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818512) (lf 882787994900283400) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522869) (lf 1044917583901933590) (lf 3522869) (lf 3522869)))) (node (node (node (lf 221195) (lf 3539321) (lf 1044925280483328036) (lf 221195)) (node (lf 127005875298467) (lf 123158993305624) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532526851584983048) (lf 1867980) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449747505) (lf 999913472794427400) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 963856091224653852) (lf 8560172060188781084734) (lf 1204243)) (node (lf 106114751783085) (lf 1026937273742688284) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933443) (lf 134704133701640) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 675621310113693716) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 963875882433953856) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297269) (lf 1026926280236859444) (lf 136901614297269) (lf 136901614297269)) (node (lf 999920078253801626) (lf 1103509464806129726) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 8781587009179482718228) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793625) (lf 1867787) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744825) (lf 9371981917422762115126) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 96760244731912) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 882806692369694746) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1044928579017981984) (lf 1597573)) (node (lf 11208532131) (lf 981870486713761816) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1035953271506518080) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 101166210138120) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7526974222789667537028) (lf 1105931) (lf 909818389160575014) (lf 7526974222789667537028)) (node (lf 11745468587) (lf 1144034160575987736) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 123159664394326) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 15302230151) (lf 1071984262045827142) (lf 29139004465171)) (node (lf 1466515) (lf 1144039660147687452) (lf 1466515) (lf 1466515)) (node (lf 186922681532436) (lf 134700241305622) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249067257) (lf 882786895388737556) (lf 17249067257) (lf 17249067257))) (node (node (lf 1286173) (lf 589835) (lf 1286173) (lf 1286173)) (node (lf 103366039781530) (lf 9371909858729212428340) (lf 103366039781530) (lf 103366039781530)) (node (lf 69825364451415) (lf 765688905285599240) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 738672806958759958) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 936856480001851424) (lf 4630585349)) (node (lf 15369281699) (lf 98960878764056) (lf 15369281699) (lf 15369281699)) (node (lf 954875284410613892) (lf 14362001480) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 1044931877552914440) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 13690404875) (lf 7674728336952530599984) (lf 1302673)) (node (lf 846773498580074636) (lf 954857689472204828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731147) (lf 1035953273654001760) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 101164465258508) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 981883680853491723) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 15302230088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038163) (lf 1103492970386636836) (lf 14967038163) (lf 14967038163)) (node (lf 3449251) (lf 8560036929110215540756) (lf 3449251) (lf 3449251))) (node (node (lf 121506572181645) (lf 1144030862041055243) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956063) (lf 8043645207327418089526) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612367) (lf 909808493555515400) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195179) (lf 1071957876451164182) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3506545) (lf 8781397866791225835556) (lf 188423)) (node (lf 56628540137507) (lf 125357210992664) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 981901280690258004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452463) (lf 107756837699592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 139646432641035) (lf 114361557975110) (lf 3288473613)) (node (lf 11745452199) (lf 7822284264148849655836) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 134699569741832) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956300009) (lf 1044936278015803404) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 84023517546404981246148614) (lf 981884783385329718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 15033794656) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905995) (lf 1103503966308384816) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 882786895523250196) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 1144034161180262490) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 8486466144289054965814) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 999881586956746760) (lf 15101321437) (lf 15101321437)) (node (lf 3162431) (lf 8560226081394077073430) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1269899) (lf 3359103) (lf 828759099599880230) (lf 1269899)) (node (lf 15637733541) (lf 963886874261880856) (lf 15637733541) (lf 15637733541)) (node (lf 1486230763019452426) (lf 17047322750) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7047094321) (lf 1071984262045827080) (lf 7047094321) (lf 7047094321))) (node (node (lf 5570207763) (lf 1008892084880637963) (lf 8560226103384309628990) (lf 5570207763)) (node (lf 106114751766673) (lf 9371900838335818137628) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151123) (lf 1103472078054785036) (lf 5839151123) (lf 5839151123)) (node (lf 2089087) (lf 828744804740546580) (lf 2089087) (lf 2089087))) (node (node (lf 1261025489527685128) (lf 1008911876090232843) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526453) (lf 1035926877187407924) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 1103509465208782916) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 828747003898052630) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777233) (lf 15435874315) (lf 53328528777233) (lf 53328528777233)) (node (lf 869299194305118384) (lf 1116998268757803072) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425509) (lf 4697882632) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 882790194058133530) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p38357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19aa132c06104c91d9e069926281731d9c05c529781e6132406b473d8e7a022a3b8c8570ee14a5603c9216a5271ff43a4473980ba01ec39c9276a5231e2c3ff528f882612028fdd1fb017145de1659176900303cc40051fd8ffe204643d88109003020416b80d6891f020c2474765817247f40ae476181721d843b2887910d21d24400806f000e115a944c0b90ec21d9443c88690e92200494484568927020c249528d80ce0b6406b528b88de137a941c1d900ee4a0a944c00700e14a1e26882e70ccd4a161a391e0a5070404940c347242d49fe01c808aa4fb1d343e0527b81ca12ec9345277896601742099276a4f3017493bc46908b149d607284c10c2a49a28ecd1d9017149ce17186668ed71dac05c527181721d8443c874900e149be294855aa4db01740bb815ca4d71d3440e526988d61cd602e8734a4cf1d8405c5265a3aa099292ad2550171498e068866690c721f4431868ca4c3088415f525b80ba496a92fc74d0f914976071807380ba01ca92dc03d00d949660bb80e3058a478292bc60f0cd5480e02e91f2a3c3017490188430f72098c007800523c1480e02e87510efa480a8fdd1fb04d149563b387e390ae1f8a8f2c0b923ca083a929c7790f1947ae00a80b923d61cc23e1c8430f85494606a84eca49f01940f5854502d549360839220900f1f9c403473d8e7a02e23b1c763017147b605c91ed0309492e91f83eea493486c10452478e9a1d62922c4fb0b2a159214dc0790535490e41087e70ebd1d763e188430eb9490635785970e89481e03e80ef0562481a91fc86f0fd948f691d8a491726048c569523ba47604840948afaa4772a240958a268e6f210c39b523989ea47423a1c743105513be27785d8a46f1abc36c5235910620e643e883890df21c443747698ed202e2919c835109e2222412c87d104948c60b98326a45f470c192522d8d721664383522b8fae1fcc43b86daa4530ba4913c4cb0ccd21fe440887f23891db63b6887b0e95489626580d6a44713442e6522180ca07a41a981688f7b21e43de521f84321874135521d817247ec8bb47b590d21ed290dc7a30e9b21a43a6521983420822909c0612425485e02f80b923fa058a90ad1c30db1484e01d806c8eaf21ec3ab5207809e027214ec07900c20864903829d0f66484643d87bea3f747ec3da520f80c2481a8fbc1cf03461ec605c80890e7b1d8443c87548e73201c05c873d0ed51cbe3d887b90e5e1ce43a4880523ed48363b280b88e6b02e43b087650e5e1cd43a4880123ef47dc038520b90d22002904c7b910862012903c21904c94816209853508bd480e036800302b5021e04382f30eae1f1e43d87c6a403020c26380d6a3ff47f405c51f9a3f202e23bcc8690ef147f63bc91fb90d21d928fcc76722b6056a3e6c7390f9947de00384588eeb21e43ba51f580be00f4071817723e701b442dc0b910b61d223c7c8570f1d47768ee87b0a3e3075c0ad51ef90f21ec23c5c87b0f151ff643c87fca3db1e2c8f5c87b0ec547a63c788571029479e3cf820aa3b347643b451e590b61e7a8f1c10702d11dee3bd88570f6d47860ad806d23bf1dd48eec8790e91476e43d876ca2ab020c8aa51d984c6475e39c87b8a3ab1ee405c87390ed145de10c826290b721e43b047418e82216a89bd1370dad44ee12691668fbb1abc89d474589b6191c8bb422b8e8a1f72114c22904561a8a8e9c4db0bad474628c91cf90561b6c3a1c74310e9473635791c50e8f1d1c43f51cb83fa17628e4c091095d471e35886450dad47163578706a38721b43e8c87d0fa1470643686daa3731aac8dc473f90de1cfc3f683ea8e8f1d1c43586daa37f0bb41f551bd89e614628ddc6bd08a214e28dcc30f067546de08d8326a36b1a2c19351b38d5e1b6a8d8c225006946be10085d8a35b209c28c51ab909a1d0c3f783eca35313d42b251a78d761c1a8d2c20707d91f6644087d88fa71f4c1f6873f0fd9468e43f88810f9d46861838326a33f160437e519d8caa114488c519b82ae0d328ccc799104f21c44134837906e22043ca51978d821c5a3c2c7430f0946564119193910220da8c8c73f0fb60d328c7c823105f2204417518d87360e7418e82a4a317461435151898f32461e43887d2a30b00bc01885faa30708bc17182a4a3031afc8bfc1570a7545f61d786fc85e30bc410183eea2f70b7c15251798b1610d425351778dae45d62eb84ef90de21c442544e589ca030c27746058d4e18128b9c71f0ddd0d2e35d83bb069545c62798516a2df006c018843e8447088c110839ea2db0e6c1cf808104420b84152516b879e0e6a8b4c32f021605028b3c6ab06fe0eac19c5165820e05028b1c3a7073d1f7e43c87dea2c31c8c8afc3ad0df94576401915b90ae1dea8acc3a506220ce28abc0c9019e00d2112c223044a1a8a8aac4cd0925454e376855aa2a3134406b514f8b0e12aa41fc879107d45360838142a297161c2575149899213b22f3c2dd0cd117862f385e10df9451e26484ed017e17328a2c6ab049a18322e5c083083645122e3c5cb01a6171a8a2c495098e122a8a1c257048600d28a0c58f076a1bf289fc58f0df944f62c386fca2771b6489cc705226f21ac89ac88110fd44ce35986daa263045c0ce512f8d6a1b6a896c5050a0e00d2895c22705be09e2894c59509f6158a639c4db18e5) (ReplayFast.packedGroup 6 0xc441cf456b8b3e15aa9cec5030a554e6e129833ea73310d429553978da6151a9cac6d306d54e4e1d5824d06814e4618383bb06994e3e34e86070c0a015c20e843ea71b0eac37e433d861e0cf29c5c4350c154e261db839aa70f160c9c153859092175a9c1c1950ae94e062fa8034a6ff165c2b3537d80ee01ec9a9937b89ea46b441d5379840e17729b9d373064d4dde09d852aa6eb17d42f98034a6e71a1436d537189aa175a9b7c5190236072a9b6c5030ae54dae34c8572a6d31a9c37e5367874e1bf291fd23f07d94d9609e833ea6c70ba43325361825606c29afc2fb08014d769ab8798a6b701dc03a8201035d4d6641d935790de1b6a9aac4cf0cc94d4e27a8568a6a31b2c38e534f80c2201490591d7269b48340058264a69701ec25f880ea693014404f5347891e124c20d914aa68b1d5c3ff5343882611ac9a0c459266f4a4c0384e35a66e38d416a8e40a67f017c29a886122ba058a99ec1a701114cee16383e907814ce616383e90ed21f941e0533785920b1c72e53358b12072a999c03f08ca1164998d29300dd4cbe2be8587033a006c04f532d85ba4cae2658664a65301fc2da85af01ae008c0ce45b98b724c9e2848572a64b15b489853238a8215ca990c1e302d14c7e1f481d324914c760ee834702b54c6e165821903864c663a487bd05354c5e3018440a62b14242be85ab0ae54c4e3a480708e6f1cdc13251d980ee018416881d923b14c462fd86a2a61f1aac37e530d8b1a1bf2985c0d10cc94c2616d8302a60f201c22b51ed80f20b348f6530582864c0e1d98338a6030d1c07c91770ef6056a97fd27b087d4bf60a3858d038d4bee109925b23ba098a97cc6970ddd4bde1878338a5eb12dc40752f380ca07a406b43fb87f61bf2978c6cb0e4216cc38c52ef807211bc976c06f25d7491c04452e983d605a2973c2dd06054b961598302a5b70f941d492daa5c7036c01c806ca5c3162c37e52df81de0ac418152dd87ca4b6e18b839e879b0f3406b52d985b607b494b515183da45423e0c21505361f0411b52d7881a115a950c1e900ca4a8296ac20b25a702243ab87a0a5a349ec22152cf8072068c92452c989a24b22966c36306be1a8a8a8c2e922a11dbe3b78758a597486c10552c98e264af2963c3250fa21fac1f552c5856a1bf2961c0f1037e128c04f43f787ee1bf2960c03308814afe29a8162a3cf203c8f352bd85d219a295dc02f04b14ae62f184eca56f067c0a452b582ba494c0c352b383d24ac62a2816ea55f1c4c2e852ad844a0962955c74d00e14aa63018296a54f1aac3528386a54b1c4c17483e4a537011c11b48358c06110a3fac8350fe947c63ba91f0a51f1d34039528b8e9a01b293ed27d00d94a0e8ef806ca4ff1fc41f6527b883e1074351527983b6203a93ac06d23be47c2936c7210d9616cc38a52678fb21f3a3e0c7ab0f81499642285d6a4b30b1490fc0df0086021a902c16b0da60da21b7c7b504c50d9e1b3869b06dd47ee9048458810f01d4043473d80ea1cf28fbc06124c947d603091fa910303748fb487d80f649ea43dc2c524e91ce625d87388e5f018c397487983a247d2438c0e7251521a603d928e90cf0b44941486580c6487a430c4bd240921760e8929a90af0744936485583a24962429c4b524f1213e03a927e853b0b2c14e407180ba01c2036c05d00d901be02e806e830b01dc0c2426380c2098a045c0750115061e03b8186831301dc0c4445b80c6116a22cc06308b111fe03d847e88af018c22b445f80c6117a22ec06308b9099e030826684d70184135426980c209a20b1c05f02c5057602f815c82bf017c0af416180be05820adc05f02b5022603a8088811b01d4046448180f61202426c87110a520ce43888328fb721c43ed478390e21e0a3cbc87d0f2d1cce43487328f5721a43d5476f90d21dba407c87924cd1cb643c872c8fe721e440747f18fe61fc23ebc7f30fad1e763f9879c8f0f1fcc3c34845909e213241ac84f106920ae427882a9017213c405479b909e1e6a421c85d10a9202642e88088e77220439d4419910210623f3c7e7108920863f388208ff71f9c3fd47af90861eba420c85710811e9642b87a48e6321ec39847f990f61fe23d4c87b0f511a36433868c8feb2194346473b90c21a3220cc7f50831005639d80148e671ccc00a47318e620052396c72d00294926071805d249145de0309176a3e3040402f91f0a53f073c94f51838102460a8bdc08122f545ce3529172a2d3014c8b4448b8106122a051c07d0145028603e80a08c0f1a9c303433d8d560cf219fc6ab067d1236041848c8923020c248427980ce09e2152c081054905a6032816882df01940b7417180ca05c204fc07d013d027603e809c82db01940b6416b80ca05aa306c6a70c19182635386088c171a9c305452b8d5214aa19dc6ab06750d06355834086731aac19c46ef8d4a1bba898c07f2261067603f819ca2b31aac8ac512b80ce44aa951c7210df94a861749224a493492403651e380ca478a94fc07701f606840c25213894213a20e1c0e5242507060e186fb03814a761d882b68f8f0b1c07483e905e51efe3e387bea4ab49541e348178ef21f823f2c8430fc9101e37986fb08010ffe20386f507fd1ee63f388168f1321e43c44737802a1cdc3dc529b81f205cc0ad529980fe079c94b526385c6)) (q (ReplayFast.packedGroup 6 0x36e24b1c963040e25424dac159017a033c0fcc4ed1c050566a55837d0d821bb4a2d838300ce538c0ac88cf116a22cca7388ae82b352ac37683830d82516c1be815929c626d40fc899712a6535c49654e98fa20c9a4dac067126626d44ab897329cf176c183884910a21f443f8832507de539611982ed0525538e0fc94ab0d821bb4a2d94df932e22e4103896e83f3008c00b94ab070605640a386c10dda516c1be85530a5a537c0fc94d8a9c30d1c81d41f9817a033c03384ed03f25244823861520a907e606780bd09da019c03280e329ba233c44688b5116607e432190a7222e3f7c7ba8261089e03e43b254df819e02f40328027002e52c422184ed11a6536ca6ec17702f23c12a6dd03f08e24152a6cc9e511ae260c4a18967136e081ca6bc3070252176c19394d5a30e212a0acc0bd0d8252ac376945b06fa033c2a584ed02b143fe4e2820712ed056603290ff02b2265c45c896f12a6264c10381571f2d43fe03380652246429c88b8fdf20aa05dc45994b9068e18ec38990fe82b31454032846b08e23f4c823910301c605dc29488cf116a22cc4638f670402056401d876d825e1db403654d39fa611ac7ef54d1a962110aa67c4511bb153360948db2a997235ca64d4b111a5531e1d9913ea98b0f3c1d18404a8db51aca3654c38b061bf2a60c60d11a552fe033806507b60c5c1b854bd918226d41038972a95752ac2a586c122e6033c05e864d09da437ca5994b8a97701947db8e4702ee40b2a5cc8d71172114446354b784a64e869d08338a96b019c032830f06d952ae3609173004e005c3278443019e02f4276806729564232a59c0651f72392c0bb9030a963019ca57c5f10c7152b63278442a957392c86f80cf019a4354232864d1336187433290eea95343aca53c0cf017a13b2a52c1292379528e3a7880308d2115c003806ea677074c99d54a1a3be0582a4fc2c523ed52763978264a9371a743508230a9330a94a4bc317292b0e9c1cd549385a60992955c4df25562072a48d01508d2405aa47c0c301825236389866aa917126c20d848aa913102c206848b09363982a43c6cd0e2d521604e80a129070ea489f54818ac20622a3fc1d70202058aa3ec05f03be1da2a3dc50b28f3108c3515477859609aaa3ac2d90552089c1524e578dfe1c4c72b83e9078551ce2c084850b714ad60eb8101034205cc95a523fa47e1b72a38c4e30bd951be267842309194f0e1d193c2948b29145678a2302522bda567c12102562a12522ca45159e048c5c7546d914a230409588aea8d751ac471812911e151ae0918121126551a6032816b0052035aa33c565106f20dc0d7546587461bf2a31c6c90e29518628086d30d45457e394915ea8671a0c3429432a8bf16242f654298d9a0f44a14545d8a12151aa2dc38528954e8e303860500ae4e8aa2cc5eb2295515e18a8137067d158e2cb8562a8ab0ed404d82baa8a70eec1f640a380a2028aa28ce1f289f421c2329088a89b1b0ca25c7270ddd0ae615c8924a89301f4040825305790ae603e808105f6091415c54478106511603e914ea887048c8de543f87560ce2254d43f09515106041807f0b0615da967c1cf259d50fe06480bb09d9508606480bb010601f4a10543d8e461bf2a1dc58f095550e678e8f0d03463a3a473c57d11cd50de094922ba4560c9a49bc249057123d61838121064d239e041807f0b5e15da462c4f50a3122c6041807f0afe50b2454c8a911ce22c409588c491cf048c0908936915322a4473812911e9466e35f919aa31f1afc0ab81230a76463c28c54358d521bf2a19c51928630c9ca17c7d710594bf603e8029003201fc97e81c0a85b140c2bc542b80fa020415e54298e461c62312c6250d454d0e25d9342a84f020c03f85090b7615eaa12c2fb0575508e35a9422a32346444425423869a1b6c1158876a71b1aac9c6542189da12aaa0fc5970ac950763a185189d77069c0d08ebaa7770eb49dd541b8df61022a0cd1df02b5505e02880a0a82b08b411786a2a8271bd4378831d28231a8c117839ea81f165441c88490bb14e9e9d383b5013d47f625d841308be47f4240540d80c2084c396540b897e104c30e845ea813187422e540782021d92a02c48d092616040a5540380f612f4407540185a2078490653ff81be03a46cd53fd8d6e1c129fdc10103ae017c3b1920d242e1cc43da845304d521fe43f886aa70714249c153f9a47e44ba9fbc5890d4a1c949fac3a90df94cc69988456a7e748d42b253f1896a11a499b845ca7df158424053ed80a6051a9f5c7250df94fa60eb810103094f9e2a58146a7cb4a2c3ac53e3a50605729f0c28b1cf14f7e07c81011d054f76398874a8ecb017c3b253db84320a6a9ecc05700694f5e3908714a7ab17dc9e9c6d10d454f4606180c10e26199a3dfc2c305e61efc14d53cf8586085414d53cd8986184422c53cb83c6043c0b851ff83a247fc0b053c9861e0ecc19d53c78a9210fa9e2d1870fd94f0e1e4831707314f062c7809b03954efe89a8702a77b17644228888a7770bec20453b9848a0ce29dbc7270df94ed63579238829714242ba41458296006c0a253b38f2e21229d8c69d0c094ebe17083e4a75b03c427553ab8c9e1812223c09b057d10f621e801f088d4ea6327860ca74f03c405053a580a2126c9d1c41b087d4e8634f860aa73f) (q (ReplayFast.packedGroup 6 0x156c2949518aa433ed40bb902aaa3f45d436e551d88e2546e23290e2aa33529ca8bd0df2a2b119486a4835804e005c41a5513801a117aa88c1bd0139541e0118017036e0e940a453e58a5a15427f3c03927ca0222397c1a70e5d3ade75b8fe7034a3b0275bc1a703423adaa80c68b0d0a14e2a7fc77502b553960938558a95b1acc36e86fd10da21ac19987d1105e22bc193868b0a7152a67e381772079501e0328f9502ea3c829ccc5010b164e629f3c6af0e0547fe1a382d123fd4f060338e2505a60b4473887131ca945ce21a88d29fc3026c2574f9d8ca20a34145860f1c6e384472cc213293d278e06680cb06860f9472c499b83ae501a4cbc0cb0046520c0ce4995819a032c1f883e49127016c1a382d1112647fa4c8c6a928c922e63b78daf1b2a068c6d6476f8ede366c0d28de48edf069c0d08d988e5f02243b7812e824f056409386ed0e5e264445c846908c2391429494ef29e922e637694bb1171264601380171322391ca5694fc9323009c00b846908c254024b1d4fd1c8d1cbe093864f1331049e4f1815900ce0194a83872f0a5a1b142a58f9d12c64f044cb94df132217644248847104a44d44cd80e71fc245cca7285bb132a23140ba81271f363e547c5861527e13f864d093e7234d266ea6f899712de032c03380651fc2381c6fa8dff1b9618541a394a913354f0601180172a165424a8681731282051c1c190ff9c8e119c727496392a6258ca859508928337142338dbc8e5f541c87f872f1282055c4a98f9d86fa4f024a0d0ff13251cbe4a090ff13c60564a6f80e7019e032c03380651f323e6c7ca8f8b0b9e12d430a872f26823e741325341802600149a04f9d85a60b447ce87131f21250687f89e300ca2504a6f8dca928343fca83894102ae264aa54d4a91bf5250687f80cb019e53fc70289410b9e53b48b954ffa1fe278ca6f50ff8196278ca838159019e53fc4a085cf22e6542ca8490ff2a1a055c1be8962aa1f1c4c1b8550d80ca37842338dd8aa17019423984691fae05dc82555099c0e119c6ff550791720562a82c6c122e5260e1d48982aa0710b43fc874a93c705644f188b9a9ea22e2a80d4ad1c8953dea7b846908de3d7aa7bcdbd08c236eaa77c06529dd278ea7b864f13c6056432784db1331053e0a9814f23d553f6234846f21a14d169a28088a9ef53dca25c6c706f6512aa7bc72729ee0e14a7e54ffa9f6446c2398e6ca9fb0564377894121c253ee23484671cf953e623490e0a9ef254ca7b806528b60e144a08fbaa9ef055c4c986c528b553d626d88cea9e7496c3a48261101d52d6363837729694b1e18392c6a667103499954a9a54a18ea8cfc3b706e1250606780cb0d8a25027f0c2071c09250636085ce82b3033c065806502b225047f085cf0a96467ca5494e729df533ca778db700ca53c60b98dd4a9df0194a678df8a9cf008c00b81430766051aa67d4cf02ee05e477f54cf9e3a05d47c754a982b2250406580cf1fc2173c2a5919f017a533c27694a8a9b709ac3bd81629203250ca638900a9531bb403283852952380ca69cddd02e63702a67c023002e0ccc0a354a980ca008c00b94d31f2e05d4a668f24a33f033c06585cd0b9e152c2a186a529ce1bb437594a9070a467c0338027002e10fca6794d320aa411c80b94db0c2a266ca5889a8a9a701940bb94d329bd533e7018e791cd6398423194dea953033c05e919f09cd3f864a094cf295253bc37586ed0a961a947f094d90a4e1bf2a77c6ed0a96008c00b8fe11cda39f470294d90a520ccc731814108c60ebca6f4fe1a9de0e147f054ef82ee415c824846b1326055ca76c37d12a553ae0bb9032a99f533ca5454e7819e02f427694b2a99f250435280cf017a008c00b86ed0dd6539473b94d9299e139aa72c3850046005c7f094cd29c53f860328fe11faa3e6423594dea9c705d40bb8f26a9b301946ef8e0502e6370a72cc0651bbe0d1c72c54d79c9a3eec0ba8f52a99f050ca638146a99b0e0c0a349419282056446788dd29831adc2eb8847226a52ae32a87029283250446b864911a54efe9df8846a7cf26841dd896e9283056446788dd12824f0445994ab0e4e52f41db93e6a97b0e8c20154ab9166233c0ac88dd116a0eec9f3d1a724cb499444453c180ce019436389b5862e0db24a0c15911ba1b944a0498187d61fc4445494180ce0e0ca2d837d115e22d4459830707761aec383888311161f443f8832529ca0faa0acc6c10e3e52ac376838328b60df44da8159119e22d445988af040222944a0854b0b1a26042eb49c5876a4f024c0c307019e032c033884910a21f443f88327064a046c119829305da0fac1db87190b920ea44c04941915e0c1c0118017028e23042eb88490fa20c941d489411196260e2c18981832a07124a0c233104a13d428b8427298105664da815929560df436086ed28b60e0c0338023002e258c4c082071282260c4e28147297a538ca6b812929b2370c389863a938b033c05e80650a9627140ab84ed1bb9260e03380650046005c6e7817302ae36cc9f389c493031b04a5586ed28b60df44da896302b20e0c0338023002e24a44c08983299e051ca5e94e32999533e032854b12ee25bc0ab94cea9c7008c00b8147297a04a46de86151b892606a5586c10dda516ca588980a9af01940118017028e52f40948dab068e) (ReplayFast.packedGroup 6 0x11a481f4f13804e005c7898f2720823d6e2948f629e4f17ac7934f139e260194011801701c63d6c88290e11faa14a40e8814702860cd40cf8f3320e93d6e0718f1300ce0194234846b1eb617a42f590530a92153c29488c7111a236c8878fcb21ae426c228844d0d6614c436b886b2a32549c1629079851a4302829cf6f1afa3f9ea7386fc9edf009c00b8f639bde10fa7adc0e300ca008c00b910b1fba448c29481d1106a050c83c819f1e674b2c92d4f1380ca009c01180171e2614a4221843f028e050c35394c70bd6179479381771faa11a47ee4f27a0a611a48244f1380ca3c4c23494a89e273c4c7e48177207d3c4e2f18fcb02ee4102783d0d50bc6435a6e1c0e90fc536e619986fc92fb25f436e4dad815e279a48dc3b51235187e43687d12341105630f84151b7a019478180af119e05dc790461f882a36f430f8f6708e611bca7b80651e063c840bb88bd1b7a01947818f691e4205dc7b58f4d0dda236c8b98557118216cc46e923712fb21b4412851e8c3f10547b485e3294d105606780bd082a11a4235861f1eea4ae47bc461f882a02bc30f94a708d2019478288cf02ee3c9230fc41508ca11ac23480650c3e25f42f18f510dda3c9407194dd00ce3cec0328f05118e223446d84510a6214dc22686d710d65464a9382d305a23ddc7ad87dd2a5d344606780cb017a008c0ce83a924264cd24fdc64b088525f668880651ee63c1c7b185e90bd63c9ca7180e313d612544be8f6f1e2612ec20989970aba15cc2408521102620d43a6925b1e6527ae06780bd09d125f607184a11d36219e0d18fe68c3f3444033806500b6009c00b85490c3e3dcc79e8f071ec617ac9e388351e4e538c24a8f3301c6496c44693151ede00f4109874b132e104c78981010e61187e2a4852d1a22019401380170b56178c7828f61106a10fc2f28f31132e3c9478880e329ba040492d91df10ad10564fd84150a9a049a20ac9fb1b8602bc29680671b6601946d58ce11b6e009c00b853f0a8610542d985ab0bbe178c2f28daf1b82074407594f7128212d49e39535132e1bf46d680770202219c90b8db90686265220ac0671b6601946d58db70196016c44d88cf13d6529c6e08941096a119ca9a94c92a72547c3b48dc70f9a475c20a861f0dae21d43c28181051a36d41458db12a7a084c4be826307d20d0c9528db8aa7b0f9c1794415913610544f2553981d636baa64c0651b5607446d744159b6e54d40338db300ca36ac670805b2a3e10546e383050c4927ee6e194e500ce36cc0328dab1b6e033c6d781d10bc63704a7b8941096a119c07586ed29921144298853713f654d4a93807500f601dc6ca8dbf1b5a15bca45553580ce36cc162828d1b6927ee6db86ed00ce36cc10995191b6221ac30186d713f5549e0e891f6aa33087410d873aa993019c6d980651b56016c44c89cf2a3e53241688347241a485c90580110206041422f861f0c365462a64d4c91b8d1056906920b08be004420b8415242e0d24a8c551f8c3a0b4c906920b08be004420b8415242e0d241a295198dae1cec43554c99b721f7438989d08c771d0c36b40af819e02f42e984db0c7602bc9f0c4ed1b81395e401920b22b64834004815c815f174c31d84db019e02f405784ed1cd502be26d863b015e395c09380cf017a13b470a926f1cc2118c9f051c788c6398272bc0cf017a18ec26d84ed1c95176e46d86db238e1b7435688d70c7e5322057c63b09b6049c05785db109621bc3c181812a3218fc2318e570c2a236c46b86db11a61ab4a5855198c76049c26d80af0bb6212c3c1818110de1b7446d40af8c76033c05e84ed015d39ce2f886069caf019c9378e2293e719144f94def8046005c0a38da782861aaca63488f8dba11ec405c80b10e902be26d8e771c96049c9378e61081a012c2318e79111e02bc1468e3a815f01946ee81d100ce389c10980e9015e1f8a447c07500ee22346d38def03fa06d444747e3858a016c3b18769293e1cc48eb861f0c36040c08282630e76053c43586d711b502be0338e27058a01946ee81d1019e032c02d80af0986113c25d8e7b04ca39cc3d987b70e621f8c0808def0ade395c2e6463b89b6049c03380652a3218eca93926f2a6a547c232953901c6529c84c8fc9042605dc92d888d0e920a348f790bf058a21e42278264aa7701dc4405539824e49bca9bc0cf017a13b481f551f819e02f4a8f84ed208d547e31f8127019e02f403284ed1fa605dca8f88daaa6b5464a9384db2a6a119414580cf017a13b483955358c76049c93784db019e02f4a9a95190516549aa9ac4ed20dd54ce40887b2aa630b4494255278c76136ca93953108e2049c06780bd24de13b48815531819e02f42769116aa4f136c06780bd08ca11aca9384ed221954be38988dcaa4f18ec093926e8c77136c06780bd2a4e18ec235952d89da3dd2a95c7d1065118ee26d80cf017a54aa31bc63b0d2e18daa93c4db019e02f4a93952b89da3d9aa93d51909b6529ca93952985163cc2a93d52500ce3cec01e8f7300ca0b14a9383e701ca0bcc3e4874d1e4a5374036552780ce3cec16280e50426019478280cb1e4a53740e8885524b64a141a187491eb647bc95282650c3a3ddaa92c28d1e89344601380170d521a9c2218d10aa4700e48f9551989b6033c05e951909da3d42a8cc4db024e)))) (q (q (ReplayFast.packedGroup 6 0x4143948023028e110c21386af0db248e4439886b12e6202489a847708ea542c3258375136e255c92ac65507764ff231dc8c111b6237428f86af0c8e18ea7b7c0af294e17ac92a85291edd49562f481030bd61bf40328dbd1e063c840bb925511794ade06580230752067292acdbd00ca3c0c0ef849509423d9474a807b097a47547878dbd01c6019478180671e72033405e805b07460e9c1c583031eb23d041a39338a3ab05dc8ea4d11a4de1bac08248678206033c05e8027002e495495b94ad087e12846888f4d1db6219c27654c7905a1f5c19448679c8e036c2f594bb205a1bf4a8388671ff1344668892b7295a529ca5fc5eb1edd344695b8027002e52b421f8495015e033c05e80651dfe3d3c29a84ed29de231c98a8d11119652ce2b08f0ca95b4adc05780650a523d3477f85351e3a019477f8db7019e02f40bb88c70a9213b295bd2b70a524f066db8f4d08d23d4295bc0af00ce019402d92b709824f047258fb9211a11ac0ef853521da20d483394b3206200f4071806d0e921ff43ba816110ae002400894f308bd4f0605792b7002e49542c98065004611a487f8db7106a4f042f686f50dce051c2ab923106714f069e08f6ea9531dfc3f385a6a56f02bc7a690df205a175495b53c18dce156a95bce4729764adc81652558de614949e092551ede3d329e0c5250de63dbc6db5255804e005c292843f0de6040c2c089970932163c24f86fb015e164c032802308d211ac7a88fb921ce3ff487681490a6a158441a8339138248c6350869b0a8d483e3a18516a3ab038c4334fe7819a032c394872107c93d6e07282c5101e1d943a4800300d93ccea8f87dc9cd3360c2378d789c7b008c00b83b1076a050270bc21923ed36b6165920e93c70b140e8805b068e0fa4131889523a921fe43f923692db161c21f4415858a084c20a495f817a005ca8844158e7a022c22787590f6a09921a4c6b5242a4682081c027002e1aa43538442815f36b420a80af0206178c2f485eb1c9a33e430c41058a5237ba081c0af1b5a1054033806500b6009c00b8103020a0d2473b8e4d1cfa38a46ef8461096a1bb47318529087e0a2c2ab8def1c2e14b439487210426278c70281d101d60a3471e82c504c61edc3da915b241a00240b14349882a36b405781030bbe17941a48461004e005c83a8f5b1c89186625c86fc8823008c00b86ab082112e60118017218110463548146869336b42f285df082a02bc011801719ee4c3c7254345832a0c5c1cd4105804e005c23384631cc239dc294843f0bca37ba081c0af1b5a105401380171cd639b42f2810308da3d6c72f4103820a040c0578e471cde1bb473680651bb2033c065852d0ba2281c35986d710d620bc29c84fb1196055c27e895e820b02bc7238e6f0dda36b473685e50bbe10546798105139e15247f34105820602bc7238e6f0dda36b47368dff01d610540338e2500ca376406780cb00b604141a18349068a0d1c36b8e5510da21cc4358825101244d423b91c512da174444c88c727821c4c3888e710972186443184111cd20cd4709804b0426053a734c3cf070d186603385ef0c3218f44e6496d8a9216cc4de88c513bd041672380cf019a032c0118017020a39544b685d10a92051c1ba837f07c925b62d98711297e256a082ce47076e04142d9895b09fb1b34a5f4105819e032c03380650046005c2e885490a86051c196837112ae25b49da895e820702bc7238e6f0dda36b47368dff01d601946ec81d100ce389402d85af0b5639a427e89cf13a21abc91b886d10d644d4383870305a20d1c25c9217241a003c08181050f6a218c30c826a89fb02bc0328dd900ce38947238dad1cda37fc0e880eb1cde1bb42d785ab1e2615740a8815709fa25ac799898903f62414146828b1c72384c162821304c61ecc0ca878b031237aa799c3791c8d13f605780651bb2019c71284151c8e36b47368dff03a203ac73786ed0b5e16ac78985570a52397c35986d710da21ac3e89135105e540429c84fd1cde019c7128e471e660b141468e389e6701946ec81571cda36b42d78e47082a3ccc383896d24aa48c44a75255827a0dcc48481fb13153cce0328dd902ae05447368e6901d6074420a805b1e66135c92a4f339cda39a4075870309723cca734c07b00ee39a42b78dea9e6701946ec81d100ce3894723805b241a02e43c78f33066a384c02582130e653cce2ae80651bb2074401180170282067c0c381951bd53c4e02d888d11b6231c46e86b3246e21ac89a882f0e0e1c0c29c82d1068e12e427f91f8815f36b420a80af00ce0194789846f08e2119479986a90a92153c2c294a9222a42847e9904701c605dc0e888db118e1acc36b886b226a20bc29c84fb119616bc46e95310e0d52a603285e30bd643847ea904902ee236ca5688c69e67119423784271e66178c2f485eb1b0a3f9a799c0650046005ca8b8fd3028e050c8238335033e038c0bb81d11e6641ca95bc01701c6019c032802308d211cc7db90e32112074441a9065007a084c92d874b0e9e1ea43d2823904160c8495b4f139b5a02bc20a8f130bca178c013801729523d6ca7e90d4a95310546d680af1e2617942ef90758046005c83a86a9261f1bf4860c3330752050283ac023002e539c9878146a0a7038c0328fc920de07447994f63a06211a48164f27a07a) (q (ReplayFast.packedGroup 6 0x10fc2948239128211a42358f091eea14d427393c7118e05dc7944941804e005c21f85290a4a110408180cf017a019c0328dab1b6625046e285351b82185427393c70a9e17ac4e686fd105352c42f883a30da2181c12683868473009c00b8105087e14a40578687019e02f40328239139e11a427488291e09273e11c8017004e041421f85290d0e02bc0328dab105314d44d24239802e009c08284410c06219c376843f0a5214942908687020602bc2c980cf019a02f403285490a8e139c36786d30d9608e41c383fb0cd220a46e08db50cee371a414c4c100ce01942348f051e763cc47a28f7703be084c072863b858a187444e91f6847302bc2c98065004e005c082843f0a42151c34d85290882180c0bec3a5067d041643388290a52008c00b8147066a009c22180af0b26273c30386ed0aae49bc3438427020a1c8444f82391c6a18ec0be8e211b6138d603281d503be372a710c17d105214a44338023002e051c19a8027088602bc2c989cf0c0e1bb49378105113e08e439094bf0d0e192c71080cf019a19a472e861d1c6a280a72ece7b01d63822710c0671c4e03ac6fa4db18e520a34390852d0ba6008c00b8147066a130406780cd00ce016c6d8876b0fce169c325866906ea3f9c71a8e5d0c3a1c047104e5d80ce01947168de31c3639047048e5d0426278a71aca01276a26da6d8c7210046005c0a38db106ea3f9a6d8c28d019e033471a864b0cd105f60578687098220a42948023002e219c0a18147066a009c2218593139e181c376926f0aae14b431f81050e420a3444f82391b62174c21380cf019a019402d89b113ba1b74436887310ea209440487850a3611ec0be84f109ba077c2a385a30d9e1b4c42086691fce38d405c4db18b1e164c9c142398d0e11a44338829004614a400b8147066a009c22180af0b26273c30386ed24de04141468721297e0c84260842700ce019402d8db101c6075431d806902ee3ea47d98fa1058a084c90687ab047136c60578687105214a4011801710ce050c0cf8147066a009c2218593139e181c376926f0ba6155c29694bf051a36c423484c100ce01947cb94911d8640940ef849b0fc6104c8274db188d21304033806500b601d401c80db01121d543ad87a51b623e5ca489025201a36fe0ef84149b63019c032805b03aa082c40781771f520b147d949cf8a52262408286eb0aad20a605786870982219c081806700b620a47b285871df214d44e78db108d63dd479f8495094217ac7b88e9d1e521bf403d80db02ee47548ff8f1507163d726d8c53503be174c26080cf019a019c02d8dc11b663d046e28495094218546df8d951b5e218406e88032416210490685a705a61bfc3338dc6939f02bc343886710523d9477c85350ba61304213863f0dda3bec6e08f4108f612844048d951b5e21cc06e86dd139e3cbc2a488351b613bee43386ed015e1a1c4148ef90a6a077c2608067051a3bec79684a109363cec7a28f6d00f6104c3f14f2d80ce016c74c8e891d1a125474b8e8500f605dc7ad4efb89823be40ef828d0a6a019c02d807501b63bec24a828b1ede3cd478d8f2d1e8605dc92d94f329413dbe06d80391ede05dc036874b0eae022a7b7c06700b63c6420a8f169e87016c78d8f431e5a05dc430929324b53bee8a98f449df301946d58f0508d612847848e811dee075477c828d1df93be60328dab01b600e42358f0900ce3bec02d841505163be27b2c8290d0e02bc0328f650a6a529c7824f65905202bc34384c110ce019c0328f6508d63dbc37694a71e0a3cec0ef93e11d32126c7b68413051a3d1403d87e3858a0394235805b1eb64834034920b0fc6117c007825f242d4f86a5391532a490fee1fe83faa2a7036c01c80671e76016c20a95289edf033c05e952c9ecb033c05e93e0905302bc34384c110ce019423484671b56371429a8829086a3d942e991529ecb3d043018db109ba3cba7a0c07500f6365424d8dbe9e5f019c6d982132a6a01946d581df00b61dac3f385a723ee1bfc06780cd0c1e19543348dc690531a1c234886708ce3714a9a86ed015e01946d5853503be019c6d984c109ba1944307828b269e36c422f8213001a47da343c867015e3dbc3438f671b7a11cc7b589d70dda019478181df096e039c0338f3900b63d04414920d0f6a3d94328860f051609941098f2e9ecb180c79788791e413d066de84731ed601947818f2102ee22f40328f031b7a05dc4eb81df01ce164c02d85811e823a5424d8f650ae6500c2818749106a496c7974f4180ca3c0c6de89d703be12dc073805b00721cf2688c21304c5275e0338f39058a0a347a04829819e01d403d8e9529163d92343c867015e164c0138023002e14a421f810502861bcc37585572706219c0118529002e051c19a8027088602bc2c9843f020a1bac2ab89890c0e18fc6888721084e019431d882913ba277c4d886af0db221b443988251086146c27886870a8e1b3c4eb897d8caa1882414c867004614a400b8147066a009c22180af0b2610fc08286eb0aae2624303863f1a221c842138829137a25f450747438e861b724c4c06512e71a7434b85469053219c01380170a5210fc68881050e521bac01181470886109c4b989bb1312147c4148823101244d423b84752a16192c1ba8a0124aa25aa4b9c867004e005c294843f1a22) (ReplayFast.packedGroup 6 0xccc057859300ca1bb42ad85590a4610442a386cf0d961a1c44e8e711cd617544f2865513dd2276082823911ee0cdc37680af0b26019419985590ab6148c2a386cf0d961a1c208852d1c6a18fc03384c1123e227423085d51c46399c30e89e4913b019c02d8e271cf618744f288d714022274102951e8d0f033c0668668882337f470184611bfd0cde19a8e5f1cd611b47374335913e39942308e78866708e408280af06660cd46ff8dfd00ca257c6e5853508c6381c2f584110d0e164c37e828b066d257e2308e02922701d416280df0ed50cd619982391bf10cce19985d30472041405781d5066a33b46db8e471c8a1304230840d1c9617a425c89131b46257c4d449138ebe016c03a80dd008a1dac16882cb1c8638bc04481a30c330e546f444b99c8e01946ea85350982033c06688070fce117c2d3860f0c3a1bfc3348e50866b0ccc11c8105015e1a1c20883351cbe36f430c8e6f0972273c4d4828b095e0a3415f8912939f01946ec859312be26a42f68e6b0e5212dc075828b051a384c71c8213058a278c72a8fe706860dd41318def0f66067c3c581b527d237aa4d4c5eb0df9257e71e895e8c3311b473585eb0c310cd6082823908220cd24d2c0670d9e18e2208c023002e17a42c28589028623da19ac0af020a08e420886870dfa17ac44f891f0a6a0cd248fc0651bae22ae2308ddc913f119c8e34335815e164c4558989020a08e434384110dfa17ac47b8023002e15240a383350c1626a405785931312041411c86870666104437e85eb11ee008c00b8549028e0cd430581430e521bac26081d5019e033405e914b113e129c7f081b50606052c48f8e612912385471d82130096370a48fc46101d63e7473248ab820a08e434380af08221bf42f587291156269247bd4f71b8122ae4bb88c703f623dc7f089168d0f008c00b86ab0d52051c670441180ca104434384b91b55104623184108d0f22ac198828b0d0e3712455c5350b260cda343c3a91bdd104625c8dba866f0e9c48b89890c16247a199c239020a019c01180171c4a387c6d98e2308c2389c2f485eb2182019c67486fc8473019c0328239082211bc238833321123ce47d390a11a96428c37694a70d0e17ac80a81770dfa38f44554333882200fc2388239015e273c6dc85d30bd217ac6e381d506663d346b386fd13ae37bc19b91589bdf008c00b814093af01947db80e31bdd0cce07185eb0bd2174c0328023002e275c6c38f6b1fae1bf419981411bdf067c4a049d781c617ac2f485d300ca41d46898f030dfa0e9c4a0819f017a005c04e8e9500ca3c0c0bb89d701c6250494281a31eb20e2c7874dc78046005c790902d1a5e4c3a6dcd4a7139f1044238846f04720414057859300ca437c7b38fd3222e077c376828b051a430c34389cf0ab6156429189890a8e182c36786509b630d1c42a49cf858a03940328fd3019a032c82385ed02ee21543948721250a0d0c1f290fa928305dc440d2cb00d91a1e01180170a4e050c2c4855a89f31d240364411847204140578411220611cc343903d21a2441c3769103096e3d7c0328fc70b2605dc46d84f90a5a155c29385ed0e521c8414688b511ba42f43f1c67707d21f72343d10300ca3f1c79385d502ee233a208c0cf017a13b4082823921a23d7c0328fc70046005c81e817708221a1c46d854f29991a1e31f864511ae234c23ac5f10c091046082823900ca3f1c81e817709aa434488384750dda0cb640488db10e61b7211cc10500ca1194196952112820cb4035846b08d2119405784c1020a019c03282391f9242647b0910d03be14d437687e311320a2c146868684730cb4232810500ca08e478081771e3d08e64a085eb0472161c196806908d6119408280af0822220429a86fd1bde38f42a48916910313040328fcd1f2601940338fa50822016c01180170dfa0ccc71e814112be0a340db8ea91f5e3e0403a82c511012506196846908ca0414032953702ee529c7e4432d847211ac2348465015e041406780bd139e0cb4a8b84ed0a6a130427c47439eb6146e14690be865b02bc082846508d211ac11c89cf0a6a130406780bd09f213b47b0810508ca11a423580cf017a02bc2608239139e14d427c84ed221a164c4638989065a250227cc8c703be174c2a6854911b6230436e886d104a146c27c84f502ba168c3f3877e865b10444c4806700ca1b3c2a386390a461bb4196874311b5273e06780bd00ca008c00b8fb51a3a3f2478084ed0b0e17ac4e793f50281273e68e8db8865b008c00b81470aae230419689890d9e146c27886a2847311a42328105015e033c05e8065139e08e446385351b6108e6082846508d2033c05e8065047236c62748fc8847301ac4e782391b621bb42348465015e1304082806703be14d444c828b051a27ac84c8687a0de42fc10986869b6311a408280cf017a13a4a8b49cf88d2119408289cf019e02f42748f60939f02bc2c9852d047211ac234846509820414033806513d643547e490990dda077c3f1855b0a46151c36986cb207e224e02d80e302ee223446d88931e6623724a0c6ed0ca2219e145860a8fc711a4232810500ca3f2486a8023002e174c2a48143028e067c19a903f02ee414a343c7e30896527a11cc46b08d2119408280cf017a13a48864105815e033c05e8065004e005c4338687020a))) (q (ReplayFast.packedGroup 6 0x5c21f84a101123b0244dc067202a135423784731e4e412c41a8db3201517861d481c483e702bc196803b00ce01940bc85e103e6250444d80b303a2074c7db8fa71fa63ec4237847303863f1c7eb87490e961bb48f791db0f5236e428a812f001e03f4131942311b536e603280671f4e20d47cf8db3842608da44dc32d015e05e4071803b00ce01946d990a11fa6430c07c889b038536ce19680af02f2038c01d84db110125b628a812e928307cc19680e3015e00ec032894109b625b46dd8fb692db250426d832d08e607cc05780e3007636ec032828d1fad257e0e89248928307cc2f0832d015e01947e981d101f205e4071803b00da226e4a087490e96174c3ba91db10ae04bc29685150aa507ce2f0832d015e05e407180bd00ce019400b819f034e06840f990a11fa63bac80381d1013a226c90382a920e642c492d821305964c6244dc0651fa6019c85090c31b86070c942874921f61ef41ca93db216107ce05781a7033e0cb40bc80e3017a019c032805b002e11bc2398db311363edc7d38eab1f8e3f5c04f849b051a3f447d88dc300f612cc0e187490ea2203c3e681f305e5226e0cf80af065a11bc2398db3034e257c05e8067002e226c8448ecd212e428c04f809d051a126c840909f00f612cc6dc896d072a417484a82c710f136e6146828b056d226e0e880af033e0cb423784731b66069c0bc80e311363b6c776828d1dae370c9428ee3072a4c6c7684ce18a4a10fa44dc0cb004606744af85e1065a02bc08d80bd002e027c04e85811136481c1548db90682359c67094fd0dfa51b42f2849b0a4215ca6dcc47308de37ac6f7849b051a36e483b90b300f6371a6f7c47308de0a348834deb896e12cc6dc849b0ade44126dcc28d2225226e6f58dc3017a005c04f80cb004606742c081d108de05e4071849b0ade39a485e91050dfa21542ea84b7250a0d0c6dc90f51fce226a6f5cdc303a205e40718deb09ae36e26f5c07900f642bc1ca928521f1370e16282d1059642ec1ca90ac9b7307440bc80e30076016c8f94db38342067c0bc80e3017a019c032805b002e3adc7f88ff91f063ffc804809f03a2126c802828d00f612cc7fa8dab83860b1442d495f8bc20cb4057817901c602f40338065002e1bd437d895f0bda36ac6dc819f0342370c23784731b663adc7f88fff013e027424d82ad056a40147f98fed00f612cc7c18dc7859621e26e1ceeb11ee401a6dcc5e112be174c19680af01c600ec0328db91fa636ee0e889409b730cb4057817912be178437d86f50bda36ac2e980e3007601942398db300da1d3c3d2820b03a2073c7c14db38b26019c03292b711ee16ac2d78ecd1d563b6c77681d10dda3c4a6d5c32d015e05e40d383a9114936960e088a49a4f136c47e495f8bc2257c19680af02f2038c01d806500da1d243c48d271fa6401c0d093e89a4f0cb4057817929e9257e19680af02f223dc4af94f51dd533862f0832d015e05e4a7a90de92bf02bc0d388f712be0744196817901c600ec03389e509b642841c7838b216243ec165928493cb0744071894092bf02bc0328fd31d56136c4af48f7817a005c0dc88f692bf069c1d488fc8bc301944af81d1039e074c7c18fc10716257c0e8806503aa3f5468f85e1294d257e06780bd12be13b24f1c03b2515275e92381c292bf0cb4057817901c600ec4e7895e935317a44d449cfa5161e8a4afc5d3065a02bc0bc80e300ce019410581a712be3b3475b8eab139e0e2c1c78ee326023b424e7c0cb033e008c057895f1d6e06742be81a71a0a26a24afc1a1033e032c05e8023002e027c2c3895f139e067405e8017013e125c2c389d70d26178c2b949d7817a005c04f85871351273e69389a8865b02bc06680bd19e6391c1968dff13ae278c73585e9139e03740748da51c7226a41fd92e4939f17a42e980651bb205cc67989cf1351278e2e980651bb2074407c817302ba1de43d1877f0fce33cc06580bd004603ac10589cf033e069c0d08da51bd60674997855d0dfa179473684b70b45275e0328dd9015e0cb46ff81d101f205cc0ae87790f46529c73580eb09b6082c0cf81a71b4a03ac0328dd903a203e40b9815d22b6019c71280bd00b6005c04e89d71c620aa426d84d71c72226c16280b893af01946ec81d101f205cc0ae87772422019c71282cb27b511de0d3847692db02f400b82ab013911de06e80888667009c00b858512d90cb605780651bb20cb40b98dfe865b0cb473583330ba614b4057811b1bfe03ac4e789e30b0a153c46d86b313ae17943908e6d11ba167c23b88cb084e4e724f1ccf30aae22f4392913c93af02bc19985d31bfe0cb473580eb139e33cc37e49cf80ca37640e880f900ce38944e7820b0f461e843bc878b263a39541c5929f1bd5273e0d38da512bf02f400b819f11ef0e9c04e489d834e4b52196c0651bb202bc6ff8173065a39bc723889d11b61b9432194ca913b191c737432d865a37fa397c04101ba1cba196c63f015e01946ec817309aa391c376832d08f1202e30286878d3a14aa199c333015d11de32386d7101611da199c52d00ca37642ac8127294e39ac6ff81730baa233a057c0cf017a0ccc27680ae866f185416280e9269e117c0068013293d08e62ad8559020b162c280852a815f08e408280af1c8e39142308e4a815f041411c833711ee) (q (ReplayFast.packedGroup 6 0x3e40ac804106560dbc2928027002e105404284d509550dbe05781f302b20104234836f2a120a346fb84692a12019c6fa80e100b653d40a9c1531bdd1056220807508d2019c6fa95090c060a346f98df704260b1411b87a723de5034225826486df07cc2349509015e07cc0ac832b0a9e152401380cf0a4a0214234801706de110424586031be6105437a85e5051a14fc702441583e611a40338df5042603840578041010a01d423384b509aa056408d85ed051a164c2b785af1bee1dbc0e08de5058a2414484925927f60eec43f436f88d2019c6fa832b0a9214940708041010a1354081805b106a17b41468df7051637cc0a986190ade265a0a9c213058a022c20a875902a60dba41ac6f50bca0a34702828b0a7f0afc29a891686570384020808508d21354081806700b6009c00b8443087e38f47198e5d0dda20d42fe85571bea37cc19585e5051a38146df8df68657126408d913d0bda14fc2a185ab0d46265c19581c128d6186272ec4692a1138f60138017087e13548a78e338ab61bb4a844e1d851a387239fc73f0db9382625a80f9019e033402d8e012a1201ec2098835051a37cc6fb8047042603b416280150eca201c0ef81dd2816117c7028dfb1c12183ca46444d81d6074425a844d23f2083c1a383ea8e6f084c39b4e318bc638be2ae85c8912f0a3444b4e218ade06726f7c28b1be537b637c86f5017a005c1d394849b3f074407487649b3301dc03a80791bda36641c78d9e9bdb01dc03d80bd002e23dc9d384971bd911363d1879f0ef2203c226815c9bd7033405e83fb0dfa0e9c1814dd58d4e457a6e3cdfd08c60a347034db983861d2c3ab803b0115368e0e880f91b461de43d1820b034e3ba41468ed49b4b038c4a092831b47370c83c910e91e3074407180f903860b143a4874d0eea47bc42b8451089a4d323b9c46508d211ac01d80f900ce016c793901720aa1dcc761807501b60a2c806821311e2496c22493dc8ee71dcc145900c8ee7019c80b803b00b6084c3b9849b051a413c812807b08264f740e148f1842601d406d925b0e921dd48f7940d02ba112c059826484bb07cc05780f904ba14944788dc310ae049c9f248f181c600ec941425d83e611ac234846502b202bc0658023221a1bb412e858f0b02162c0ce8551200214b495a81a1120a23c4670c6dd0e8713d4907425d82b207cc232846908d6443437680672132074407180af007603e4067805b004e1d0c2c1858d09161544884852d00f612ec20988570eca1ddc3bf8731100e097422f474382b207cc232846908d6443437680672132074405780bd00b6005c04f8ee700ea069c47e89050dba21d442285d7098214d43a1485d908a177230cc11b0ede369225cc3ef0bba21143f74159815e046ca77815884b71524463415982b212e472590ff03e612d405780651baa03e40338e1f019a032c05e805b1bf222340e880eb09b6233c30c8779263a21740ae8e430686112429a8e4d04b602e43d2820f04160f9c0cf81a107ca4ca46f4425b911a01946ea80f900ce387c02d82c504b638cc39980470512383a30cc0651baa07440338e1f00b61e8c906820b05a20b2c0d08e430c3238ba25cc06502b237540338e1f03e6368c722840d19c21dfc6fc81d1294e174c2f184b91c9933860ac81f3015e01946ea80f91bf207440ae852d0a6a3384a724da3819e02f427680af02b225046d1804100ca375407c8df919c2074423b852d0eb21de40ae4ce180ca05646ea81f3118e14d42f18e4c9283033c05e921282b3056407180db03e6119406780bd128213a475f84a1205525060ac80e31ec51dce4a087730f5e08da4b6c027002e12946704159815e00ec036815912d9278e29a88c682b305640578065111a1d243ba874b03e611a401d806700b640c47dc908d10ba074407c815d089211344f1873082b302bc03281030e961d5c0f984690076033c05e8dc709ce233c2508deb1b72164c0ac91750bb537ae7c784771d4d371e3a787a5015e01942e985eb0bd2178c37e8db91f1e3eec0ea820b034e068475388f71efd36e6057888d0e921dd40f980f91b7240cc6e1c1df1b7714d40ae4db9815e03e43a487750e9600ec0f9806700b6215c42e81d1089214d42268731211e278e12d880e92db1d243ba81f308d2119405780651f6a03e44b68f07205614d442b496d83e6119423494a721a9250605e8027002e027c21f819f12d9226e44d846f08e2445a44dd10308e6441a44bc2870c0d0cb62388d7883e70cb405781f3205a225c811889b1b720acc4a089e31a5e033c05e8473208e26a42734db9817a005c05089419282278e146904a913700ec76080db1136278c3ac808893c73b0406d811b280e278a44dcec101b601947ca8067202a046ca03803b1d6e226c81c8db383ba54c244dc395203a019c80a82190596036c93e829a912f02bc03281f31f2a03e40339015205a046c196940703860b143a487bd0eea4c7481c889711363adc1ca93db2039226e057832d03e640b444b819f0236501c033901503861d2c3d4803b017a005c04f889b209625062398471208e128481e489b80ce40546d9828b2015225e0328f9501f2046ca038067202a070c3a4874b0f52476c3ab80e5007604bc28a889b208e250481e84710852412c0448ec10516402ca06807b112e125c8224941804e) (ReplayFast.packedGroup 6 0x7e40a9825d091617ac2f185e919ca37f46e38df51312103402484631bee381c16286fd1b32219c1b7448b815e005446c817308210cd6349868f0a8d0cae2308e7684bb07e42ab86a90b0a14ac2818411019e009c2f585e31c0a371c29a8df713821bf495b8de50ac2380424584971b364ffc12e415383f2054c2ac41f98dda381c2318dfc82a7046c06780bd02a6156c280852b0b16139c2084153819e02f435286ed0dd6152c09383350b26139c4c489a50abd00560ac80af084e00540fc863f0dda054c0b988db111e05640fc86ed015e054c0b981d101f200ec07185d7065615622ebc153015e07e40b981f30bae1524a5c864b11a5175e0a980e3015e00ec0ac81f90dda05cc0e880f90aae0cae29693e282a707e40138017065627ec0ac81f90dda02bc0f9801502a618fc21385d708f6202443985da8baf02bc0f98159002a07e40a980670ee6250414685d704b6178c29a9019204e3b140728db88baf02bc0f98159002a07e40a986ed0bad0cae0ac81f90dda18fc00a842703e602bc013801702a6236ca5c88d70a5a1ac436b886d10e621d44128809108a11ec195825b278e1dcc4608495262a232c226c4f50a2d0cae2ee88ce82a7019c02d81751bea380c4a0828d1b3637dc02093ff02a509760338df5058a01d402d85d31352178ca6c81df098214d448992170fce0d0c1a385a71bf61bfc4ca41f9802a05640f980af0236033c05e806704ba0cac0ba8e070c8a11340fc8df51c06185450089f3086a139c2a485e3139a14d4a6c41f982ea1cdc06780bd0c3207e239bc1750c8a11342928103004e005c37e87371052110239bc1750c8a183c06780bd0e6e15240fc4737820605d43228525089a046c033805b0ab237d47018941092a178c6cd8e0129b237ac25d886103be37dc40389128c8b040c0138017088610fc322855f0be252c44d286e50aad1916375855b0c3317ac701455f80ce381c2af86151be9157e4db812902462402226c6e50a9e152c09385351392033c05e8067086a52c427389cd1cf21854713432b83e60cac226854f0a96278c093444d82b20cac372825d002a109c0f98065004e005c22188c1296252e42a688cf024e164c2a384f10a2e0cc641288490bb90cae446825d002a109c05780f903e6009c00b88db0656110c21f85570ab6230439b86db10da21cc43588251012113446e83312962235c225844f0c8a11ec01d855f03be077443f455f8ba614b4033805b02ba1ddc3bf87e70e62415424a85e32036415c82895190abe168a198c8db004e005c19584430206156c2ab825d002a1a5c367860711ae0cc432289a920a90cae12e80150656175e46785db0a6f217443a425d815e046c0b985370ba609742ac855b0bae4e6446945d78a6e02bc0b9825d0bb621d442288731012236c2e9855b0a42156429681d1002a109c0f980cf017a019c03284e70bae164c26089890a8e269436986cb11ae191423d8893214d097629b85d3015e05cc081815903e6019401380170dca1bac09385930a6a231c2a589890a8e110c21f86070a12265c19886fd093e25b412e8618866305640578331075251b229bc0af02e605640f98027002e233c29b86e50a9a153ca6894b88a6f02bc0b988cf03a2109c07c81f3004e005c46d832b0886155c460852d02ba1dfc3f387370a6e1b6c26087430b451cde35686b12962235a29bc0af02e6236c19585570a5a230444681d1002a109c07c81f300ce1b6c436887310d620944049135089a237438387030ca6130c16a86370eca235c071861108f5113603286cb0b66151c2788516865745cc0f98067004e005c21f8441278e153c12d94b911b614d429b86372962194c36488dd02631d1c3814015815e04c40b988bd015e04c40b984db01d607440f9846708d2056420a832b1b52126c73a867d1c7e005402382871c3100560f9841308d2119c0338e2b015e05cc44684b501f2056402d8e3f050e386410980150f7211fa20ac04111390cae0ac86ed015e04c40b9888d09b603ac0e881f3096a11a407c811b065610d430185570a5a05743b287790f46082c107819f03420bbc146946d1bce368418888f7067d0cae057813102e6056437688db09b6233c44680eb03a207cc23384b508d203e402d8027002e110c12d8451089214d429b85310dae21ac43b87f105160cac02384150e6e5034226879f05a20fac107473780ce387220ac33303a2040c0338e591b3a38a42f28ded0df90cae0338e0b051a546470682c52a4d04c60f98469015e03e40ac811b06561054a848d9b0dda0a342ac855b1bee1454076813109364e64700807b082637bc0f9846900ce37d416281592a121bb405780f9008e0dba098c0671bea0b1405e8027002e110404f8603033e37cc0238213046e1e9c3d687ab23de1dc43e4826302620bcc1a1832107ce0e1a20ac32b03e605640578333096a11a408180bd00ce009c00b8df52a12366c1468df701da0b1420a84410142027c9e38603076a37cc37e80470426179411b8e050f5e14d444c947c882b11a4a848415008e37ba20ac4691b36126c700841300f6019c6fa95090dda0a346fb82c501da12d426a80f900b610548bc86030aae37cc29682131c121cc40a7853f8f66098a20ac07b00ce37d41468df7058a0dbe0338df500b61944307828b0e6e37ca195c1f3015e))))) (q (q (q (ReplayFast.packedGroup 6 0x31462679404882b037420a497d8d6e25f2626c0e7294527ee030940093e7039c9f849eb83be4cfa39cc0e70e71198626a866093c7010c045489f88d6227a4ebc1db2901273635494609393130ca0449a581c202224cbc4f3231d15ae27d856a932b0384977496d859a0a6a4a0c4bb10d12196167886490c3018c430485d8afe21721fdc4b307f50cce0f38332923f079c710415381de054a23bc04108ed246e2c78fe0922f0eec8d3491383da4a92484c58327052406087932091fb0dfc9c9484f81b6213a47bc3a322d520d6391883490530c4441448f187625122469c1e72649233e02692c291831c7c8cb48bd911e227405048a1809e096244ec01d003e226615280d50919225630e8770912706542ba86a1073d223e06080c3054a00cc246488d89a20b8c06b4881a3120c9a433c69b073121760ca85da90b70c5c1b4483587a2521a414c3a507311d863b08001001a4cc2404c80f001a115a3f1d34104cd1f2634f86388f6305dca9847af81ca1dc23d6c6a106d91eae18883a507351e9e267877385c619923b8d34129391dbe26881ed0e2617323a3c21928ed1d0e2dd814a8e6f1c8438c469380a60522331c6430c8e333a330c4691135191632a8c528c770e7c153916c8c3331443208c4c8bb7140c2ba45d78d4649ec2afc5f90069122e35791370e050fee207848086df0f941d1839e866f089c8bd4333899a15bc2e64235821e488210ec3b1296d07e60f483e483e7087c13c41c38cc203543314159a4a606220a9c2a90207014404e40af8c3a524a00ac065002a07cc0fc80af1b96033c05e84ed08d201947cb40af843a07e4032801502b207cc0578067046a00ec234846b02f2040ca538fa91fbe3abc146847713ae3eca081c333020625b425181528207033c05e84ed08ca040c0bc80e308d611a403280cf0196019c02d81531f523f7c24d828d0dfa3f6c7d9807b0976104c16281c30e921fcc407848103a607542ae8fc31fba1c342e6433382f2038c23584690076019406780bd00ce009c00b84e702a63ea47ef84410c063e84109925b061b1d2c3d4823684bb163c0e54235802a01940fc8159294e3774a86828d0cfa374a10ec1f9002a07cc06780bd043a109c23284ed123d08760ac81f900ca00540f980af019e02f410e8dcb1bae08d46ee84e7128212546cb8ddb0082069c25d841308ee1d543c487f30902157495b8dc901f6073c0c24235802a01940338dcf02b207cc05784b52a1a136c075828b1b9a011c109828d1ba60b1411a8d9711ee122c6e483b5034223f211ac4db015e069c48d8d26843b019408d803b08d211aca538fdf05163e847cb94dd01c6496c3a4874b0eae09748f7806500ce3ea410982c504ca112c99e8eaf11ee3e1403b80fb281907e600a815903e602bc0fc821d08ca08d44d4810380ca040c68e42358bc6019411a830d039e074c0ea8f8707163f12186c0651f32076c0f08f7d07163e4211ac46b08ca00ec2f1806500ce016c1868f931f163e6c7cc8941051a13047508f8d00ea036c1628763101e1d5c3d4874900da0a2c7c482130112048411a430d88d611942f1806700ca016c0718179061a27ac1998fcb1f4a3f3475484c1051a23dc7d78f81058a070c03b885a86670194033805b128212547598ea31d623ab414684c100f636ac752430d82f2038c01d85d3034e220210ec1f90bc6019400a81f3015e338c6e58ddf1c6a26a41868d99043a365a186c4c100ca02f400b8941274e23dc6eb84971b9210346ed80fb0342158424091e9030d0876032801503f2338c0f981591352178c6ef8e350982372c2f485d3015e010406e81a7066637841d3801500ca019c6e781f30c2a13046718159019a02f410e8dcd1cb2374c1fd8302843b005403280671b9e07cc30a84c102b2016c1438dd3066e0b14a4f85330a5e02e48fa830d043a1a343d2822b041a0fa41a6433380ca019c6e7805b051a374c16287b083f3019400a81f91bba05640f9815302060ccca8686ed051a374c0338dcf08ce0a2c6e6821306de1bf41d3801503f207cc0a98103066601946ee846702b2543437680af051a374c0338dcf05163734109836f0dfa011c07682c5096a122c6cb808b0a371d643d582368917122c05e806500b6005c47b80a11b92126c07d8ddb1b96104c0e791ea8917019403c80771ba20e3c6e4436f81da12d403280671b9e1ca439085e51b96377c71a836f0c1e527c45088950fc6228a1b7c06500ce373c06780cd0cd218ec6f141f983e600540328159015e046c234846b1fbe1bb47cb94dd01c600540f9846b00ca11a47ef815911b607e412ec28d1f6507e6446801500ca07cc23480671f5211ac7ef80af0076056402d82c503861d2414591ef1f42084c97d82650d6a112c30d86d70e5a21b407f80fd10c5054e032891f08ca11a47e4401583e600540a9846503f23c9c0ac81f302a61194234846b002a07e48868067213202bc0ba805b11e2146a0fcc0cf017a07e4276425b8b1614aa0fcc0af02a605d444681f308d6119401d801501f20564033805b0ba6178c0fc81d101c6096c84d88f11b4a368a12dc5d3015e054c0ba81f308d6119407c84c10a6a370c463825b0efe153446087e711b633842d141f980ce016c82090132086077c2608535051a3d6c8104153802a02bc07c815903e6046c03388d902e6) (ReplayFast.packedGroup 6 0x11d42a58b4103862d945a886551e3d3db62cc91ca9d4315fc2818cc918e210d47b690b3275114de5b0840710ba15fc7e88b4516be15fc28184350a562dac56386af028242cc026860d095e28ec31f84d503fa14dc36c4407880e2d84750843508361242820c5971d493a867508b691c7b11d471e4ea196b62da45b584750a96070c5b28b411d422d427ffc83310753e0e38f8ffe9c7b1c7c3608d990e2a0f749aa4407880e2d826cdc3a31b361c8c82044079c7a3e0c247849101a600c4210842308360e8c3058605046618fc14582890c96465c2c68407033a0f3c8b68305245e454e91b86d90d62336a7c1c58b086a0e8c7c1852b0236465489bc58b086a14ac013869f0bea108c88e84930212034c263913703393e0e354858b28ca1c8c21a83a3004e020c23e84f10d321a7435085050c161814249916d0c7e035406984c7099e060c898905d22a60e6489683b7043e18f436e886d1f0620e42b44e3d9c7a123c24880d501a6133c01980310842108c20d82a5232e1bcc37d858d0c163e9c0ce87150d3645b28cac60b232a181271ec58b086a38f424984210846465e295860b0c0a046c8cac2330c7e463e7c083289c7b10d42c584c7095e120c06180270d52020c8c7852b0236013471e9485013a04d40da94130069463e21a858b098e12bc01380830d3a182c027823f22593ec6183843527161814119863f1f6145ee0b48546a2eb442c88a84651ced3b3659b88f5147537360fe81ac9b4336847668dcd0f3132662cb8c988fa704840fd87d2a2e70134077809c89df081c277516b866e0e628a9c58b012e452e21b84aea26f162c0418f71006a106c25781b50a5544761cf839b05c20a92889c3072455442618b89cca1ff167c64e44ef89de1b6a440c307024222040d850fb80aa110287cc5f5047e181a6e6c6851b9938f634b86ad27161b6c1198e3c8ebb1d7404550c18d9e1a8a85dc0e91cb142ce2bf85032163015c857c0530a5542b68e281832711427e35283170d8e1a8a82ed05d0549426e1f28398a12b45d491b5081862e0e8283cc3bb258d41de2c791c8837706ec15e50758252146282ec5f51bdd3fc6041847d10da21dc41c87f126a60fac0c18ff09e0f11f47834863860e218c8e04fe784ea3f9a829c1291dc53ab65ad8ead16bd413e01782a4949b048c52650458d1e1a443194fa7833a3e9c1ce5041879e219a81fd4310a3d40e6363837b06d1409e0cc83df0aea1a6438c502588a21b6c43988430c41408e306860708724e02810c3a90b0206542ba869d0d4245b4305849b038d407634f916ca0271b441b64ed589e63b548d0500d8252285a7d2cfa5225d402e19b885aa00f02140d95005a86252923c3c82d0f0e05ea800c37d0ddd3ffe36087149feb0c1c19248938b060ea44494ff3884251e245ec3a31be5226644c889d117a0ea40ca814703913fc61db918c9fdb0e8c18b83c907353f9e368885a913300bc01888989fc304ac7714fdd809e027a771d4331dc51f4e1dd87d29fb7108c2fd43318662147a7e8c511033615d27e6c69b11ed3f2e263848c9f8b0f6c36687189f8704ac28ed1b50a393f0636786329f670c5c9ea4ef99df22ef27d8d22f246d3ebe93f888a9f53092415b4fa7833a4b72433c8670e313e96183922e9f4304ac9be4f9f8842045c8ab84929f3b1b2c3514f93898e13b27c8c20103f62a826f6c3ad1bd93e1e71e86da9f0b04d401a4f83997a3c0c65c4f81a3861b727bfc493098e12ba6d1cda315c53df606983e49eef08045134709899e1c24a3c84929933166464c4f718b1610dc9bb4f6f875a37ca7b6c52b1ecb04240a04f6189b617727afc71f1b313d6600a896e9e930eec9fc4f4581a605a27a1c83927093cce018801f028d3a8632a8ea09e5f3cbc36e4027804e3cca7a0c6a527d53cee28580349e73492c36d4f358d760eec3824f33819e124a798c42309251c761ed871c9e5f163c436882526dd3cb639094628e3b1b3438e4f1f88a2166488e4f13845e08843034f078d5e4d642b14f058c8e1b5a781c6550c821f72780c36b1df7078c087819c9df30eec5b94ee78e8a2e02771c6db1daf21b43e888251a393b56a1785189da348bc36e4ecda6ba36823e9c7d323413b1632586049b370f3c6cd4eb3a8f6124a758c6490be23a8a757c201036536e63278db89d5b4dec2b144758c9211d2755c6ed1bf1369617d8da49d43167c7504ea98b2e158c91a8ea58d6e52aa751c6c30c65309e32a8c269d43114488e4e7b8caa324272ec12b025228aa71ed52b10d9158e27a85629c1704ac7054e35806a0c7c719c50d0d4538a62b191950a2d38763f883ea9c1b14340b29396942b04ac0948a149c1708048d093c507dd382609192389c031a3c37e4ddf89e6377a6fdd1cf0a3d37d617f82be9b371c8c6cd4df38d4a4eda6f7c2210c1537b617d82be9bd7136c62c4de7819a00d26f2c64b0c0d377e35991d09bbb015c257461f8c3e44ba6edc4391ba309543054dcf9e923d5c3808f529b9b461c1934dc98caa4ff26e3c129025628826dfc615091524b600a892c9b7309243064dab8492181a6d2c249057d368e0fe8a5e9b4308040d64d9d840217749d981ac9b371c6c38c86c90f4d366636087189b2f091c15f4d2785fa0afa68ed1b50a31338e07392aa99c3015c98b4ccf83b247b2043c0df010d)) (q (ReplayFast.packedGroup 6 0xea492c831d0b0606547838593024e088c91c4c27a38244748b6801d006610fc3044027a386163c0138c2d0c090c7692c8b5f238e0c745a291c70d8617c42c791c30c0a50848ca431da4fe2d1409691c3063a060c5a68b6b16b6165c8e79235184d0c761d48ead044610c418e527f968a0ea418b91d50306470c8cb812d169a2dac5ad8597239e049c41d8c2d104e1814213844ca4fb0e7c9d7839a984f49f435d8917184e1c0a93ecea517e94996327945aa00b04a48025239a38248e218ec0cb019a0f9418e52598c9e471a111c58f07523ab421c94210445492e16b83989bdf0f3c6f75249899a1232783c1950b063c1c2bb5239a7464e3c2bc522f82522312909c26f0c714176110905ca41f164c38c51ff840e0fba8f6c6cb1c5147a600e8033087d47568e0916d0c0d474635385f127a5473e27a941e985b17d42f98c2ca39316ec484519588624652111c3a9238218143038431044630b28cac64b2962465430351c7825a156a8e1c58f003e025c21c8f7ea25f06440c6819500fe17d42f99157225e30b28e0c69f0bea447218ec3a907360e74010831d216946de26685ce804301fc0108fb09e273c4c85a51b590ba0e6285ad0b51859465e03f802b2239465611f8c2c804f02f40134bf78d5e1ad43588bf6a31b05ac1b34027819e009c27684a6a2f717d411f860aa2d71c7c89bcda116893d0e92285951e852ea626684cf1f0504b61d4812d062204f4126833e825b04b45964b9fa26e2ea42ca8b9ea26f16642cb8b98a25f17344c450b5819a0a925bfc64716fd40863238b809f630e6c1ce808110b93b4603f8081073930b61d4885d006a064488e412d985a04b26f3c0c30b91217618e831f00691c2e03f807d039104b62c6812d0e16140c458885d032a14ac2bc81350276379c5a2470b8e162d126f7c39d0736020434d90208e1737bc09683a91b421c2c38f870d1f6215642c6852b1d8a0ea476881b5225d3b4635384ad1efe44dca3d938b0c0a0c147684def9bde2d127a2c48f1e8a151a7e6cfcd1c513fc61e784029bdf16347f8852b026a04b46f783a91b421c7c2ac86cb1d8a42d4897d11d060a1a7c9c586051da308cc31f8ed116d142d60c6917a9fe32d1409685011b421c7c2ac4f7f9efe12b26f7c3a90d4e0c5c1ed86cd080e0e640c68ff1054a37bca0a4ff187b60c5c1cc8ff101aa0b8c38e85450b91417616b82a49f6314047d850218e460f3c8c6839d203b0b8c38b4de7832a0ea46d084870e161c34a098de72319402e21280349fe30c5c1ed86cd22d60dc27d8c6a107320e6c0f3905d01aa1722795c39923061a8a714c723079e1c626f7c6a10d3a0f6c6f78398825b2dac09685030b1a06542bc885d099a3dcc29583a9116238a42e785431d8a046c2a58b69223a0c147954f73886a3cbe20d848c9e571abc9154ec58d4e0c742fa86a2825b04b45b54ea984fa1bba384c5951e8644a2096cc2d02590a8e8da8564825b2d7c0968b6916b6163435383a90dfa3aa409d89250b2e049c76293aa825b2d7c096858d07521a9c36a86fd0e561c245a2858d054612b278fc59924ca4f9a4ecc6d104ea17c432586348547025c03e89d905463b147d88be88e1316341d485970d5e1b6c436886b0fa220e489a8707076e1c242b2818307361a8434f91968e1313c43458708930326043824ec58b1a1a742fa85f31f0a14aa756c605203a1832151c07d0b1a3fb49e181b520ba14ac151912c9d5314ac37393b09c7b17c4762412d8752020c09684cd06661734714c0d103da4632096c3210259368635394829243046c915489d8b32122a384d1b70a55158e0c1856889331934a264407862e0f6c1cd4331862e0f6c1cc412d96c2101c096870909322d7c6cd8427169a2b1c5a08b3d0256136c100833089332d14384812d08361a9c203808308fa126424a843916be2d345b585631fa205244908ac7168200d409584db063a17d47b9859916a2142435186c51dc62da2384c12d0836101c3848da10922224c44e843e9b430ea4353849b2906408438f8b4d16822d6c5b48647113313d47974709825a106c203847d0e1240845af8563969a2dac5a08b5b09b6165c7a185628f8313d471447098922160c44c8892825b101c09687091c7a2d343e08b688e132d145af8709025a101c2c08b4d16d636845b4847503862d9432a88bd158e04ac59e8201028a3caa6d0cb4d0f833f845634709825a101c23e8b6b169a2b1c0958eac825b101c1d48ea9025a160c0ca8da10ae904b65a28d9b07521a9c2c78e3d0dfa2d345ad8b69167a3b8c09687c10926108421186050c1618fc1198ed1060a0c1c384871d166d1f0606a84c7099e417438e8b37225e21b47f887d105de19c433e8ff50f8242d2754c4071d523c1e2c1889320422262754c4071e0e2d145af83a90d4e163c37e8b4d1d521c9c5b44ea996d61cac23a847d16b63aa45b24f07880e2d7c5a68b5b1e0e2daa6d0c69d0d4245b43054407880e2d8229bc035063a175a203c4070a6e2d7c616857f0a0614ac08d8d9b10ba15d40c18e3d158e36846158d9d09b6315a6d0c52b0236368459e4ea18c9e541229bc53716c137ae9e183c9201514de29b8c2d886a2d1229bc4070afe140c295811b10ba15d429b8ea103063c7c66e8b251bd6367445e8c2c9e3f101c281857f10ba15d429b8ea116d2) (q (ReplayFast.packedGroup 6 0xc1c35689e70db621ac89a886d0fa2150c36594b7137a3a942cb89b1121251b48d054b78d5a1b6c43687d1064e04a446c54b582e60fb2a58c17502e6381aa06c69f0d2e0db2989c03d281a4c4aa56c57f0df94f769ee8070a83b507436b540980ce019436894090d3e0dc2a55c6870c15529e1719415293136961d68da4a78f05cc9e34ff18e463fc29a0c09b26814c862c19320a4730ecc91c49e381be278a6ccc71f1b314fe62be93f8a7b70e949ed414f80be053a8fcc05f23f14ce60e993389caf017c72b52098c3a502c9048268a3f718748fd80aea78f07449e354a388de00fc03753318f6e1d3c036800504c931360bb8c4d08d2456c42b801100064cc2a50c2ff05ee035aa42c7210afa5212a4fc05522de050a6ccc6c10e2a0ba46cc5493979e161c3909493166e1be49b353b987624ee2a4ec6c90cbe1c5aa49c6fd0d4e2fc2a48c3b10df9523638b82e3203a0e7408a819ca91704849155489890a15ca1eac3d507a6035aa42c5af0bd93fc61d18ff09beb023c6fa548180a201540e0547b80fe01f40e3547980fa020c256547780fe020c2bc546b82ca0db2434c4bd0ac221a2a30d3891c65512603f807d038150c634c869b023150b621a8604a5b71e343bc947e80430ea403f8081018a031c96d8020a84717c436882750c71507e2f984330c0916e62c185b8a827183430385f3087d374e0bc81731ba550461368230a67f1e2c3a546318c621a8a99ac3af266916e699f85790b72079c06b54098da218e29c1c43b27054ece2c693b30069501e2fa82410c0d501608681c8a807072c0e3810927d9500602a8146a7ff00d40c88fb0a7f7142c21245178da6145a8a1c25722854fe62d5814aa7eb533c6fc94f11b6d4fce21a84aea7e310cc282852a873f01fc040839ea7d71bd40e553d381064f4a9f3c1ed07354f9626485ce89d702fc27553e383c605aa9f0c0570c09269602289a4a7b70c4419d53d3883600d29e3c0f902b94f161b6836903d205aa96ac0bf25a9450e1d99142a77f46dc2bc539183160712902c6bb2721266e29a899aa187121c25350bfa40a0d9a71dce3b217e11948614f639ec637e29ded2490af1499e7fa926727214ede0c78574a76704d40c885e0a287450c9c993b2a76b1b449c486a28c6b0b6431a53b382660cea9d8c03b00dd4ebe1b693ab82261a8a9d4d11b29f6448a9d3c46708e6391a719c6d31c654e8e303869f0be617d419f9397826600d29c9c313062a00d29c1c3b308664e0a9c4c31927114e3e06080c30cd54e36284933ea7130c6c01a53858992139a756c6af1d5904c635781309eb701847ad5383827a4e06a2b833f062600d24f7c13d0681277e4f789df0b2a27429bdc6d30a1a0c6c351537789f6167c8dd536f813650ea8ead1d5152e167c5484a9f953e4d762ca8a948ec3018c3b051d9842647629acc167272d4d5e363934ca6ab042c08686a2a69b0c6c1b453418b1e12b299fc5830ae54cf604781c6a65f186c39d5329876a026c12482bc90cf060c1c985670b26219a1e6c3cb07994c96287848c9f93453c9a3848322a93f1e36786349baf3f246eb84691f8d4c860ca8578a63b030405f83e4a63708cc147414d8d7205328bfc59f22fd4c665fb86d6a62f1ca49c6530f87760faa8bfc4fb22fd4c062d79386a5df16ac48452e584fe0db27ffc4fb1ffd4b7635c859f09f64fcc38152d581861742909c5891e8140761ee901d07313d1627184e101ad309e6138f44a33f1b3c351855f8bee157a383c5f924250536417913509f6167c29d8707029a467a2b2c59f0ac94b2e217852aa15b13d42b2c86d10d620e489a90ad0ac94b1e10381571f1d4b0e11e824b00694ade17482e50c6d4ad628593d4a487490c26f52598fe61d52431c6b510c53ffe35f81571ffe15921bbc37724b14aae05c88410b454a9635c84fb0b3e4fcc3834c658b3e319212ec09704b94a2e1838129064d4a169de8706a4ff0c7c88e4499870a126292cc13d0675009e0138b60a46b4efc2ec51d58b2e166454751cfa82244728e3c385080547168d293c5064d46a63e88780a32f1c7c46084d11b31465600e802f028d3ffe7ff853aa27313342e45137899e3fcc24945138066144a897d195235130b62c6819528591ba608d851e863b07140e38223809a051a013c31d168a009c0ca83a9062245b48ac911d004a30b46d082230dd22da2756d1390db5009e7568026a16b044c0b644eb81a613aa789cfff225130b636a91c6984f13342474027804e471a28bc50b0d45088e1d4831123aa064491c9197185a18143038431228504b62cb86af26ae20ec44291cf238a060c1db87aa804f193c89b9235184e163c8e19421004e10c47898bad025a2d34613858f2842009c2138b5b09ea145c411919316d6165c8e781270306088a789cf1307520c44414839f03ca0644897915920460ddc01290b4a25f090c9429142984f44dc5969235025a154c1d48311247204b4613818d0322465c897925924fe0094942d4b5216949fe21f91430c1149662859258a16b0ea41889197006a42d406683e51051496635386c5225e1a8a91cc13904ae0cfa91ad137025a2cb4393838123831bbc3628552a32b20ec413844ca26f0c8418ed1c7063a1c9c89b5181876e3d7a8b5c05103913c1e27d859523010c7618e8eada2d6471a18ed1c7025a) (ReplayFast.packedGroup 6 0xb0c05c4db587d20b1c90f4025806600ac012801d075246d24d8c9b124b5307635494ac94cb3e0c96c88c093cf15f42c4819c93bf29944ef89e696270424086857495d316342954ae186ea4bda532c1a713cd296e3678707115e00d244ac4c31129103e01f840f2a0628ae06d8070941f070c33284d10e31281e39183d50e31280e1bc83fe94033a5479081a31e1d279e75f81a11d69277e0d28fe493bb3ca474e81a31e29146e0d381a51fd5010e021851b13c5274601e806e8f971e943e549cf805e05024e0c3af038d26f67ba84691ed5262e24a898a937715740ce49b78c0622d24d8d25f05e5268626384e893330b1c8f24993939e083a4c8c03900dd263e05f80d309d1262e2638f2e930b1ca4a32496f803625ba4bbc1eb02dd105e20b8dd31b691efe10a87be92df00c4220496b8e5216144c8495b874610224abc1731d1d1fee24a84e88ebf1fec3af4953962628941038ae492a317c43248606929f043c9f1494da69e11644a1c00d1273004c8fb492d8b3224a6494820704022872494ca5b03fa2b82482c905183a29940fe8ae8920b241458b81fb154d24161038201145523a620d924891bb17c46f248db8afa16bc2ba48d9820e05b246bc1e902dd232e1d185750af2133420d83cd1f61231e2bf8742916b015c12c48b38706093445983390dea4be430348b38d3e181a457c5f70c71229609e93c891471a742ba8579084649221bbc30f06ed221e421888690c70eac431429189320e14327944b22560a421b9c3732371218e1b992f68f5f015c9e94783892e4eb239dc59323020fb235fc0651f62043c01a461b8d76499a2edc61d0c26438a2aac2c50f5d150e35d9191234d14ee14f80268a6706d40ce453180ba49c227fc08105be035a27ec4bb0826115a27bc0fb039e061a277c10f123d114e0ef92be882f05e40bb8efc869b15fc2ed41318e46049e1d7805b8d524c3200bc86300b604c42ac892d11b2055c38f8017024e164c38c83b713ce1afc00a8307069a1f6c3f68e29234a25ba0a7c3b7241d0296072807080b7016c2c994e480b70054098805b2852254a02dc01529be3d640a7813111b2005402d8535297653b427e838680b7053c0328f950a5e14cc6e58f8f13ce236449684ef002a016c27b91a50fda1fa43c1951902f6049408e80a500e21d248f7826304ce02b422993dc814b0194a8c8dcb1f2a016c05480a501ca098c7c687b3050e1cc47c4841706461cea27bc131076e3d7c2ac44ef80ce01947c585352029053e098814f09fa22ca0a7c127026215540a784fd12d5053e35489e7226621d442291cb09fa23a42c6814f075e50f20a7c12713ce0e1c29889508263279c27b94e4819f1ae48c8922c802f005c0678127140d033e00b89e7140e1b0436284f6802f053c7ac801713ce033c09888cb0b2a165c4514131802e033c09886ad13ce24b436d88770fe21b540a78067040e0fbc176838729de046c98d8f8682631b4c36688da819f005c34c8593019e279c1038201270e2292067c6ad13ce1b6c43b87f107de21d4422867d0bb9032e07c84ff0a75005e4f3814f0d5a033c0658067002e1bfc27780150c36150c36989770b9e04c22a1c61b002e053c8e680150daa0e1c45794df0a8640ca457c9770776256a448cfbb29d6393230dc01709de053c35689e7002a033c37f80cb0a5a173c03389850263473409882d5040e40648248e051e72130c48287ae89df005c0a788b5239a0eec44888b2802f1b540a780170c360e1c27794ef1147237436588c689df005c30d86ad023613bc36589392226256a277c6ad13ce053c277461b8da61b344e84017829e032c4f386ad019e019c032852d002e1b443668a031316173c4a788a311ba081c00a8f99203241247028f3902a21854229817501ca4c4c8c740178c3614b40a780cb0daa279c0678387002e262c2e788dd0a63081c81940178d5a279c0a786db10ea211400b88af116a22cc8d78307114a48ac08d8982802f1b2436a83870d36008c00b94ef0282235c2988711032a249e1d4839a9213130c10991fa91af019449492c7124d186e296814f0196279c36a86ad019e01942e484ef0d921b341c38531124e24247dd453180ce01947dd90e1211e3934819853102ee235c30d88b289df262c27788dc91231b4446b86550261053e0a78891127b1b542ac493382564682490c3072915218e00a89928c37186c431453989e614e2484c157115d241630e8dbe8413038c104921b00dd238e232910c91b7279c4ef85990b2e270227bc01509ed22460a789e7002a281c09386c109ef264c2cc89a084bf1954878414f829e1b14503414f8da6053c49680150d5a254c183825f09ee248408244f7802a263a12fc015131e005421a8998829f1b2c36786d30d8a1ab42a1814f140225344b5830713ce283c4dd806700ca008c00b88db028e04a412f89dd121224148d081fd0f9e3bdc7908f19226a18741a393fc84bf04a42cb922f09ea3cf47b4932f1045053e2a186cb0d9e1b4c356869b13ce255c4938933129e250c36d886d10ea20943c28845029e0ebc484893d0b2e42b20a7c023002e051c45789e712662244033946d11c6146428f91cb03fa13dc2cd85dd02f6060478c803f01ce098412f814e92af1b4c4d8895720a622ca4d8c6ad0d9e26c436d886d0fa226dc94588d69363)))) (q (q (ReplayFast.packedGroup 6 0x38c0f68e9b03d23a049ef9535129a3a74a868e89039a130429a8dc31eb6456c746874f24b654da3e2d52f1d023a1407181e31d0601dc0f58e9b2a1a3a24168894d1d3a01840e68e8f1d2a130440787c5051a1f1c746552faa5e54e60bb8e84aa5f5434744834705a2253474e8e8501c636c497d952eaa6f0a24743552f9d0e0a24746494d929a36ee0718e84929b54bca868e89039a3a5430a846b129a0b4474895351b76477c039553583d23a140bb8e80aa5f02aca97952d1d3554bea868e89039a07ac0f68e811d221ec63d88e84aa1b5434742552d89823a52a86cd952a1a07340bb80e31d023a3c0f481e303d60a1413e82811d223a0c74d8e9d1d0e3a341638077007a3a5423584c10a6154660748e84aa1b5434a8c87751d2a36ee0e681e903ca07b474093df1b763a6aa8cc7491b2a546474e828304fe3a3475a8e86aa33545c072951900e55436a868e84aa570a1474455298c3a3a52a93c4c31d29549629a845caa3f05dc6ca551988d63a52a8bd4f71d195446a568e9caa1b53dc74689b19b2a3a441f482c701c652dc4d88e86aa17496c74354f785023a3aa7ac0e70a6153ae1678e9f05863a34a7b94f483e711ac05b80a90582019c49b841329d6183c895827903e63a2c0178e87058600f474680710e921ff422b852d02e23a0429a94f522a23a6a0b8c1e902e153ae0549343007a53aaa84c2c705aa3a3474f80f309964a32a6dc28d1d1d09ae0ee805f068e536c90692170f6a003c13554db8012002ca6d547f85820b6416d8e891d2208641a3877b84d61deca3f5507a9de083aa81ce8106c23a42a7bcd95042a3a543158e9d01b200f4235830d00e14eae08893aaa9e703cca798e98a3bb477403854f581e63a64a798e951d0a36540bb81d100f201740798e9901b211a4626853513a23a6c3a4874d101e538c1678e9125923a7aa79c4b51d2953c61fa8912a9df05dca76c1691d015366296853529b14fa60ea8e849c670b9467e802f022a4fa43518e330d9e09e29f4c02f05ca18bc9f48278a9d73a3c13e8e868fc711a492b87e2a9cf11a42f18e98a9cb074c163880ea9c701e4166920c90030b141658e8d10023a2a9ecd27b27b1538674783571d01537e0f5816aa9b305c474054d181ce01c2a67c3571d1d4fa61a88e8e9c2f01e470b471180ae33f40e681d503a607440e78e9b1d223a0474184c90bc61514032807f021e173c2e493cb0e2215b41af822527d15336a648d94a997004c05754c981da0b4c2348894a97f262c74954bb80f201dc74594b9872a3a0aa5bc27d1d1d19ce74694b70ce63a72a5bc2c901da11a444a8e89295b0a147475439a8723a12a51c5451d3550e60e789011d054fa693d8034a76f02bc74a52538c3a1034261845e8c5351fc92993e88c4b18a43124f69876a023c0e549df93be50e2568c1f305312afe1d38ad0957329345464a2d945a3da455f812915713da60908123164d28b65198a11025628b272ec583276d05860bb81609aa3364c6c3861d1aa1052602681489aa7014435386a91aa5362602a81489aa7106c7b44af995f2184c30a8d8895f3354c3088d4a95af1d9472b80118022115a568d16303ca0e62512ca2515f204a45684a4d9cba293456b547b9f36538480d418582021d543c48184a8db11a42308e64a8c300740198442a87b39dc2359114a84b140486053e7827a4f9a9fec275052d4f9e1d9858d0e154f8e12688dca7bb020c040807f073a0e8437d86a10af14f2627a81230a314eb62c5843528f14e7e2c492a2a6bf020c03e84aaa65f1bcc37a947aa63701f404086f505794a4e01c929314554c4e34d869f0c65226e31f846b11354c3606480c51162153c2a585c8a5f30c5c1cf52c1810201fc18b91629d6f031c05d8302926f02ec0638eb7126e499c1814eb793f2020403f863f1b561a7c8b14a019d6e280249bc9f9124a01f40408936a18b420c30a90c48f931a6c3e452bf8afa15e2948c1a3041549c62948442a4bf1b4492f526780fa020449283ad284949861d6935ea4bf09d4924c6390d3e0da2923c08100fe0e9c1ce522b8bc6452290fc08100fe0e949cf486190c2452e94889d68d0f162c21a868727150bde04983a7057a0afc15080f3229600d20c7c3b50136064c0c7803505ee4984a2a521b874e483c15091b4a42b10bc2f590c2a41f00d40cd8fb085ef0bdca5084850ae64a5c25545ad890a16b42b94dd1887637428fdc2bd01de027a8f2c5f504824e2a8e6c43512364d0426391cd1e6209249c551d5872e1a8a8e6c09b074e472e0ca81c6823f0c2c08f8326a37333ec8568d8ea323491c4274a3d88d234f2509ca3d149e04ac50951818d4e1a9413a8650a26718f432850cf8d4a1aa42ab50ad88d2361a80cc0e701ca3572192c0f902bd086e109821b0649099e1098266a02b1ad490a8ff4a0034a4c27e49a1892e03c44d04f9984263e5616282649f1733ec1458cec9f13128421e4f69893611127acc4a126912bf607394a295ab1a5437c839e94ff2bf40948ad48a870eec2a14a4181de072a50eca41143a04ac53f4a9fa3aa2a7c5534f3d8da20dc2790d0911f7a0d1c8674f15872e234c7954f0f8d520ed4986435d86ba1a8a77ec2a122c53bde00e92c09d6b039492d4e05a8c200d26f2c6c72001374e0f393e69b970c24193420d8baa08326dfc05d01ca) (q (ReplayFast.packedGroup 6 0x60c058815d0172456c07b802f05ce09e41a193d082bb3a540898e81004600a401781cd0962130c26084b51d3e3a6c74c82e7252e09e406b831b02323654288850d0fc24b52058c183022602c4a56863281631cd474c818325620b9496c81131d02075c03b8e9500be02b407b80230052073431584cb1d3a035c74280b10e9236543ba880f02ee13040ae87131d351cd6a7b8e8d03064ac417292d902263a040eb80771d2a02b439a8e9f0c5619fc74e52d98226546440a8e8d050618ca958d2b12a214ace0898e8100ee017c99c8e84a563060c74a81131d02008c01481cd0c7e18cc17392b1096212d406b8e9901e63a1474689b19b2a05dc4d852b18226060c31f863305ce205430781131d02075c03b8e95015a49a46ca4633a8624c4c319869d0231484616d82e11d1a3a2ca8c8e16a297044c74080230052073496c80f31d224a341a38e8893af0e5474547bf815a44ac74580790a610e861d08070897f02941d0c00504c50d96a7b8e8885371e343da821903ff0d1c1314113822607fc74f82e305d2043c08883a083ff0a6c3d9811303fe3a3416c8e8905ae3a2c10c93b68537044c0ff8e8d05ae3a2c16c8e89043202b4908829a83ff07fc744811305ca3a4416f8e8b06ca0fa47424365aa321efc33a950a83ff54641b28e9b098a07fc030810f1d0601dc056920d24161da48eb81cd1d2a187405791f500260d0c22f852d02dd0d96a93951903fe043c7418077015a073474a861d23ea0d0c95841ff821e3a0c0e78e8482273a5425f8e9729963a7c0148023039a0d9406b80d903fe3a448a58e89021e3a0c08980ad006218742618e85039e4acca9444bfa9963a7c0148023039a0d9406b80d903fe3a448a58e8900c2043c7418077015a03dc25f8e950c3a3a140e780b925661e3c4eb8e9aa997532c1b28666a56701dc8fa83432565532e0148023039a0d9406b80d903fe3a448a58e8900c2043c7418077022602b407b80310e263a6c0ed95291d2e12f405c878f13ad529e307866486cb0d943dbcdbb1b290d960ff8e9106ca3a3c1a9943886cb12c48a58e8900c2043c7418077015a02e43b4920d0f1e475c90583651d3e1edc2638e951d321874a6588531b291ede0878e8300ee02b4258914b1d12018405c878f06ca3a7c906920b01ee3a5c4eb8e9b09923a5474c861d24ee36521b2c0f706c907fe0878e8301ee07fc3db878f294e0d9626884cf06c9529e3db878f03fe20540878e83076e452c7448111005e54fc3078e95294e076405680f70062385caa1c18909761574aa0c4931d2d54fe33281feaa53124c24685810ae91ede08881ff021e3a0c0ec8077015a452c7448061102a02e425887b7076e00bc332860f1b5a529a40ac0230052073406c950d01ae132c74c41ff821e3a0c0ec80f7004600a40e68e9f2a520364a8680d71d3213242638e951d363a5c380856103fe20544a054a7a94e3a2a0ffd50d1d32132474d84c71d2e1584055878f1082061c2d281ff1d0954a6a948e9e927324e422f5529a2963a24a94810f1d0607641db914b1d120444056802f294e3a2ca938e16a94f5254152514ba99e452a39ac4c31b2a19cc23482830e6a184474e514b9d2a33f40898111005e09e43188e9f0c1e043c74180ad2a7e3654a5384c301ee54340728e991d1a131c26482831d2e3a6c74e841308d6452c22c54a7a94e3652a9fcd950052008c0e680d701b2044c088802f04f2043c74180ad294d542e74e950984fe3a1aa53ccfd0c623a7c261860f00ee07340b786cf0d46189c74e846b28721cd20aec1cd1b86057474d852d0b9e178ca4cd4f701e94f460ad8c51aa3e3a12058ce851b2a05dc2358072815b02b40588e9f0592545a1b2ce9b13ae3a5a058c0ad058203dc01780b1099613442678e991d2a3a6c74b8c5104f20d0c95783651d0214d4229915d09f90d9601780ad0582314413c8cfd021e044c1b283611d22529ca9f52af88d23652840c31b021e0d843354c5181623a542678e970826134474d84cb1d3202b405b80f70062006c011802919fa183c3158e9d08ce11643ff878b10ba275c31881171d0502c601482c1004602b4018801b19fa217405886650c6318bc31840b1806200a4011801b10ba02b416080f7005e07340898511022e143474084931d063a5c058860f1d2a19ac43092af1d3519aea4a8337074102c613c866b07b6526484040ad858200c400d80230052073474482d305a20b141658e9f1d223a3474588011d3202b406b8e851b2a21741ca83890c763a1c9e8803d1d36175405b8e9508d2338a056ce8905a63a7c2678e971d2a104c2688e9b00460b2c74582c51d1a0b4474880b1015a03dc018801b005221741ca83891d06275c3c6863b1d0e084c399803d1b2920061698e9f039a132c40042358b26073411a835324423a0c0b780f70a5a3a542348c511d2e452c27e4c51a44200c40e6835302de08d4a848e8d18a23a7c16982811d1154261648c511d3d1dee16985350c3a1dea3f0c6ff1d0a07441a180d901763a340e6817701ea3a3c1a88e912a120fa41e287e10e9a09f4a85553f859a3a2aa9ec1dd00be54343a48009101e0b4416395171d1154de01e953584f63a1a912c2dd2449395e72b8456aa5f475c3a3550d81d63a124a6c46125ad1f1630a8e94839b365474a87c51d22079474180771d0a) (ReplayFast.packedGroup 6 0x29ca8695191d323a348a581630eee2044318426985be3a240ae8e9b1d2a073429682692a1a54641b78e991d1a03542f1914b05ba0b5c2e48e9f1d1618743a395330c6109a60898e810f7e19cc0898e8104d2055c3f08e911d2a017c056920d0e9a1dfc16f8e8901623a0c0568e1713ad1dfe22880731b2909a63f08e9102ba3a6c134877f1d3e16a4268871324ae1e2a3f0ce9502263a0416f8e8900be02b41a3877f1d3e16a4906874d0f6a1e2c22883a1874236523c5c0ad05be47d4744477f85be3a2474a80ad0c3a47d4339c15d1d3602c4741803100f63a5c1e2c4cd078909a60ae8e9b01623a0c01880d504d201ec229ce97078b15bc249426985be3a240898e8100be02b490687b504d23a7c17191771d1509a674a80ad0c3a09a216fc15d1d36114c16f8e8b00f202b416c8e8d2a32044c740805f05ca3a440ee876b0f7218c4407879f0ed21f94906877901aa03dc0e68e8507d20f1442b8d94878b077429685c90ba2174c37f820f02ae0f12318c0b11d063a542ae856f12823a5a229c15d1d3602c47418117022a044c74080ad01ee008c014802f039a33f41b7877f08a63a7c31885a909a209e406b8343242e077474887131c66066c96a445388a6365474a94f70ce51dfe0898e8118a2365474a81131d0214b4229815d1d360dbc05680f7005e1e2c3bf87bf83a23a123c5ce9508d2057474d80b11d06073403d80011d2e01bc266856f0ea6172441085d309bd1dfe02f91f90ed6480c1a18807000e09e4307885288a7057474d836f01623a0c74a81131d02017c05681cd1d32132474281d11b2a05dc229852d0bc617242ae856f1d2e01ec209876310221202229c15d1d3602c47418e9502263a0405680f70eca1d8403d84651d2e3a4c2b785ca86df008c01481cd01b2543406b84c91d3105761b78e8902ba5464a8b415d81623a0c229815d068600bc1b78e8905ca09e41ca8e8b00f2183c0898e8103be3a5429a805f015a03dc3b2876b100e54943c589571d0905761b78e8908a60b940898e8103be3a5429a80b11d0602b407b815d242e01e44eb415d9d2a546440a815d1d1a1dfc74f445386de3a2474a8023005207343df845301b25434a8c8e991d1a489416c8e9f02ba1dfe30882831d39114e74887e11d2a03dc0898e810f7e114c3bf88070ef20dbc74481df0a6a02c4741811500be02b4017921729c60034745845f05be183c2d482791d3e0dac9ca86cd0e02274a3f0c7bf1d2a03dc0898e8108a61dfc403836f1d12077c29a80ad05021e2c74684572a32003490b47bf86de3a240898e8103be3a5429a80ad068653dc7468e8f2a3209f43c58d951d0e00f403887530f7e14c4403860f2a251e2e1428e9d08d636521b7ce851d2a0dbc74f861d02263a04056878b01c636523c5c1df0a6a0a6a1b7c5a906de3a122d4c0b11d0600c42d4436f86de3a3416e881502263a040ef8e950a6a02b407b951f0ec90dbe1b78d948e6b187414d4633902e4cea1b7d51902263a040ef8e950a6a02c474180ad00620a6c30e8e9f06de16a603d8e97099e066c249436f82263a0405681df1d2a14d407b95390ec90a6e9a7894308bd02c674a81131d02017c056807703ae02c474487e11d1a16a4a8c860f05363a6c29a84c10ed6201c49c429b8e6a3a4401487e11d1a0a6c01181cd2a321e2c3198e9f01623a2408981831d0200c400d87131b2a3a1442a834324e60dba39ac7e10e6a3a323f0c6331d3e02c474481131d02075c03b8e95015a03dc0118029039a0b7440a878b01ae03cc6ca8e851d3205dc25a8e8f133647e474d8343068e53c4748478b8c663a7c0898e8103ae01dc74a805f015a12c426784d109961dac74b8e9b1d32201c3c545a98c663a7c0898e8103ae01dc74a805f015a3a34a8c87e10ed6201c2d484cf09a2132c74b8e9b1d321e2e2098535255e115a2d4ce9502263a040e686331d3e3a3414d878b01623a241a38e9110c23a6c29a80290046035ca8c81d7015a01dc02f87e10ed61f9c018938f0dfe16a42ae85612a8121860148023291e035a3f0c1131d0202c4744878b068e3a44746829b0c663a7c74a80230052073425884c101ae523c74d436f90ba0dba3c5ce8d01623a240898e811b2a2154742477ba5923a6a39ac0b11d12044c7408d951b623a1214dd5190c663a7c0588e8902263a040eb8e95015a03dc01880d505d20b8c7488e8b068e0a6caa192b28c6702c474481131d02075c74a80ad0c3a130c39a877b1d1a5464319834724223a423bdc73501aa3a540588e890c3a044c74081d701ee073416b82db1d163a4410c947f068e1dec29688650c663a6c3d9950d0f163a6471881888e6b3a540588e890c3a044c74080f7004600a40e6873501b2543406b8e990992131c74d88611d2d1cd674a84c301623a2430e81131d02075c03b805f015a1da43b591d7100e18cc0578d950026001422f815723e518ce74a84c302263a040eb80ad00ee02c4744861d23e9057674a81131d0203dc0118029039a0364a8680d71d3213242638e9b13d63a5a058ce9502263a0407b8023005200bc0e680b102ba0364a8695191d323a3416c928d244a4a5c13c84c71d3e3a6c1a182831d2e3a7430889ea82bb060c058815d02263a040eb80771d2a02b43198e9f1d1e0a1474e8d950c2249a2319c07702263a040eb80ad00be))) (q (ReplayFast.packedGroup 6 0x86474d42e382263a6400b80671d120b14a8c829b0e6a09ae30a81591d3d08660898e99099236540e6920104d61194a73821884d7044c74c801700ce3a241628d952a32225474f815905c618547458dad0f7647bc403874908b6001c052426782263a6400b80671d120b146ca95191d02099c307826b1d3e056427f84c1014d09ae00b80671d123a040898e99058a546426187350a6a48ac74d42679d02005c0338e89058a3654a8c805d04ce3a7c30e84c30e6a27fc8fb91f5101e00140ab84f884cf3a040898e99002e019c7448d9502b2185423589ff0aaa21ec053c0a71d350866749849509cd044e00b80671d120b146ca9519039a53241b78469096a3a7c3b8860f02263a2c04082e301ae0194740821904d60174407920d0a624a243a487b5000a01cc0ab8262843307741338e908227019c7448d95002e0b1425a951908d21dc430794c91d3e0dbc01181131d220ba410c82671d024bcc03f8e8303b60e82133c1df0ef508660338e89043201e425a8d9508d2005c162951900ba008c0e6880f241a4a243a487b50a5a01cc131815702b9044e0338e89043201e425a8d9508d2005c162951900ba008c0e68113241a4a243da852d04c60d1c0aec16b1d01044e25a8d9508d2005c0338e89058a008c0e681dd1d02044c13187bb23de1d24052800702d614b4983411383ba3a041a1943880cf019c1738e9f002e52b4229406780ce07340898e9924023a5c74a81131d32019c0e682671d36132406b893702b23a7c74e84c9002e365427694e702ba5422133c1131d32005c6ca8023039a099c2358e9d02b23a7c18682c92a32365402e934b0e92008c0e6827f1d0e496c74282df29dd099e25d807b02263a6403380172a3236541338e9d02b23a7c16493e90a6200f4a84430d8666077ca764267802e36540e6893701ae132c74f861105924fa443e4113a95a3a7433f8017802e3a32066c46929a1005e00b8112815f084c01e830d29a1005e1b287c51b2a0e2403280671d0236ec7448e9508d6005c0668967068e3a4474782871d0e084c01e80710e921ff48f780af04ca3a7c05b94f12a4a3a6a066c3891b2a3a5423580671d1236ec1a180cd1d0e0a1c74740179b2a0e2474a846b00ce3a240328dbb0c7e1f2400b83430da20db41438e87019b099c01e91dc802f3a3c1c485c900ce18fc3e486371b2a3a5423580651d02033401181cd29e20fd474d83e509825494a6c81df0dfe1c3c40183030c72210414383a71312169c19f85d3002d17266ca80671d1201946dd8e810c7e008c0e68e9128120774a9885a9a9de3a121c4c36507123a7c6ca82d30f6e3a5426184ff88d61dc21c4c9371b2a073405582dd1d32035ca8684b1099e134474a8e971d3649dc03d88052416475c9a1803d1d0e09ec74489fb1b5a3a447458389072a0e4431d44538cea3a721d0d24f1d350dbe74a8e89058a018ca8684b100460734a668e9f099e134474b8e9b00f6104c95793e90ed2203c90691d70e92482c22b94d906860e82199c1df03c2540a16fc17729c10b5e9748e9a84d3036403840afa3de1ff405780132799057601e82c92a3222540388e890e92019c3de81cd05924f3c44a8e8b09fe3a220acce9d02263a347478159050a3a241458d951d0e030474284cb02ba09a474a426b8f4e01ec74b4269a94e084c16295190046073413291ef0e92496c0bb94ef1d020d4c0b58e910a5a074c14d415d804654b474d80a7249e3a020acce8f1d3a54ac74e81131d1a3a3c1458d951d0e0b147429519099613b42f18e9b2a5a05647408db110f252ec74841598996018401181cd19fa05a40b58159069e150474586250ee5056603c8023039a493c0b48e9b068654b40ea921c8227536c74e40ad8a5a05aa055c0f32449029e7428d9502ee02ac05a80b7015a019c0538e891d1a3a3c0898e9129e20d0c8f04113815602d403380b1aa623a22056c0ad039a02c416e9296815b020c05640a782ee02ac05a8023039a019c7448e9510aa36c425d801506863a4474b807312261c4c3a783e7014e1e949ef8e832a0e174c08940b19d0a365474680b11d1226c47428d950e26178c0ac8333015905660e693df02263a0a058c177015602d405b8023039a21546d883431d22244c1f380b127be3a0c08985d32a0e4b243d2860f2661044e38980b50962173c3b7852d0aba056442b40b18e26008c05380ad9d2e12ec74a40a786664cd448f402380623a540588e83004612c426084bb08a63a6a011c0b11d06044c74080ad01ee008c0ae8e9b04d2029c1358e9f0b520b5c74c92991d0a3a346ca81771b3d0b5e053815d1d360dbc1348e9502263a047428c4d1b2909ae74a82df1d1218740ae8e9b014e0dbc13481131d0202b43df829a814f09a416f8e891d2a044c74080ad0b92029c3188e9f0c3a09ac74882db05c23a3474586771b5a3a643dd88072816494c74b85cb1d25029e06a826905be3a240ae8e9b1d2a044c74080f7014e5434a8c8e991d1a452c16e82d702c63a7c745877d0c3a54ba318c26905be3a240898e81015a03dc17482e31d223a2c0ee83472529172613482df1d12057474d80b11d06044c74080ad01ee15bc74b807b0b9218c474f82e91d220774940463181623a0c0ae8e9b0ade3a5c2ae826905be3a2474a861d23f9172606a826902ba3a6c0898e8101ee) (q (ReplayFast.packedGroup 6 0x291a331ca8702422e42319c4c10a6a117a318c6c90e31172623285c88c3312f49f745cb838e01340e245c9a66e13f22d4c05d058a47ca086c10d1e75169e93192bd073115961c193b88aab4dd4129860a8a670ec412993808a6304240ce44ff809a027a27cc12102f646a48d044bf8b2e48d222ec6630c31116e347915e88a74dd430443f593ce4a8a128c13904a10f0e09c800487430f247f6810f06f20daa1c4cff523463cd21b9c3b127260cfa1b7c43704b50da60fd923e86cb0ed40e243338dba05ec3c2887485bf0b7c199434787624e6a199c6af19790c361d8824515c10b7e16f8cae85c7106c249425184a2001216fc7210d661ad464d8be90b663f1216bc5c526b10b4e018801f02810b2e1658af502422e32165c12302522b32133cfb91ea205d472542658df6100a113c1e72271087e39483af08050866393944b20720a0c20041ff87620c54099939a83e71aaca48415d862e05720e6c4fb0ac905f61d9936482bb0ea49c393211ba646da0acc251027e0cfa089c0f10139016e1d4805a81c31a7c34b8368817b1beca1f8341021601340df809f0b16050a05bc24911b902d60a293f48167042429940b1834e36d2053c3af0809001e25b80e10ac2061c3c9878f0f721d6c24080070111019e37993ea804707940e0401781d64bd2005c3ab06e5002602893d28007000c0048e8900163a4416395168017002474494f700160d0c0048e8900ce3a046ca8e8502ee000c05b801701b23a3407a82c905863a7c7458e9502b244ac0f9860f1d2e4ccca5f400b80ce3a046ca8e8502ee000c00b80d900163a3407a82c905860b1c74f8e8b1d223a540ac846b00e60e543a491f11d05002e0048e890006019c740801700163a2ca7595348017002c74880091d12019c7408d951d0a05dc00b80d9072a3a0ca9b92748017005c0798e9900123a240338e811b2a3a140bb8003016e02cc06c953700da1d24a9e94fe80133a3c0018017017a200474c82c51d1a0a3433c8e9c8007000c74a80671d0212d426184c11d32029c74f400380ce3a046ca953900050016188817c800702c400480051d1252ec0058e8d00ce3a0400b80d91b2a01748f98037000600fc01e91f91d263a1c1a18022800b019c7408d952a7200240338e8129761efc00240b180ce1efc740400581623a340338e81002e03646ca805d101e48348f98f5b0e921ed4002807304ca114474a40b1801252ec005c0671d02005c74281d101e63a6406c8d9500ba203c3a4807308d23a52004c0671d02005c06c8d951d22077474281770162545c00b80d91b2a01740338e811d220774004920d0f6a203c3a4800b1d120d1ca9884bf02ba01a40668e94801702d40338e811d2207746ca805d002e0364004880f0e92002c7498113006e00f47438023843e005c06080bd1b2a008c13c860f27a63a5c13f8e9510fa3a72089c0b500ce3a0474881dd1b2a017400b80d90012008c0e685a923e5002e6ca803f0225002605a8e9100ce3a04000800b00123a1c089874923de07fca5b8e888227005c06c8d95004607342d4806c801302d47488e851b2a01dc741807b1d2e002400080671d02077400b80d9004607340bb83e9263e496c0cf87490e9e247c3ef87750f4a3a6c42b95070b320f0a05ac0671d023a440ee801701b202f46ca8023068602d4744811300f201ec0048e8b1d2e089c10c8e930f5e3a1c7428177046b056c8ef925a8433044c00480010686019c74081dd002e03646ca82191d1a03cc74c8e8508de05dca0c806e8433044c004834300ce3a040ee8d951d0a05dc319815a82270d0c089815d802e03646ca805d1d3203cc74293391d19044e00b84d5293102d60338e811d22077400b80d90f623652056d1ef04c5019e00b80d91b2a017401181cd00ce14b405680f31d323a1405a87fd0432044ca7782df1d1e3a241a98e911d2a074c16884691011044e10c80b523de005c05680f31d32036406180c11b2a044c1a1815d1d1208d416982d11d3e3a441ed87e31d2908d60ae8e89016a47bc089834322ee3a2c00b80ad00ce1b4c10c8e8501b2365402e92fb04c63a1c0058287101e216c0e794b88433005ca7980ac82bb533c089c0ad06ca3a5405a87fd002e02b474280f31d32019c29680d91b2a008c23484b5139213f422e8e9f1d2e183c3d38e8b05961d840ea82d6816b02b41b28749002e02b474280f31d32019c2968d950a8a3a5474d84b503aa02d41688e8f046a3a42056ce951d1a044c74482c500ce14b40ae87490ffa47bc056826704320994009845a84cf03d400b40ad82ba1d2474681131d120b14033852d1b2a11a474c82190a8a02b474d415d9d1a044c74480670a5a528c16284c127d202d600b80d91b2a017414d82191d3211a405a411380460734a678168816b4a2400080cc815b13043fe801701b2365402e845f001a4fa44074017802e3a52033c023039a05aa032c03f08de534200bc023039a005c05a8064802f008c0e68017068653b43df80ac802f02b40898e991b2a005ca8c80671d120b1410c84ff02b23a7c3b884651d26099c0ae92091d2e09ae26387fa82bb008c0e6852d02aa0572133c0671d12044c74c82191b2a005c16280ad2a321dc42328e9325f63a1c3888e84815b008c0e6806584ce02b403242198c3a09aa032c26700ca0b8c25d84c11d2e) (ReplayFast.packedGroup 6 0x2766079886088b7161c22d494d896a25320acc3b102b1275e07992e69363162c96545ad8afa16b24c8c0db1321266e01c8a2a915f1b3c4574783898e1e0a4cbc4cf24e513de0d084f6804300b401048898b0e22223b7c7210edd258e2bf936c9167193c459486781e23d621c6c38d10cd255e1ee948c92970ecc9d1494987524ffa2dcc5090b71251e18d93ae92871ae48bf40218032008247bc581218522661d18dee8b83170481348898e5251c22b8c5711f3d217e61d8c470b32310a3d6cad1052d089e2b782268ecf014c8d8463381ba4a42030c0610ece18cc13091f28ecf201c3a9806c8e07014420d849b08810fe61f983f90df91a0e34c87ac89bb258c86f43bf827604d42af425f84be07f41038ae684bf3ddc531418f84be2eec8108a4904be2eec1df8bad031e2dec10386dd10ea21144a4425f84be2ecc5968b81077e2eb426d80b71772190c375871f177a195426e868105da193c124829889bb0efc5d6818f16f6217c42285dd040e292212fcb8904be2eca25fc435283e181434e85f515d23dc47c2425f9b422ecc5968ad3077e2eb40c78b7b04022e0426d85dd10922094524825f173a152c5c98123279214646ce8ba50d06060c2c0814b0e86164c26e425f877e14b42a984351b71063e1df8bad031e2e7425f8bbd0b32097c5dd9021091619be337909484bf2e24524818f173a12fc5de86b90e062e9412f837b16e622f48bf858f0b1620c45698b93104a4f2212fc25f289a19245d9425f831e2e741df8bad097e2ef435c85990ece2ee40e1825e8e07160445e44bf971212fc5dd86a5031e2e741df8bad0e06163c2c0858b15a62e945c985951fe20dec5b98997149112fe25f88888adb1a8434c8e290ada23da444c18f173a1acc1df8bad174a165477344bf971216045d986a70e050cce0ab8332831f212c5dd902110962eec5c484bf15a6063c4448ba5165a1c8c1d7809b1e1e22645c94889897e4724569418f965a212c5dd8943097e2b4c1d78b89177a22245d285091cba4e34243858f0aea51cc4a3894b013652846cb818e91131abc1df8bad0b2e3b9a3dbc3af0f6d212e25f8ad31712211e2c783af1be512fe5c483bf175a12fc4248956897f211c5c984bf177a20945d986a7165a45842c08ba527922922423c4bf177a1aa45c4858b0e07458459644bf897e2eec42589d6897f26c452489d71092211c89a884b17762e2425f86b7133512fe3cb83bf175a07f425f8703174a164c2c0814b03062ecc0d6811b02464e645c9484b909621bc357888893af0efc5d68957949207f44a4c5dd09b62e024a2c6c31ce609f4a5749438b262ef4357876691133c145c04767970213741df8bad0ece1d145dd476797020efc5d684db0a5a2ef43b385cf09a21324444476797020efc5d684db177a02fc3b39149111346745dc8eb1176513765ce8bb309ba2eec1df8ee7175913765de84dd17723a944448845077e2eb48e98b8089bb1b142f88649295e4a1c751427784ee08c21dfc4dd077e292226ec4dd0a9a2eea1dfc4dd177625141be8b7312862b4c1df8593173a265c2a78b92928b252426e8bbb0e4a2514377494989ba2eec3628b9d170213745dd86c10d862ef40e18bb90caa190c228911f128b193c5d949438b1213745dd87250d4a1bf41da8b2c902309c413a86648ed7161c95147418d9a101c18b83db1e01137659684dd177a1c844eb8bb289bb40844a183bf0b26122c32a8bb910fe194c37f8b7b1df227645d944d78be24e2a1dfcb8913d61d045d98b2d016e2ee433c866f0e422ef43928bbb0d5e1ca45bd85d3128a25245c08a4709ae13745c98f051e06122c4368873076e0efc77c83bd104a20e442187630ed60c5c40887e7292a060c4ab85a3089a4d4c214847e92af02dc5dc917108a2109c5124741965a2ecc4f58721177a1c945dd86af0dea2e048108a471726255c7828ad310e6026c3a080b704922ee415f865505da1a02374c4270dd1291e3928bbb20422e045968bb30e422ef435780b704922ee49c586550bde40942a48b9c944b02dc1248bb90c1617bc4be4957970227ac3928bbb0e422ef43578f0510da20943cb872916f61bcc2f58a4903f6255a4f5cbb3165a275e5c486a712bd272636185f10c9225447548638936319544cdc4991771250e4a18bb29313048ca0e49438d4e2cb44a1915e92cf1a9c89e495f8b0e4d9a4abc1230a32231428f84f1174a109c2ba84af030602140d549438b0e2e2249cc1231bbd114e11f84529227024c7e44895875a0bec7d448878f8a44ac1cc487d825606b243dc65519b121e681b8fbf02ee3942432c07500ba036ca914861899613b242bc7b30eae278a40bd0bf02d116f62de8e5c902b14a43a3480980aa49c2402c5f12181188e32a8dc9110e188a401c1fd1003055c27c47fb80aa14a48b781468fc7493c7af47e1a0223e8c0bb8e1e8fbf0a3c3e2c2e504f10dde1d983768ebf1b9c37e4045808a10ac3af808882ff017c02e817e8f7f0ea40e547bd8a8a253a3dcc46d18611ede18084088f6304ec294900a8f1712d4626477f83a2082a3bec17712bd1dee2a289768ee704840948ade8ee30b4c2fd9185003a05023b7c6c90b6a1d8632e871485c71334171474780aa3ccc2214735805e00cc8f4902308851c4609c81330abd19ce3268de48cc7289433181230256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fb4a00860887ef17cc2fa917087e30fc41fb519da33a46da85fc107021242fa8cec63f283e1a9c49b86050d3a1a5c8ce51dd88d6119c6e051d3826a2ba2551c95303f608045514fdd9fba0aea8dbc9370c7e183430391b588763d6a8d8c4310c0946ae49b863f1d6318342188eb0a3531b341f185b70e3146968c2937a98d715f437e49c18a02151a2e5cc6b195902862e580a1138116f628485bc83df059c0f751a38d52140c3514b1782422c5a1ebc3d707b2035a8cfc3a7057945c609f91709d373ee40bb8e4a8cd70c5c42d8e9b0cd546763b3852aa2ff015c149517783da035a780c31707923c047f65171826e00d28b6c3c929793b8e5228ee2a2d71c842d78fc4a2cf253c1b8434587b60d1232ec65f0cba035a8b0c1350069430609a80148cf3026425744b98cf219ec25c4f1f8c8e313a4a3c10706d91c464a393c48cdb19e43368f1e821b0dfc9ed831122ce08f412591510d5604348608fa90e2204dc8b050c1821a43028b0c3110746459c1bf824b22da4f6c8afc1090285456e04a8440a2a30c441bf93b8a29707b493e4c3d90be165c2cf8c3ca2870ed489cc09b0b1e071a067c157019d44b617d828e8393163c0e450ff807a2792861c31703d6079c85fc66b06e1426677d837089f307ec27c509592de005278ac3cf07461b34a1488351e2a4f0a41bcf0f004d15a641b8568941f283c38b50398a023ea281bc119204f0dbc01a502585ea0bf406b50238b161aa435191370a42129a810c5c301ad403649283d48ec31b2c2e187608907120c61d500ba3423f3608d89c49bdf0c446f74d9f87c2367a7d8c26f29353a4e1da8e929f5f253c0e24d9b947e40322b6c56d1b3615ca6d0c8d3033a0c7c79543f58b5e0fd2400c1fb1001005600a8da0911b00544464511802a1442287c0150a1d2e4e00a8b928a2f005428b4767802a1d9a3e5c0150f950efe00a83be897f005425f47b1802a1ec2299c0150a650dce00a83728aab00542aa4735802a1cd2086c0150219157e00a855e9f5300548cf4711802a1c427cfc0152401002600a80089f3700549ec47af802a1eba055c01501553e1600a921a9eef00549da4f71802a483a7adc01526e90bde00a82f69c6b005471a4a07802a281a532c01514c9296e00a8a5a9eb300548da4f45802a52821eac01507a9232e00a88ca8b7300542dc494b802a252a79dc01527653c1600a93d29e0700548a143cd802a0f3277cc01527253b9e00a93829d8700547a24ec1802a4e2275ec0152585217600a885c9d7300547d84537802a14da758c0152045175e00a85d69d5300548a840d7802a035a01ac01500693a7e00a912c9d3b0f6c9784a3f8256048c51f4e9b929e0daa74cc5af11b64c942bb4e97a6d63a2274ac35311ad158e4c7945e83930ed404d9341039211f42b14e9381360af2289c02f0a253a4636785589d1f046c0024e8d863e0c440a04e8b840229aa744c5af27ad0fd6714868f07463f340cd819907e9052e2ab86cb02962404a2e4949a3561772229c01508a51086150858f0136252420e84210959252600a83a9129200d41ca94049127005444993870542143a11ac0e504693a1e00a8139272d3a16079928c9d07041c0b5499da75605aa00ac01513393a0623290989ce7162498b442b881a10aa484c40d1211094e12982be9cbb161c98b4df58e520ebc204433f9bea0cfa0bec13d02fa1a845744e5788ca411a719c57f27390d161d483449c6347bc3a480a49c2f12d422b4e05a73e156a6fac6a10a5516ae2d5945c9bdf09140be4ddf860e4012223c3b5088d2e8609e83b315d21a8419d48e380aa45aa330c6611cf2238c88b4a4984fe44ca330c661149239ba5cfc77b11ae3d7a405c4350b16202a0d2cb9f034a068c7924b9f800606847614b1796122c0c2cf8b1697372e7c5cd8ba09b7f1bc437c84089b770e9c15f4ad795ae003472b4dad80ea01ec75c4399874e0e62569c6b315a53686896852a8a2f145c7024d9f8e425272288c6a30a1f144428743658b120d92287c50f00692e4e34e8b929b3b193c6f24d97894a4d2227bc4f7267e311a6cac5e309c9266e038899b0076000a432c17510c933f6267848c911b02044464c8f80ee49e25d7c0bf01a613b25cdcbaf0b3e2e6a635d0ff198931062cb85951881314635492e0989b0f3c1d183988bb743cc2ed9090988f00ec071817900d9310e03c82c3241930ee07984ec90f721ec66e4bbd81c6036c7604bbb8e460f3c0534bb99f5e3722255c4ab0206129a5d6c09b1efd2e961f0949c973b50bc4624b95904e231255cc3ef1e721fac34294e88a37146c76381a11d791dce3b98a58829f21243f58207029e4692545c5f10c15053e0a785d88bdf17bc3054a4d949a2ae457f8121172d2a061198e7294ff059408c4a43849231da3e5c23b048e00d2179c0e905e61f2c10742cb85962a040958a42854706b43cc8795230e464c1514a4b87da1fac3f687d110de4dca514ca2914fe048c0908b9494532a2c514812b14952e4e08c855e97133ca4a588f9a97031b542ad4b7b8c9e36aa166c2d1059a41f25b9c25f19912c5612f8c1b162a07ec5524adf991e3f8458f4171822205c2569c6b50d5e2f8a568c4db18d518ce0e7863287430c6c1d0416183a20582524c46728d9291e3549424945701e46df4a25875e37d24f5d3e725f9) (ReplayFast.packedGroup 6 0xa3a1fbc333076a073435986410dae21b43e886d51bde0e1c0c791a10236271463d8c6708a20cfc0ab8a7a867f16347db816d272205ba199c333067e073435986410dae21b43e8862d031d0ec69c593ad07610cfe199833f049a24945a2938b07630fdc343433f96c20cce36a8559067e0ccc12481cd0d66190436b88731086063c1d88bc715ba2fd452a949317c21144a458bfb0d1225f21d8c61f02361a1c53d892115e50cfe19986d5067e15620acc3b128ae1554305869f02b10cfe1248585067e14ce219843b0a5214ca19fc3b128ae155409f833e8667073435986410dae21b43e8833317e236b658d8aab11ea063a199cbf1048a190458d8aab1842328c0fd8e8f0665368e2c691cc9a4f1a8477c41978052065a61bc72123e50f661ec90c2821b487c0864893a882224a3c5c3ad26791cd6015873488471a74211420d81d60832118c0e30f1505f6118817c98371a6c940417da7ce05f24d8c7212351232e2f991b08f6301dc6d6417186be05c2282c50513610186260806086f7148c3d8421986f6086217bc0bb05ed16a6a3b88ca871b0e5c1c641d981ca16a20c2c1d90309255e0688956928b19244a245c9807e1722299c8f10a65248635a89208e6b007439a41db81d2539200bc1d5002d001e0ed80068847108ca944b0588e642b2571d3dd1ee108360ea820c8d7f3b4435f44bfa75a12fa2aac8f10aa92b4e9238f8494473b447ac41399e0604e20e6c1cd17e2192c05b9272839b04b40c781cd14463f32540c64b24f1288e3258a811f4907360e692109287250c7c88da31835250e5718a23040e2c420e6c1cd16c2192c939462d9d9a2b1a0e6c6d50ab21aa42c283a7254618b41d3812d1286073411986410daa1b7443687d1070e063c5698ff514aa048456e4943810200a406280c711623e9a0e6c641025a1b5436e886b105e18b405b8387031e2b4c4a18c770a0616141d386a903e64d9c2f2834d033216b40e680d69287250c0908aaa95a7187c5e18a5515ba07ec78e462d874e18b400c8e8d073d18b609682d3016e205431691690f9604248b182ab15a631da316c5850d52487405b86d5189e04b440a83870c8210843168b050c821b7443687d102360c141938bb295a716143548ad2960b148c35486a30c4e2c12316c0b7025a205434d862d160b04b436a8585074e02dc3548387039a0a3c55f89a9055212bc63b4abf874e2afa569d45926cd108686c951b1c9d08c69f38ee6839b09cc17a828e825b4abc12286ab0daa487c18880051d7204b409e83c31d2604cc2108fa90aad04b695783b1039a3ae435586d5256204b20f9c0931a4d04b69578245039a3ae40029151061a02dc36a8ad303e6161c2c08cc1191a33540968cb283e70c4490f83b10d5607cc3958231160a2c1e00f809900aa3dfa582c6cf028600c4084927d01a63acc4d48809094d08c6118809900aa26a42574ad3800a046c3208ad30db221b44128aab160a30dc6464231828600c40848b1322963e120e6d2af1d7209140028311243e0ec405b86ab28ae04fc44f8f1f0abe1a8c11886ad0d9245c432083b118a21b642c5915106221b54395921519aa328c0e68cb292872c945138add160e250c587509b83f6514a55fcabf213543de87e8e5b08ca43da940c6a12502236a959c05508894ac63b5855a9d733ae4957d3e316c14a6608d8183035127be1d989eea52f2abc6128369163d0db618786d106ea09d41b686ab02ca4ad475e52958c820eec5638369147529265249312a52345c475e83409df30c4c8b8836f1df14a263958c1ca2270f3c507423184de08c20e4c42703913f365b08c770d6a3f34889425785f62d12121c6f5056d05f609e817d15d2095c12152878b5e1c84a2f527f82ae4812931c8d7080548e639191f798a231da803c6db1e7221b41768797200e0afa118c2a104613c7e78f8e9ea3eb02dc5a24b0595ee46f458251d383fa17727d8d2f126c649b278fc2a11f613ae605b8c769bf707ac0f4871889ef158427b4197874e00c400d8f591d720a7c0cb80d6986f510c65146b38d621aca5efc69d23a63d6a5e2c19b24fd092e09c824b047a2f1209cc3b326060d0409c8ef8978b0ecc7438ef90675190636a89370c7e3c7c320845d0c8e2f1435a9263280e36ac8a2869f0be6109c1a3811b22e237ec61b494b9296181c34f92388d671acc35a8bde8c833c7c31f86410c8e313c931824923ee18325bfc3b503220712320cf1f24c6191c5bf8c371e3e313c124863f0c1a109c9438641178a187c08d89c523e94a1e78f8bc5060e2bb27eecfdd056d2bb6095903e8c8319045764bc5a3d219045e24c378c8230da121c2431d3d4a062d783930e6d36860f38da0a4f317c4a1652738be250b45a2527188660c4c8b85039938a31da44fc6a92071226e44d889f1cbe11b47355269a74e392c23590de996f32dc2ca8ca49e3f3c7c05b92638c8e2d0292bc6a70ed5494e3e787d9069548fe35a8307286d48d608394dea44b161490ec72126cd486e1da9368a4231b542ab520f81860c0a904d355028548060278053039547f60f58370a3f30a641a88292a3ef10d48fac64118f547ce2d985eca3e316ec9934b7f8c822dfa8f4d1e90c82191c629517d8b121ca48be450f8a1e15ca8f4cf1f0c7e508a8f0c275295d2b861268ae0a3bf093c11f80348c13)) (q (ReplayFast.packedGroup 6 0x2e265c4817902ee3c2271bc46f08d242f2713c0310885389632288789c4716342c7843c9c2b52c46f04e13818612aa708c2971c131f141ff4dd7929e0d9a6d1c62b051d2f8626d8a768913122406b48f19b46387a455cdd717c222aa10ec8f1043a38162c293169be7137462748ab9156376210ec559043a23c2632c94b189d2b4656884db18c9184e6f986130c2a43926f9d0890c22424a6f7d51d2a4136b62388dac96731c9c24c8b389b5b11948259009259e3bb26d1d08908d24232195ce63065639b26cdc661189d0e061d583810e4e102266dc0552411324682190031dd24b3c7324c4b81b6038c75f48f191e2155a61ec8b316c130de61b8c3c854f0a9c82e4c419c2638542308e10987b3244713485f987a217c6208c4a9923388c2308e24986f30dc2378469212d30de74090a097f700ec01c800297eb38dc2308e389137038c1074661913619825f0c46f08ca3f4a59cc7df08012b2e23491248a6714cc565847308da3912565ce4f08de43624a5d2691671137626e8acb2a2a392a2aac529085e155247ec3ab11fa09344a593a097bf10d427248578426215c7ca4ba18a6a439259cce4f21da11a487145f78a4e37ca19dc69f0bee17e48b8833a9643190c5544ae78afa3a62565d4fd08c2391255bd4f921d52ac619c833b00a6453250ac2dd0cc9262687290930c2a43ca4a5c60324e250fa47bc055101200c40a1421d87021c9c1d5821c8a6743b4725847121a908768fb821d18a22d1210ec533043923c6459915116c119163228c5890533aac70347ab9eb63b044e64773a75a10d45ef47438d0e4eb421a858b27e23dfc027801523ca027406180f1092645e2385c6cd1d11147e281851f083615e2243d3d50abe3dda0c9d1f10e86121c0c980348dd30b9c38b46b39e6a19c4987462d8d0e10d48f282550029187e395936683932314226811b039116ce2d78f2c8ac710d471945559a4e0cea28fc503277a0d32278c43111ed0fbe0fe8b38876717c4523413997424f9c219813886e7291478e4369942a1dca1a3c16d27e90cce09d81351eb5094648d8f0526dd073632086d504a22f0c52a86dd10da21dc3cb87f1039a2b740fd836907de0edc59b82ed074e0ccc12482bf010a0d1c1c3800525321eaa1a3c0b704921aca0e6c2510c821b744368825039a2fc459b817d17b209340ff41cd84a22cdc0e6825114aa2fc45e1818f0c821b7443b87f104920d1c5f6854920a62f621a3c20707de0bb42b1433397e209460e686410d6a1b5c43687d1068e0944199862d031e04b41d9837324da3ec42d98721099617b42c38b4486e7147c32086b5169a0dcc2788a3b13122b1a28fc5010a920dca1d9d29516d50dce35586410d6a1b5c43b87f110ea211458a8f4907da0edc5638b5f16d646bc18888290b263e748c19350866709441a381cd074e0ccc096824506e6147c2aa86410d6a1b5c4359135074e21dc3f8800502361ba41d99255164a187c55b46e9874e3ec4978925701860edc27f83eb05da094a2aac6410d6a1b5c4359135129649b47d885b30e42132c2f6858718ed147e58a86410d6a1b5c43b87f1000a0fbc1f682ed076e0afc3d5804d22bd0dce0e6854906e50ece5908ab12136336a1b9c333048a0e9c12883470d6a2c541d983b102b223c4219843b15e62f841b943b3868e09441998b15025a190435a86d710ee1fc436a83ed076e1eac414890122561944a3d4333839a0e9c12883470c821ad436b88770fe221b43e886d5070e063c7fa91a1046648ec2a48b1507de0bb419980b70d650cce32086b50dae21b43e88dac84a30d1c32086b50dae21ac89a886d104a07341288333025a2d945b0824d004e2fec385800525de046c4628cbd24aa32e2199c2510c821ad436b886d0fa207340c78b65186d09461a386410d6a1b5c435913510da209436a851f066604b41228acb07661c2c0ffc1ff04a20014374855495970ccc096851f039a0d1c32086b50dae21ac89a8b8117f6252e666925519a91c2e5658c908667147c1d383470c821ad436b88770fe221b43e886d5070e063c7fa823306661a9c05b86b305da4c3c2ad939f192a4a2c55b43338c821ad436b886d0fa20ccc0c7451f9bde16340e683a70c821ad436b886d0fa21b540c7900b2342046c2a4870b18ee3c3c5fa872a868f2cf453186410d6a1b5c43687d112962b9c47a818f104a073436a83a7048a30846cd8c071c12048c609851f084e4e848a2860b051a1a7c15f8347009a050c08493f90ab5366e12283b1180928fe8c28f9c92972cf46cd82451842252c6028a3f22b1366e0e68a630c821ad436b886d0fa2063c61091a1247e301408d9399180d30de51d928b16992fee2c4926d17f63ec25fac6cb17e92fee2658c36876705f41d986a71c092fd628083f71d8a10ec2198f3a97c3046c8034b658a92009a5a8c5c520412b2e92a8c94947f0a34223494b91e2252a4b4ca3f1b362b2a0e6c1cd2421249616c82788c3f07ec8034563888e2f3a199d1a1023640e20e6c1cd06662fc459b896907ee10d45e743f784920cfe2c6860b295645ec2f9813b22c107361fb8b4107ee0ccc0e686d5124a0e1c0c78fa50c3e08cc08d8b6516c21a1c5a884510ab20cfc0ab8a3a867f3edc19f816f12ee1bd42b1492596c205f6126817c87ef0fdc1998c4f1b4630ca359c2b72256) (q (ReplayFast.packedGroup 6 0x1d02693c0050c8231840c78cdb15e5324677d839a86671a741998ae8977731840c7905314f50e0621d84330f5502862c483af0141095e12b8bba866f0c5c1d183c927860cdc1c048e9a57e23a42ba4277863209da5ddc5a916ff0f2450145ab82ca16aa451c1eb069916a65e78c911a4e2d140e685a9114528962c680350a522dfa451c6b50c82228c36c886b226a02dc6388c6d18f6410463f48a385f62eea2d4cb45192207342c18a25076a0654451860b11c6147c21f841d0b51349e6488d27039923163b088c49a4f1a9c8be4cdb825650cc76b86d699af16ec8f64cb785f60eb43918cb69923190400286dd10da1f446484cb7879e101264ccf81126532460c78af3179e23d453d4c7589b631d2639d19125c50bce16383e905e531ae84c949498cb1ca46354c3d8c4a366a55fd27b157d2fd6289822897c3178c76183e10e6d2eb605f8de697271a74570c6cb0a8d2afe1129310918b2d4450343d38e460f4ca4e47438d3e2e4a2b1c5630e8522ce2c293f08acb23145a643b18b1e2eb21d2c1072789001600283110aca30f2186ce3b1c6e2fd2129cec3229d00161d2800515c20c3455f4005800a094c669424da332510a002c005074a22cc12692570ab5093612683b0958711447db41ef81ae2d441f181ee957f094c5b14a67803a027251fcd990cc922ce63b8253116631f251ac50d147d26f6a6e94d28dd309e43e286e8914b4ba445249779dee49ec2fd48a5a4421c6220bc9770e31094e0058253061a0732208c4171e3637dc0ba8f8c86eb2f84533425396c20934129837522b10f0e7bf804d0226027425380c31e61033601e80cc87071b2c2ab43819bae0e6a0ffc20703fd064ea13819284a7002c0e64245946a231451941ad83f606b20ffc1fb158505f64de8dc482b31044793846f1cad04ce1038948800b002c0e688a50706337400581cd114a0e0c0ac8c9110f62afc12683c3243e00140998f5b02fa0c441d286ab0c160e0412288971d0e094c93d81b50d5a0e6c1db8705110620940ff8c928703002c45283830701056600581cd114a0e0c66e8c73157e09340028311074a002c0e688a5070632440ac805518ca10d463e424585420912632c1cd22be0e6c1db82b91b92222c3f88bf9156a426c59142b9839a33620acc00b039a22941c18abf049a0ae40ac8b6885730ae48a28abe85732afc1268005114a0e9400583830622319414683810c16094c34e8697009a457c15c855699234f8c55f4c73801622940e6838318552afe00588a5070607346694245848a0c440058abf05ea4a72632c90124fa07a41cd4c358132016247bc52911ed2e263678556967f03cc984924b06052ce61dd8cd695973f3c7ec84651bc52ac65c48e151b89298672d903b02f23d7252bca5721ed296e87c848294af295c729846b21e9295e23884631ca927be9fa8a78924b3c148a748fd9f2612b2452d159049a0c4445243419bf20d0481548a5a7722d82431c0d51ef9172e73d8c948b7b073463e45b98c9a3a8a288c01f0066020c288848e8aab50f423994fb1cd912a66d18298891347ec15b44838532249414a442598e630d21d5c57d1fa10e060e68b6886ff191c556436d935213721a0c46520590cee3618e90865f3a2c52b4315984e1092189c0d5241d0ae693e8dd30a8d092e06880bf060508e65518a60843b4efc2ba41398b7a12242dc41379c9e40d40bb8fbc825b172c64c8cb6817b1184888400b87561aac00580bd0b121ca437e40bd817a002c1bf88a510c6156ca2582890701043607285c8817b002c73982b9021a002c1bf83ab0496091417d803313de02f2086cb611166002c1bf8b610272156a05ecb390ab5002e005872906fe0eac20480bd06fe4f6a05ec0bd00160934702810d1cba10f2086c37f001602f4702828907560934029832f240e08742a683e71562050c084810d08ba313c09b8c91144e36b46d48e07034637c205ec00b06fe04b417d80bc825b0eac3948408817b0dfc0058e0507560d04a1f869f0d361aac66d860b16c1002e09688b306fe04b40058b6107563dbc1228ded03e602f2096c12d061a08e211ec07d010612a211cc12d07562b845b0413fa23e2b2c73f412d825a156a09bcdef1c9d04b6005837f043a0eac15c8555047204dc096813f049a08f475e86511c220be41808d9b175e45240b48f9f13821a5c9fd413f87560dfc15c8555043a1404a1f83b10d3e0c4c6938c4f0ca2109470884830cc104b6086821c80170dfc10e83ab027e218c18786d30016152ca258ab125c9002e09f83ab15c204b4328813f00160eac570830d09ca0c5459f412d90c608741b6812d141504fe19d837f027e08742a584e51166091421e84dd167d0cee1bf9158827f04fc2ad43159cea198209fc37f027e0be418a833b11fa09342728c6491fb50fc14a831304f10cee15c88fd0ca10c56272831506764f8c21e8d9a867713941bf864b087a37ca18ac2b9027e0dfc10e83ab0676291c18a83132522007c704827b0512296a704c3ab06fe13941a08529151637ca09fc55b06fe4f6c1bf813f06260cbc1478e09027e0dfc197829909ca192c627852909b90ce62329072827f04dc09f82b906fe08741d583392276227c11e86511c21309e6138031092139d6294949e800f371473c8da91be222e473a80fb000d38e682a84692095) (ReplayFast.packedGroup 6 0x3c0c26e885f121222442f380d31d0509b662882b31efd08d636383191bde0a3c1258e831369087610e815da81a427a096c96b00b2156445186c706321a942a98a9f1c76378a02cc55916c204b46279505050609fc02c84e509ba25bc40a8f110469016613a8559025a154c38f86c70d4a09c41368ea31c760164291835c80b309d42ac85532a0a09fc38f86c70d4a09c413680590a420d7202cc58b00b104b613a8b9b0aa62adc272812d0f722054291853302ba3b323dcc5590aa61b1c37786f50de63ebc568850302b904b62a984e512d627bc47b853314da04b410e813712861ee2096c5c7128604b24f7ca9f043a27ba5cdc55312d609d455b828304fe2e6c61a826d02763a7c0ae896b04ea2adc141827f173630d427288151e0930d62a983b509ca16347d781c327ea08d41ba864521dd2b4627285c71e06099ca6b885f15a231d25cdc27f050609d42ac826d1736051416990fb186a140c2fd909e986b13947824b9b8aa62a7c10e82351e352a7e27285c71e062a7c42f8e4d1ea62c5e0bc9032956f09b455b85530ab21b1c35289c5027604d440a8eb300692ade13a8559156e154c36386ef0dea1bcc3528e3b173623dc2918c35162e3be43e54b1784ea07cc58b88fc986b156436386ef0de61a942578b17809a2c5a5cdc2750ab22adc2a98e3b0d8e1a941368f15173630d412387cb1d3e3be261ac275129609b42ac85530d8e1a9414c8c3b1c223a7c2908c349c23154c77c8e109e2b156436386a50a06378e77c90269737171c096885f1c9a3d4c0bc8a6c956f09d42ac86c70d4a09b4141827f088e2adc0a28dbb009a3a7c58bcef902812ade2a9827f04da162c55b80599bc6016255bc275050609fc2238e3b0ab21b1c352826d1e292a7e2e38f632782241455b8b9b153e24b458b4ab7956e39323dcd02b0f7240c278dd3f514d904b609690329e2b10dc2908ef9006908d627293c106863d8c9fa83751c9642dc8338fb901f2074411a4f1186c21f8a784c4cb1f050d7650785fb06b93c1626e8ecc9e07171c2728375153e43aa334c4cb0cd13be618d918a8043008477bc4350c193bbe343802080b3016400a4eeda1fe346a484d08f20d243c4870890921ad1c4634c87109dd31bcca0d4ee7977631e276fc4d10c793b5e84484c1211d25ae10c855712d608642ac47dda3d21f72768ca4d0caa198a766c5c70386191442f90f09d7b19243774ebb854209da285c50b27f6151c26685cc9d731cac7874eb3a6820c5c7f94a3f947e3e0a0d2c1a51fd2069475d8f1086570cac8ba4eab9d82145a6e8d407006a0954758432b865611a42379104913b1a746e88e9e8cdf19bc44e4ea5923607cc47e4e538da6394a311c6b70c453a8e352871f228129fe18d8a7e9d3348cc7524e918e4a3672747c45120993a360e18eee8aab15549d44e8b8b325302743c2831b590cce8da83329d0317f41994b21964229b273dc6c70c924782581c1fb160539ce302860700ae145a72ec6c70a960c644518259116a42ba72dc43108723b0266ac65519a9395e0e18e56874b1b441d24e5790f64322203c3a7080d06ce8c481b29cab2c8c0958c928f83503c922447d92364dbc213847d0f8123f647e84e49bd7150496643379bd61b4c19b4e53863651aa10cc31707920e8c10c4e3b85a61412248cff30921238e2c6813b11c62ba271bc2fb16c538569ab918c9c2314141b7915691471b1c35287118d3a1a84388421d929e228c10e4e09862e0e9c80e83db141d3816836906f08d231026d6c6cd1b5937de9c792e6843b15fc10e42658de6099210ec50304390cf61879305067937ce13a90129bdf014c12c43a5874a404a6f3c317090d2906520830294ff143453f4de381320052012c2a10049377635487c91f352f864d886cd17c1375e00c802d088651e26e9c23b0f5e51143e54dad87b6216a6d4c3c910b50c66017831904da4f12039d26b00e5025e2c780971bb931ee04d83b50b1e271463d81c69b4708ec12390c10f95349e7278c731dbd31fe28185bf291121869c7886084bb04ec12e4c7b82125002638d20104b12b1e5638cdb1699319e018819c980b014c95d8140975709d42fd4b1196222eaa35acb1f17e61ad4183948b155d2c465508b1111ea2faa5ddc50f18ed2bce18082f924ce035a551cb8f23422f5209cc02d02710d1600e834484ef17e413b4423899e108a4f5d1a3204501860ef806092fb141481b437b826a0dea474c00525590bde2c582f6863f0c7c85f484387ce2a8a229cf151fd90d1601584528597067c165415d868a05722f7caab20a632322d4c3af2985143e8fa8020867f3c1428740218b5217bc0108b4510860ed44f5833f087610cc1da833105422892421c6d50ab600842f785890e42486c5a242578e421c54995945e804316a42f7884304ae2d1418b8021067e10ec2198a250bea0a84a084873862e459c1cd4843800a2eea2f7c843168a17bc69386a72449210e12b8005168a063c63d83a70d622c5453d8c0515e6048480345ef8bde095c69386a718fe2d1436a872b108615fc9b3484398e230cc9208c6c8bdf31fc69385490c821b74435882f10e6210c63d8b4518ce30cc6d1845112fa17bc28183a70b0a10ec21988e909120e54569451f8afe147a6d1cda31865147e0cd851e9b4731ec636937718cd2b8e1d383db15c6)))) (q (q (ReplayFast.packedGroup 6 0x6742ae83fa867b067c00490870116423470f870f132a033476540098012387a0edc1d303a242140b8c1711f45005e0d3833c8013404439c8fa303a21c3c02e80010116423406c9089096a005c077907f0a221d34621907d045a076c03d807721163fbc08a800883b700048089089002e03bc83f805d0e723e8c0e8808b211a12d406c870f0a221d34621907d03b60e4484241dba022422400b80ef20fe022c84684b50e1e01740ed87490a611ce6000848d0222537a387c48d00021a7c34d80bf1a8e26743f045a78aba0fec84545319c3e1446117925c828f01542948311028d12368088e1f01164234118c23121110cf66f58f36858714c47f74001858642240009011002f3b2c70f80390116423425a822f01b2005c11887591026207426f85d3175a157406c80bf08ee02244a08e20858700041178e1f2022019492e82c30e9108c6296854504623e8a161c7fd000201940669087202203bc83f8e1f0116423484484b500c608bc6a386770cfe424c84882c3210a4b24307862524ee14849d2908a85870edc1f481db07fe25c2066c0ef20fe387c045908d211212d406c80c301824ccc30786770cca424a032d0111c92387a000c0010116423484785d520210006847908900023b2c8088e1f001b022c84684b7045e03640068017845e022c84680bf0176351c905874d13221f840bc8a831e6e041c741852d0da615044a68e17210e102c02a85290ece0cf2006c81d09bd0006844908f01164234077907f0002003433b9092801b387c045908d211e08bc00b800d210d005e25b803f19c50036845901103aa03bc83f8e1f0116423406180c1001a41f416194a70e710036028908b01de387c045908d001a005c15592a90441005e70f80cd20b50036045908d018603043a487fd294e49da000c0010ea6208400640018116423425b822f01b2000426f400d845e022c84684b701b2137a000d0111c3e018c045908d096e08bc06c881d1032482c03280170002323c00687e11fde115c156c52d129d0196077907f1c3e022c84680c31a8e0b1c16482c3210a424c83e8065091a223ca37840b0a220ab4429870f0c1e169a032ce1f0116423424d8065210d000602e881d10321d3400b800100dd388679b8deb211508be478808b81e23b2c70f822f01164b8a6f5c19f03463fbc0848e2090e31d2c134c75708ed08be70f805d01e23b2c01c8075202203cc83f80bf0176351c3f0817915063cdc74181070a5a15148448ed7211e075475882690e921d343fe81db10e24b5c22b908520fa421c2058deb045e015401a4eb19c3e40443f081791e6e041c72ed4510a520014a004e498fc205e42a292351e6d022e3a587571c3e03c4765803901b2022a71cc39520f9389e7f787bd1f452a0e8088e1f0fc205e48f18f3694372a0c1008a1a9a2f345c37e4e15876e164c5344ddb8d4a1c7ca414daf8d4e44fa200c3c908012e260e190f296fb00145c74aeb8492143a534d1e910fd25a646591df1d61221e3618b88908725a45348aeb02422df2252c3a70d4e09246ed860d094a36ac34f8ef7280e10c405b86fd12ce127c4218d9d0ab5210e00288871c2a05143318daf0473210c11c4daf9e2e3c9478c8daf1e5211cc0574e15828a48f458a8f291e2e3c9478c8daf0c8602ba252c3ad05f612926edc64f074e259c628855a894b1bf425282be88634ca46ed89c5076a44e4084807f0d4e385412a843126820e5c7f94e15938a0ed489c810900fe389c8e18f5b1c29389e1da81952271376e99483b5227201fc4e281090d2e376c1248e158c1610c4708c2a100691c2626d87089bfb1bcc7b441b3824223d40fe81b29bcf1254272854f0879378e07191e6974343c45d08fbe9bbb180c21e466f896e12f4890466d8b3219b43374d9f800a063a30cc03901b6186492c80889a2313248bb41198d3a1a7c08c4c758a52500262ac52108852ede0028bb6939f00744e749ef93de315423584671c05315682384731bfd02f688f80bd2249187672886110c3a393c1418e1e986b15742e34b9b8ca211747aa42a383fa165c1514ad1875e1a9c391913e956f1b0c75e4ab3828a3c7254fc3070776471250ac3cf07461c5c50a8404952b04a40a78a6d8fa22094193868b20e91b663b789b11b3e035a358c6d9246e1ac462a425584aa090401a49ef9c72381a4dac06300f612ec9064953858a344219ec33d2801210e4a9884303fa30624a3c1e91d05242697c8de69147392472685611bd1130e261846308e237fa110c221000a0962438c0df1885217e259887080231dd43fe8535098200446e147b9807e01bc57e80e3202d144e28982248bcf24a454844c3a07a11ac6fe435d8036389a16dc2db11810c667928e0302ea3e5a0d2c8b9034a11a450042b38ca2117481a4271898a130c870426d80360c6c968423594e22acc2288a94843b1c7c339412d93b2299202cc12d00b236b20aec2d302823b044a3412d80b215642a9812d0c9a05743e483a482bb19cc37a86f30c9a1b1c18c88a30a560a546ee831b2026253c31d8296825b25ac02c85590d8e154c096815d026a0c5c9e2415d8b1a228c10e83b51f5e057210ec58d1cba0a3c1258e15261203bc3df412d92d601642ac88a30d8e154c10e812d102a0b4c11a826d0f9645a44a3426d8aa6149c2e38559052a0a3c373826d09ca) (q (ReplayFast.packedGroup 6 0x5c60068f370002125c0b88ecb0eb603740d387a5030e13b20d1c4c7000213a20c3c0090ba6178c10581d5211d05c60068f37092e057623b8eca829303e429a94a91b85051e2968535129e3e8a0a1c00d1e6e00240f581e71f4640447f781a10efd01ce57e926b10bd01160028140801b003470f85d3211201cc84688f1096a039c26f8045103901ce0a3908700e6219c765852900aa00342f1908f202217a40048e7522be050c24a8fef1626422c0d18561143d051e00690110bc6423c0ea8e1f01c63b5c84480630ba60024232803f00de1d243a7874d0ffa00443d292d71f46226c296810711b205ac4a388bb1362421490683bd14e1042e3d1874d15fa387a039c0731d9606f4006814700e63b2c80881b51fde073c0cf800d0ba6002484680eb04161e8c3a68e1f11e24972039c19f1c3e4044085908d11e201ca085c10b1fde06dc00681479a8e26a2085d0111c3e00e406d800d033e174c00492d30c6503664c880db25d501ce075800900724bb2032c0eb001201ca022ce1f00124a3a006d01101b20024006804500160cbc50b4045801a01140a2400d9c3e042c03290870012067c0a3908d001a2654765400d801a067c0de81b5037e3fbc03b81cf01d600246a38e1f00ba00fc57e82090e921d3c1f387a50416136440782c105de41fc96f875f0529051e0008e1f01c605247f7814702ba1d243f991490f06423c84588692111057603290871c3e00fc00480d900dd051e03290871c3e00fc0cf8009028d052603290871c3e00fc0cf8009036a051e76580890eb21d3406c8990821701142ad40d980ca5142046c30724a64682032c0450aa6019400484e506ea4232032c52d011a422402280091c3e036484684a1092a3b2c845806508d642442ad80550dce369ca0040d9a112002423490110462423c2ea8a6a811b0364022835d0ab6351c362808c81b301142a9408da6aa17f4300829480cb40044c84045a02214542948e1f210e5144071803f001201bc3a587f908564222004c0092021005e0838c74801b118484440099c3e00240bc8f370fc2041c0719089001a3fbc00b806501161454294908728a210340028141009a3b2c0d18044811700140a2406583d2249a00bc0651dae42240bc8f370fc2041c071816b0a5a001463a908728a200fc99b92d6801b019476b8009211e07540bc8f370fc2041c071805d000201fc0f18901129e205c29680171d9601d4006819f03fa3bec1ca855d20fa4aac2d182cf1082424c40f92a1211a23c426f401780fe06d405983d728e613fa006c94f0a8214b44809089020e00e400b908b011600349a284fc811714b4369807f2112351c8ac82251f36421ca28934525ad005e4a7854112021b4c03f81071a8e3fcc3b3915900ea253c29681e3020e01740008c75001a421c96b87ff24161d5c90689a505823e7c8464009862e0022006c10718ea513a004c0091d9601940bc8f370fc2041c46c852d21123b5c72e800d028e421a006c40d2526115a004c69f0d36019484781d502f23cdc3f0810701c601740008d47009a02340f481e31fde0c5c46c8009013e45a4904938b0a52514462740099dae42242968077210a0344026807d033e002411680350816003422b920b241a0b1c83f82a90549003647894510942263a004c07720fa0b346678769001e1f0c4b64001817602fc000869b202200347658e1f002e067c004817915063cdc187804d02b900260068ecb1c3e03bc83f8009211e4044045908d045e03640a4810b20f9052602e81d5096e310c3a6925c821700347658e1f00ba03bc83f8009211e40440ea808b211a175425b80010d3e1a6c35080d91a8e47541c88fef210a01dc1f48998802f003476580ef20fe387c004908f20220754045908d096e08bc06c80170f461e943a68a2b0cfe41f4848810b0f722744037908720b600dc30182ab0441042e00080bf011b0c5c5414017801a3b2c00b80ef20fe0024847901103aa022c84685d50002036405f820d04160fa4842835f15050036004908f2022022c84685d5096e08bc06c84df10361d5c046810b1e6e404400680bf033e068c161410b81164234004908f2022175425b822f01b201040d39243011100362ae800d02e23fbc0858ecb03464042085c009000215740b8834d1fde00340cf901103423cdc0858311029105c6045908d0012423c25b8001017e0e4c8428397062e078483e81711d9603bc70f907f202228ac2ea83e90f4a2a0c44d417180020e5c83e8079072642141668009211e078470f808b211a002484784b7045e00e4a7a400d801a4042066c53521110036004908f011642342ea80cd1d96387c0069088819b022c8468009211e12dc00080d9017e03bc70f907f202201742ea81d5002e033484283e9058e08343cf883f191e168c1568fee819b04441af8168802f022c8468009211e40442ea80d91f461f843bf87a30e9a14c2004c001045e022c84680d9091a40440ed8009210e387c38787b9007e1d243a5874f0f121d5c3d2833d1fde005c4d2820904163b2c2e980ef175a41fc2ae83e9030e42140808170802f005c7658009210e1c3c066433d8012421c117808b0e1e387c3dc87490fe60cf4000908d017e04540ce891f0b4d005e0049087045e022c3878e1f0f721d243f9833d2022000484680bf0346005c7f7908b022a) (ReplayFast.packedGroup 6 0x68e7898f06832f4e2c28741878a0615d471990b31ec90616360838282e3183430285f323bd05761e683d70399056e1a7816c82a7210c33184511439051e6ff814382e63762085d3e10c0d03fe18b8c6a81fb1adc4c040e78be6182a06fc02f1789036630985da819b1a9c40240cb929e1ef499140a9874e0afc12180991c21027646b841680e7048c0908b6c80df037406f902880cb10c4575405f87460a7c1e5839c8093013408481b50281010627a81c8802317bc6cf400f87762602006c5af1d120ba439b4009818a079c08c803480034044000805d1c3d00060088049211a03ac007908b097a075403d800100124832000c0651f460004004c04911e21d34024908d01d6003479b80092762387a000c04900823b2c02f908700a201f4008908d0baa03ac0ea8593001e003479b800900021e8c105820f033e0684177809d1b2e3fbc83f82a90562043c77d833f293615ca032c04900823b2c02f9087002242342ea80eb03aa003479b800900ca41fc03787770ef21ea43d1820b033e054c903907d20b6085494d406f801a3cdc07c80110012370c8444065801a3cdc07c8011009242342ea80eb03aa0024177820f0f4642243bc8dc280bf0124008908d0baa003c845800900e5012602f908928a201940068f3700be421c024801103aa003c8458009019626d43a6806f1c3d027e92c848080cb387c02f90870022422400480a90582003c84584bd2666183c995806480bf027c7d1800d1e6e004406693c70ef21e8c02f800901b202a43bf85d3030e3b2c25084e481b3004404f8fa3019a003479b80f9001e422c25e81d500f600243b280cb81c6387a04fc00f2116004425e81d500f6003479b80091c3e00ec071809f1fde078c901807f00020b0406b84cb21260b541678e392109027e70f800d1e6e003c84584f70021017e0068f37033e069c4338eca80230044478908f000248aa008d08f001a3cdc004800100be387c01d80e300de1d2c3ab80110992178c27384a102b90046004800d1e6e423c70f803b01c601bc3a487892112010476580111f46074404f81e702150046847805f00823b2c028807d002230fc844800f211612ec2098009001a3cdc70f803b01c601bc3a487fd08b21af4031807b0002351c0f5809f039e076c0e98fef210a043c9e58ea906c6424c93d8617006a084439680fd01fe1fd4065409f80fa003c84584bb08261ff422c806300f6000440782c101ae1344032c657212501060068f37034e010202fc00f2116422420984bb210e027c22c80d901ce017c07180e920fe276430e405f81ce1324007908b211212ec2098011210e01943d08777001a3cdc031807b001200040a187630582051c7d180f902b6017c03e80d71a22079c8428fef0772486202fc0010022039c264800d1e6e421c007908b211212ec20980d900ca018c03d81430ec60b040a38fa309ce3b2c25681a7037a163c476805e828f07aca3440e7801e422c84484bb0826421c032809f08b2018c03d908d01d6039c3b18143839e074471340e78c1e0b0432b909309a2199206cd087001e422c00485d30bc64234039c0731c3d027e007908b2112104c3ff80658ff2003479b804908590046844800f2116003479b852d0a8a13f40a18fa2801f003c7659011001a3cdc0d38041098e05c40d1400fa11240440328497211a003479b800f210e03647f78077039e039c0a3809f0022020c00082c101ae07b484282cd058e41fc1548a670549051e00680d900ca12742f040e788c212d4206806301d6012440787f70859036604f801100ca125c846800f210e118425a901101d6127404180090002351c0f380d7058203640dc86fd0bca089c29685451f46074456b40d980220004041809f03ce035c160856f00ca125c846800f210e118425a901101d60024277891f1f46006c0e88ad7013a14b40cb83dd0ba1027e0328497211a003c8438461096a4044075800d1e6e002484780d903aa175410584df034220747f7920b028e2532008c065092e4234007908708c212d480880eb001a3cdc00484cd090a423c06c81d50baa082c26f819f034220647f780111df63e8a032d011001e421c0068f37001200040d1908d01d6019406984b1099a133c844908f01b2424c0ea85d50416067c0d0809f1fde387c00d8afd266606743a4855d107e19542d2406583464234808800f210e003479b806501ce14b42a290891f4612d423092d7028745749e340e7a112387c0d1908d001e421c0329011001a3cdc0048afd0e921e2407385d3044e042e94f8fee81cf00240d1908d001e421c57e874f0f4a12d40318065202203ac041800d1e6e00040a180d70582039c7f7856f091d039e03b81cf0342378a032d01103464234075800f210e423c25b85d51c3e11bc03284de81b30024007810b210d003e0068f37001e3b2c0df8041034e4042044c49b1e5d003e02880010936027ca0b841b087e3c3c007908d098e17ac273400f8002126ca0b8051013e106c21f87030a2a003479b8e1f0076067c8448083001211a4073806f0e96476c3d4812f01ee003c12a823720b5010670f800d1e6e010400488f101b1017e02f800d1e6e010400080892a7606141609177210906fe24a81a2837b003479b84d500123e8c0e8818708ee10543aa87f31e8625048444187801a3cdc9e382690eed))) (q (ReplayFast.packedGroup 6 0x3344e685f3074e0924a1587ab0a9205949ca8e530a964da41c582830c1a008477b8529084a13941338ab487170924a1585f30bea0a6474083c915c61caa1c3c3ff0e550dfe01a92fd02810c6e2e1872a84db1b4c1d085b10b86132426680c30116059418d801b0da60dfc352854b25fe09b41c384a50dd64fd44a58a6e870f12ac3798d9c86ff156c292838706fe12ac4b7437f8116143418d80cd06fe3bbc5b989ef16810e1e354861e86ff00c400d8029005e1a9c1bf438386f24e521bfc6011d550d8e386872a811714a4045434f86fe29ba0c3c6a71cb6180428b40ad8b76001485980ad030d0d165a6905314750cfe0128026867b0f441bc925e865f334c63e843116d10c8e52283119a1e1bf2187c0c124a10bbe4018ddf19150b6e26d91d280e7284c0398ad902522b2216ac50922610b3e330828d09b90b3671d83c2858700145da8aad02422c7215cc0c90abe3b7a156c2dd05b507fe0ff8a11145e080451b41ff83fe0fbc55d429194362962135c05711d106ee1da81ba84d300145c842638a92098c27280bc84c744442ac855b0a2a29bc73f911f007e14b421587f70ffa4b5c26091270a8a3f8c0bb905884af136ca604237800a0e1a118c37d000a08be2a58058845b1b342dd850923e23f1418b83db0e3a1e9c37886f507323caa10dc20f189d06f627d859f1d3246ea0c9c5892435056e26181bc82972e748d040e1883a315206fc11102b5036e9d6814a815f00bc1a240ad8b02064a052c1211b99004e5e38c4f01b6004c0568c57014a2d0405b8435084e47a4358886d104a1f4461c8fc315dd02b606d80a508622d02052cb410492143c62b4013989e2f1c06f85f101b619140e180ad0c1a02bc00982851ca2436c83580e5009601c43a587f9085a103487240138026386c7338e2d12a6012c3d987f9085a1034738401381ca004c84e905f009601c43a587f9085a10348524013858a0384838803f00260292070c03d1c62254a057c63f189e17c4070828d050a41847209083015e216443786b118ad02be057868081c318fc34b90b9050603846d483b704361ac475688771c3a300210dcc5b17fe03f466c40ad8be2070c32280db049217fc056821b21e642e48f4827b1312336210dc28704fa43248f490c519b102b60e18645045a09f45a191e90d62444473f90ab10da00fc05282c50fa21d2410d80ac845b43cc8f48b4281bf313c30586050c960a24145827f0c8a070c0008e512172436c01f80a5058a004e3a4874b23de1fe413180130859036e1be8e7b0c9e3a44322820b045a183406d854b236e3bdc28f8ecc81b7037c6ce864f045a181c306837d062e1bd41cf8e7b0c8a082c0e1832101b645bc218814501be3674327822d0c1a0df418b86f5073e39ec32281c30416181c06d916f08620c8411740db884e41ac7ad91ab006e014402a8ee11eae394419180db15da30ba06fcd9d0c9e08b4306837d062e1bd473d8645038643e47488321004e447406f82311b1208ba118c027038619141908109045f210c7ab40df8c8a082c2a591b701be3b32116c2491681089e8f486dc844308cc08d88dd1ddd085612484a50a1d08461bc9260841f0bec44a82490521010641288390081066e281858b18fe1aa41d3840706623ecc0cd8199053e0bdc06b420d8e3e1b04704420baa0a2e22104c37904ea44b20f5c6f50de629020f1c8d323a9078617d8b7e83b72ac41a98a608393232c6e841bf82ea393a0dbc6ed1ea1052e2c5862c801b1c842d7800d0c6207240a586a9069a0e2c89e414b82960fd42d787211f8a07320a5c1bf029600140ed8a2907ea052c00685af0e4218c40e488db036e00148b5838b070e343c89e41db829614242ab41c982960fd48b585bc837f260c0dbc005001a16cc32f85af0e4218c4473857d162606fc0e489630aee07940ed92871d8606da0edcd890d262a2a0e4c1db001a06fc2f880050d92306c8d18144837f15f42d78b13000a00342d98c750392078460d81450d52140c0df8c3c83c307240edc14b23924a1c0df85030aad07262be85af000a258c2bb8195028906fe002800d0b66197c2d787210c62239c46d81e51d864c040e441b78296001479985571f964c520a5c00d0296239c2be85b30cbe5214761876f0b5e1c84573863107163d020a5c7210afa1702006c5af001a52140db8a3e817f190c58c400da2d600340df82e7290a06dc332400d800a0fd41c381bf001a521447385af0afa076c328814b017e22cc4b18e3301561254670828e83b706fca4281b72616076a05fc0bf0296258c1358e3283b700141fa8387037e521447380ab052d06fea4281b707ea239c2d787211f061c2c744871b000a1a6446d81e5070e06fc0ed80d90571076e74282e50f5906fe0df85af1f0619420dfc5af1f061c2c74486990afa15cca4281b7001a06fc0a541b78b5e15f426384cb1d2d0036a4285af0e42076c270800d0d321a3c46d89a9036e0e2c38d41b7a90a076c2be85af09c2003434c8573131628fc00288e717c206dc1fa932d0cca0b9c0a58387030e0a3a0edc1b7290a076c74484cb0019076ea4285af0afa1a642b9800503930b4c7e5400d801a199474441b78e4215f40e4869911b606dc70041d199f6073e6c384651afd072600685af04ad036e06d92eb133506fe7b98e32837b412c82184651c0d) (q (ReplayFast.packedGroup 6 0x3be06582fb032201fc1d387cb057d032e2a585491d7202b62a5802980120e9c01481cd0e4631445dd8249001200a40e683a7247100a61978028813309246dd4029996e00a2015ca2318ce0e72014c549001208dc5b9802b001208dc2a48b73005202640028e3b00fe15245b9885d015a042406540ad8d5214047ce800502823d6c1618f1c81331524280801b003e00ac2c58437013212bc85882f711f900a62a48b73001208dc4638029015a1524199802a815b00a42a48b73001208dc280836f005500a62a48b73001208dc00283a7005202b442e8e3b0055032e9cc8cd2805300b403e802913be241a056c6a90a023e74463854916e6002411b8005015a032c71d82b30b16152436585631eb610d40838f7f1382024c8aa85c309da45e2065cb73046e00aa056c3b319a500ae2728425206100a6015802906fd0146194818e808b00d442e8efc801301140048171062e1b4c28086a9157e00742c686d3062e05c4004805105160e9c00292fd1b461aa47f99341015a0074354858d0da60c5c00483a7000a4bf46d18ff326821524272408b81c603a471f405181160142056c6611861022e0b880450a961942028c01d001205c428086a90da60c5c1128045157e27347ed93410a9614b402891e918f10076022800902e2152c18b86d30a021aa44e68225157e3f6c00e852d0ca21174028d0351c9e438c87480cb21b1007600e86a90a021b4c18b8171001201142a58abf0a9227341128fdb0a5a0a1c145845d162a4144703904320960434814401d808a002c0048171062e1b4c28086a9139a2afc3b883a70a0214ac379801c808b00241238275062e1aa4369854b074e01142c58c5100a200a40b28e5306e20fc4077808b0a9202b418d8e0c815b1aa4369831702ca0dc42c58e5307e215240048501021200a41d38c5127aa08942a5872b0b16002405683e11efe024c0f740ef862e1aa43698045074e3144028827502ca0dc42c58e5307e2152c2a4819b074e0cc43954051808a162c18b889f0a925082022c17118ed00761bc82fb080100260228209003a00242a58105177631f2004c525074e50ac0228317003a1b4c28086a900120adc15f80510bae09d40cd4009874e50ac35482670dfa0114154827702e21c0c02880ef04c60c5c00e85490a961b4c28086a9139a4f542eb844102ca128404d82d704da0d44004928d0c6d0d4618b8973139909b613684d285af1b4c31785472a1e1caa133c501003a0e9ca158263008a0c5c2a4854b0d52467c4e693d50dfa099c3958407078a2e4c38e816502ce51bc17b865c84cf099c13a863684cf18bc0cd872b05ae197420391f11bfa0672131c045074e00740b8854b2856098c15b82671dcd0d068ad8ae884cf0c5c4e686270da61404354810506de175c1468e5284c70e9ca158045062e2734313850102e2152c00e819b113e0dbc773419b8da6059453f839506e102ce1ed8716808b05c42a5865102e2313c059801d020a14141d38501138a011418b854902e21b4c35489cd18a217eca0a919f056e12844a583fd162901160b883170da6140435489ef139a219c02285fa816700742a481710a961404354819b15d238cc5dd8c4f234a02cc275819d1fda2dcc0ad419b82e20c5c36986a912ee2732059c171062e1b4c35489cd12ee1982047c6610c8a098a00ec171062e1b4c28086a9139a023c00e82291755007618b89cd003a1b4ca0683710a92152c1d386a90a4e1bf41f88266811f0c5c4e6801d074e1b4c35485270dfa023ca06837107e21b4c18b83710a92152c1b189c0811f1aa418b801d0da627047f985290a9205c41a1852d000a0b4c0cf934107b20d0461680b3011e066c8b19497270a2234314947506a23efc7d686771f710d061d382bf05060e420cdc52d292e0d447fd8de91ff23fdc7f280cb81c61722045c9cd077e022a00ec529062e27341c0801d0a9205941d3942b02e2152c36986a901964bdc0a08771009a066c379858b0afe45b45dd849116e640ac6fc8ebf205e0d04207419b809a467c1d385490a961b4c35486fd0a8a066c78087410e55066e1a683951fcd032e18b89cd02ca05c436985010d520d5c91080ff292e0e642bf80cb282a3fcc7ed863719fa066c4cb4381803a15240b8813b0a8a0e041c59341072313946cd438b862e1b4c354838b013612421c5c16502e20e9c28086a9233e442448482a11fb50e0609d8892808b50548cf401d803a04ec02243399c0a31042378338808b05941d3942b02e2152c18b85010d52121c328401d82e2152c00e80451dce0cce2c58b06808b0594022401d82ca0c5c36983a70a021aa42bf85450ae63fcc00e814115a60d4c97b401d8d521b4c18b857f0a0215cc7f9834d234605c41d3801d009a17ec8cf82bf072a0a347f34171862e0e9c4e685f302e20924a15838b02ca1eac1c0860d066601341468dba86670c5c4e68249074e50ac1c5816507020ccc0b8922106ae1b4c71980fe87170c5c28080cd04920e2c77793990a9631f21c5c3170a920e9c12481710a961b4c293926f26d21834142837906e2099e1ed872a82e3152c1d38501049250ac133801b087615240b8838b26d214ac0268ded1b763a1c395438b8a961bcc2c5821518f9099e1d3824928560c5c4e685f30f5605949ca82670b1616342938489072a29fa133c3170a02) (ReplayFast.packedGroup 6 0x1e438f805500be0e9c62888ee80bf01e450480550e3e017c03d83a718a2269a03dc045012a282402a854b00ee01d403d897f12f2165427d946703fa22da03dc079012a282402a854b00ee01ec03a80b3138e13ec07a40b380ee01ec9ad82010f2a1e6c8c987ef0e76159a02ac005031e025450480790e3e1b04002805f0d4a0094022807700f601d4065814500aa26cc645897511864d6c10081b302421e547858f2312b2464c1c69137016501567d089d500aa25ea065c05f004a23ec4798105114d01e602f8025008a01dc03d807500f22784485898d021a26fc27a80ca821b282403c8025121601144c6805f13c201dc03d80750a96274c27d80cb8ad207ec46f407980f2017c504807700f6023c04a89d5021a322c0658795232615ac2a589c6819701e404a808f008a25fc03b8075019606ba086c9d5008a25fc03b807b00ea13d407ac569019707ec468409593ee282439283a712ce26aa047c025120501e60128903008a017c504807700f601d403c89e1131a08042b484f509f626fc2a589d280f3001402f807700f601e49ad879523264dfc4ed407980be011403b807b125625ec9bf883d0f3a029445b405f935601144c38581141200941d38f41120627a4100935b0f3a21447b0899e804b28249fb802480ab2a5446640538252322a012c0271356450c4d586a52906017c03a8079004a0e543758ece804b00940c8805f019626ac6ed80f50b1e014c060853b1d261ebc04740538322017c06589ab076a163c029891b04a201540e540539bb603d42c786a52906125426389c5012a111ca2a8053072e0ec479885711fe6427c36186df0dc21eb207ac07b00ea01e4a1d8ed30f620a7c1ca92271dca3bcc8a38ef10e022832065c05f076a160c8e5405f813626aa022c04500be2822056c07700ea23844568919049a4d8202fc00b0a9e01dc03a805f126a230c07a88f3043222044ac405f80161a9402f80ad22fa2392056c00b00be02b407a88a6815b002c02f80ad105a1f5c94580cb01eb0ebc90940cb843223aa056c12926fa15343528729237a270c2d488f880bf017c3cc9187104e063c0958d1c80bf01dc03a9361031d0116056805f1412001403b80f5021a032c461854b119229bc27d8595248a20ec41991bb0089032e086812300f601dc09a85670b2644a49bf80750272154c4e981312852032c47c41398b26152c3628e29137d04d639386a500ee20ec41e88330f3a029424c89ff027204d42a588f32906268a09cc07b09f616540d191bb0432255209ac9ad00b623e2091c07b126a152c49d8709125d04360c7807b00ee4d4c41d882726fa1c9c352922f0256229ca4188be81eb1c9c3528075127e233410c89610366269ca4188fa815b017c4f689d5021a271c03b821901ea25943608e290b2602b2086c00b0a9604340c740f593e208640028965031e03d44e3854b021b322c468810582524df207ac0770b3e02b67ff88d080bf282402f88bd0b0222fa02fc00504321c9c352807700ea017c45e85a90b0202b447781fd024606ac3cc9187104e146434583271261032e0d9895c815b01dc03a818f12ca220447f405f87461c9c02f8c1d1915017e002821907461c9c3528c1d00ea24d44ac81b30b5223ca022c49913fd00ce354855a8063162c7b7401f803e16341d381c5003e450c09a854b0a020e9c00f88e3006600c450580448063152c2a48033084a139429483a70b1a007c28088e3027a04d408d80ad001200b4018805f038603d443d9125233a117202fc02d0d9e157c18a403180be08dc26e803080bf1e2c02f81388067152427280cb005a007c29483a70a02238c09a854b0066227c07a8661186500ce00f858d001207343c5805f019604e401680330a021a6c34f8c2706f5032e09e81350a020e9c00f88e3074e4bf4022408f813623f448d403194de2ffc62d8c4917922a7c5c1401f8a9600c403f801f027604d42af80ad0012291c03f813b026a157c3678901032a063442e85490a52142a018c08f021a00c40048901015a0414065410d8a9200c400f81b50b1a02b41d384e5012a51546288395070d041603f808f01ea00c429940f587ee1942065c1c31c4a29ba04ac0f311f9023e294801e806315240048237003e06d417d83a70576002411b801f036a369417d8135120201fc05683951bda08cc3e5827d0516063414f8031003e14a403f8009003e04d411b81b51bda1f2c06180ad1b4a09f414588af038611742c688fd1236023a018c8af08ba04f408d80d701ea13942178c4f14ae056c018931910da1f440284031838621ec72b8acb215636c473f401f8a022ba404a841f003e00c40658549001224040568105021a0cec4e081e7148e0e4c0ca83970b9a488c15c931305f60a141219260821b04142a480950a0a140457484330196152c0048901033e194422e8c4f09ca05f41f389ef15620dd483d8e791fbe011c3be41058a022ba404a841f0866106c28280cb0a9615240048901015a0bec0828901067627040f38a47032a488c524410589ca194422e8c4f02fa04144a5827d021a2ac41ba410da242445c73c90c71fbe429c03d84bb007603940ba81d91b662abc0ef887e820b13942128e791fbe05d453e40ef937a0c6204ac9c50322032c2a4807f0b1a0e9c28086a901de02541a0803504aa0a8419f83f9056d))))) (q (q (q (ReplayFast.packedGroup 6 0xcc120800f254e35bc6b5847319d900ce1258eb70d221a3c07980ab0c6a0c0a009c24106321bdc35386f90de21a9435486ab00262b5417a81e503d207b40d0823700660bdc6958d1b0bda0d3c4c7817322860c420d0c0130de20c641208ad505ea07a40f2863f05120a3435286ab0066346c69b8ced1a5634942e98177007a038c87f8ab5031e49d40d0834885eb0bd4812876107c9004e0098241254d004e17a82fd06321bc4198863116a224dc00982891add0cc612083311ac6073419e433f8d4a00ca19ec6a70d4a2ce46114331839a1a945fc42418662059c06883190dee1a4434a86f10d4a1aa413a8df31e7a090414681ed1f8e156c91385ec86630c64348868f04ea003c198833b8c72086e146821a86631bdc35386a901e60c840648dd709d10c86348868f015618f218cc31906371a9435386508623051418843198d4e1a9418c8e3706320c6c19886a503860c82199cced02ee34aa198c6a50d4e1172190c87b1b250c6e56a86a70d4a0c6c978926d08ba0bdc1f180ab04a10c6e35286a906321a9c34786f10d5632345da8cc318462a5455a43198d52032c32081c31b261a9c66686a70d52032c66a4251a372003a10dcced029335ac2348d6680271be4a158eb6801f004c00740418b2e010207ac3890ce241e2007c00f18a5004e07a8c4f0be22dec5a0400f9682003c10d80f4801f367c009800f168205243e880f51866313c5e38aef1b7224cc21a8c388293220c0098251178e49545fe40138292004a007c149001e004e1a180050026063a007c2510d6e2d040a4860f178e00140c780f50c8a003c10d8bfc801f0e24007823305da111c619425198b205265a080f5189e1c7c2528c3281eb315c1288c4f1682367c07a8c4f186607640a481cc84434054110834884a32d046278c57000a09445e38c3308622bbc17f8c3900121562128c005031e190480a8349186608cc08d84310d0e2bbc17f8c38835f49540d741938e52064a0bec17d23ba0942153c8f529aa0b6a065c2cd044e21d442282a70196029c18a8c8b180e2bec1008f6118710c5600282a7062a063c8298a26862b001417fcfe1031d0bee1d3901d141d025e04b8258854f001415380650021032e06582cc85ef08dc6b740cb81960b5a16ec00516510b5e00282a684a7161c6eb40938ede1c845d289b1001a1b647618093268e094a166c0a703990b0e5fc8ca91caa3b5215dcbf50dd10ae615c80a718f904d609a866085731b049328c7684c722846f78002814f029c391821504c50a9e1a2818e84db135c0cb858b1dde10d41664263814e2d14568826d0e460f3c38b8e290d4e0e8c1318da1113109b600282630d9a190435686d710da209434b80a704ce2d6c13682330236065c2b2426d8c821b34053800504ce2d141198ad10d0e09b2053cb61079e0a9c39182fb014d0ace38c84d10e2d0a9e13186d50e460acc15c83ad05861b2c15d826305660ae41d68723079e0b0c34d8c4d17760a9c20242c38e46255c88942bb98a2116c2a842b9800a2cac15c8b331472248456242b985720f4450142b9906a0b741e886cd05661c8c50742b396c20b0c3b783d30d920aec1318723075a0b5ca3185b70c6e27e415980d7081209f45dd82b912250b5e4fc83ad05861dbc36487230566101438983d5111231da159cf4505fe0aca161cb61000a1c8c16183ad1702314415042c3867a0aee3918ff1051a531215cc76f07a61b242718ec3056716dc50342a98daa1942150cbbb04662ecc7d28bf084ef19045dd8233202a2fc2136cac7031d099e0c78fa5166d098e13186d5001a156a131c00d0daa098c2dd855884c715fc2b642559cda3f540bb904884a33d9c6de84731ed5093663a83468487031406485ce84831b341f191fd0e3108ae1be854f00b106be79a8917098a0eec18387f10fae08ac1f583ed1fea0d2c07481d5035d08968e994d511e908260108e81032d06560ca83c081cf10cc073414381de2ac44f7847308ce050c6de41ef83be22720f3cb2519b632520efc2411d7507662c38dd4832b1f940ca402b8e461b2c1d191ed11320f3c66b802712ae17140ce904f0055066e0cd853e836b1a443539132804b009485d4061804a01820d9c025240506c601291ea835f009472c41ab804a51f20d1c02513f5066e01287308173009405c4195804a1da20c6c0250e6505c6012921682930d0c00941418ab200242ad413d82ae2e6209dc13b03fa07ec607413b94ba080454b413983ca079c7af41358dda1372098c0ab14c9048e0fd8b00821b499454c4105961e3f8464440f58e420852065ce9d074e1c8436683db1f8a21cca4385b5102102ce6318bcd14ea377c62f40ad8a1e470c3b98196812b04a4536408f8a8242d2045c6f10df21014953407b90e2311a03cc64119a501de8548fab2036428c79f90a703be17540a44075840e322a015c19d003600aa037d4590bca01241a64041808211f4424937080bf022c0378ec680ab113c22a8c3e808b042463a4025808a009436e8641004901164fb89231b3e21b43cb807700ea011448193610362046c4dc80db1355011621889aa804b011401280551221009602a8025000a2432012c08f00aa282403a8321004a247410088ad024206cc487837d00ee01d475f8fe500923c72012c055141200942a7854d015a245202aca09004a) (ReplayFast.packedGroup 6 0x5192055c00517462e140ec8b288117022c36280e50116152c3628005016202ac9328ba2815702ac00782db054e212404a8bd28163022c362810c81574994585408b8156022c05840e5a4ca32b2058ccbd173e1b040868cbd0d8202c49328be6816332f4360800f02ae12641c29265158632c2055c00f000a2e645ee8c9716020a9c547408b800a063c05585990dfe171c2a98727011602c40908adb02ae0e8c1c292631f7502c62cc800f0932095c54d408b811629d42c588bc8117166435c800f01622b6c0ab91a10f9e20bc29e8451011502c62cc86b903fa200c7b6928510920edc3cb87d11b9a0c9c0c18305292a2cc2055c727000a063c5848be5152e0c1c47a87cf0fb2466c1db83a3238d027e36980fe81171264586408781da08142ee4071830202543c040339916371c0c74013801e021c038803300261a9c35286a9011633dc67480ab19e202c41498ce70ca2084c3078f9510ae1eec66f88071aa633cc67a84b50826027a058c08b006633dc67984671f1502ae019808b19ee1184679408b8066022c0558d7b08ca360a055c0330116360c2358d8f01560a2c6b540ab8d4e1a940198d8f0ca2183c6c180711a9a021c3548d411f32215c3dd8d07100e354c6c584130976027e2ab852d08bd022e03884691a9611a40458b050516359a045c08700e200cc00986a70d4a0a4c14786510156183c234801320323e643d987b523de1d5c3a4925b1cd21a9c35286a90d560d743a389e31a2634140ba8d530aae347c6c08545244212cc6c281a31ae901c6019808b00e20944142809e815728f46a0409f8292003a045c07101c9021e01980131aba33ac6ad807988d2003a019c03300e31a9435380788067022c0078071010e004c35386a50d5200cc32891f905261f1439a81a0806702c4055809f0b2601c40458087002641140da8dbf051e34dc6958d571ae24604172803d01c60754164827103f200cc0d940b1815648a403840ab813e164c038808700261a9c34786f10d4a1c5405591f90ca212a41a980b08157027c2c9868f0de21c54045808700261a9c35280ab0ca212a456a85930d1e1bc438a84cb0d52032c0e880f1140e4a9a0e8c0130df20afc35386a516c502ae00786a70d52068421e84a1015631cc685409f80e2022c04386a70df21a9435481d103a6027c06581e9099236542f184ed03e62d8a0dac68f0d4a0a140da41e9801e004c353868f0de21a943548d911a861c546af86510c56183c6c28d4f08ca215c6be8f891a11074e038808700261a9c35280c101aa0b8417284ed0526178c3288d4f1aaa183c14e41d1810e004c35286a9068647e48c0828f06a6156c2f18d5f1a62353c42a8d20813f004c35386a5013e07446c88d431abe34c432882850c1e353c7cc91ef0e923ad462381771a2a493469041d18d4a1aa42f1855a813f004c6df8d6d03da0f92045ccfb19ca0cfc2f18cf9013e075435386a519f61944307808719ce004c6758ce910ae009466f84bd134233d2038c08b010e339c677801319d601c43078ce503a603946748857004a337c25880f1134213b467a85e3097a33e2072ccfb013f0a14676408b813e01c4043801305320a4c13a80130115027e04f80b18d4a1aa42ad85570bc60cd204fc6a7001e02c4038860f00261bdc37c86a90d56039440a8107028a088c0cf81c7120246040e88465013e35620e8c0131ab635d46978db51a09039635286a90ab6174c007801301ca11946ad8d751a5e344c0e9817905e5039635286a90aae14b42ad85e300e2183c043801303d20a140e88d791ae635646968d7d1a920b1c07281d309820a6a0e8c0130df207420f4cd650df2004c04381d18d4e1aa421e84a1057e2d82058c0870d4e1aa43558d39001e34f42328d3b087a12542508d3f19fe12ec0588d19002e343403d8d288163004c69a82c70d4e1aac0ee8865102a343204fcd4910ae340a038c087063633ec6a2803d1aee34cc6c3809f0026358407281a100e21d443e687c6813f33ec01e80131ac20b1c37b86a70df21bc43548d3303a6027c25d8d8d1aa6106c24a8d0b256602c468b409f99f6004c6b080e5015606ca043c6f1010e09f4347828b0d2218e4352809f19b207440e184cb0cca0ba438c80c12571074657c8d50813f021c0e8827d0d1e0a2c34880570c7207a421386a70d52032c32081c31b0e363467d8d930976104c2e59153087a21b425088251a16113404f884e83a3021c007828b03a107a635386a908361254222408799da021c13f8d6f1ace073e235800e810f07a46b28ced00ba004c6ab80e50d52000416282971bba359c24a81cf1ad200e425d8c730e7a34ac0f881f5010d086e238800e83d333b46b381e588ca003a0e7cd65094234020d0c1a1039d07460e881a183420cb467941a188c611ac67840138026433a055c6f70df21bc43558cfb1a6605e40bb8d17002e348a019c3331a35004e055801306020a041418d6f126e0c6417c8ced04f634dc01e80330c1e14b43488d671f8227cc9138d6a81570c64348868f001e02ac06480d306420cea055c01315e60314009830105f21be4378833f0ba60684144828d1a6e33b405584031a56067c9798eec83430c64348868f0c7102ae37b86a70df21bc435486ab028a0c8a019c68f0de22312009c6950df2004c59f80330436003a019c0130632)) (q (ReplayFast.packedGroup 6 0x602003c54f000e001439280130b120ed40b194028027001c2a7800f0e4a004c0b1804f056a0ac415585870bbe3f74061822f0d82003c2a78007026a04f46ee81b504fa1f2451f4013800e00342a686c10a9e08440078013026a10f402b835d1249004e124800780260bf400982410bbe153c2a685870bd21b0439b825117521dbc25880d3000e193c11b40078d821cdc0028589028a161c00786ff0e4a54146f289ef0cc215540be8e9505024d2421e916f03aa198c03981432826279c321807702a600dc0038261177a06ca128c6fb28560ab41ef80d68483090439280c901a616d409885ec8483003c2a78725048200640168251087e13a409a4251894a094a120c2ad0d82035c2db83df0e6d02fe05f800e846f153c21e8229826a003a009c00f045217a42a685870b0a004c117c43d0269004e00686c10e4a193c74880b700260a4a114c725030108862a78a448433178c0788f0909d1004e00982ba8427004c13542118026144a106c0130e2107f60098c6483f3004c51a41f18026114a0f6c01311d107a6009876a83c7004c1fc41df80263e6a0ebc0130c49074e0098f7683a3004c71a41cd802645020dac01325fd06a600993548347004c8e741a1802614da0c6c0131f65062600994828303004c9b3417f802626a20bac013045105ae009941482c7004c962415580261bf20a8c0130d450526741816b0a0e14aa09ec01313520db4301894a8277092408641238842003a052c10d000a0294119824904cd0436052850f021a048c0cb8ef7275a3a02091c0a50a1e043421882d6821b02940868005001e004c166850f09ae2fdc32086d70b1607344c28875108a19040c7822117da2b7416d8a54821b0014086818f17b22bec4908a88821b1904002818f19b62b7491d8348820b160402140a5814a073207fc013216223a2052c0a516c1029e009917c814b002c150810d014e041407f800b001e1ad48d980a510da1f4458840a5a482010c8d9886d0f2e1abc091858b0a061d142c9857503062c6c0528aaa8247029c5228adf236621b43e88ee31545043608286d50ab6007c2ac41058e5203fc059827682031ca405940ff80162eca076c6c70ddd02e600784e5129502ae26e800e81171c9c1d78dae80d719cc1be932f045d01a6321800e808732cc5ad8043086231b202ec2750da221ca021ca9d001e010c02e8cb500ba010c034824916b901a6045805d008603b45878c1503f602ac0028c6f0b0a38ec21a868727160f0c25285eb02b1010e58780ff024203b42e982df020207ec7c38a4b1e721b6c490948b058e21b4435887506120c2c3cb882f0f0a05fc0c0817b008601a403581dd035206243c687910f1e1de40c687e50172058c22483c70b425402080c08b182503fe002805d174e02ac07f811b1746001459480db15d503fe0028b0f01162dd40fd80ed0ba601745d382df0db621d43c2817b10da1e5c0d681010306022c0028b7501da174c16f86db10ee1fc41f681dd1e720b1c1db81890f221f9407f8cbd078e4bc409e40ff811600145ba80ed0ba60b7c36d88770fe20fb41db8f4916de525c59440ab961e017400280ed0ba6022c16580ab16ea2e9c5c681fb05be032c49c86db197a21b443a8f490f2e1e140d6817b03ae040496d8188815701740828cba80bb03b42a6805d0156153c08681fb15ea03fc0768ddf15b63a44585410d81da153402e80ab0a9e03fc0458c071bbe2efc7488c108157022c0918c0880bb03fc076854f015600140a2854d1e3a1bb402e8c81012a1e040c0837d17ba0c1c81f84711e510176045800501da153c0a280ff01563c742e9813b00ba01a4035837d021a1e043f5883102f6055c0a88155177e2f4c56d94a5200a50cc2798823105a1a24184879d035a06243c687930f1e06343f384490852106429c84bd0b4a02e41de83ec82770014076854f028a03fc0558f1d0dda1c940c087811bca043605587d123422094a528bd281ff001407680ff1d222e8a07fc00501fe2e640458b75159a07ec0768b6f02ae153c5c682cb0f0e510a07fc54d01db022c0028b0f01fe03b40868c0f031e32b40a486c10e3e04ec54b88f50fa21fac5aa83ed074e02dc1db8957141d052608680ed000a063c587808b181e32f43e98a96821b00140c78b0f01da31141538a9c81db03b45f440ff811603b40e68cba81db2c3c0458c13195e03b407f8cbd196604340ba83b719760c5ca4a8efb0d8e05220bac0132582080418b83ed17721fa489a8cbb197248b40ef86490be239cc64d410d84022d7408683b7177239ec5ac410d8d8e0c5c086837d0dea32441b5414986fa0daa07fc0ed1976004c36683db062e1c7c4608f5f021a101c1cc80ff041a18bc0f1410d9b3a2d5a076c08b195e304c622822710ea211426d85dd04022c3a045c08b16b502ce009895e8117022c059872907920842059c0b3195d039639482108167022c18b83c91fda3bec1c180b31976029c65e866d193502ce10c808a8163025442440ab824204a457a408b811632ec055800501622b3417f8b8c81630414055c0b10156190405980db0236367c1a48be881672eec1198005170a40545e640b18162003c32382dd16622b0464c8b48816302ac00286411662088459440ab97ce19040028ba316160d240908a988117004c045854f0a9a02ac39380b30b0e) (q (ReplayFast.packedGroup 6 0x1f543cd8eaf010a382c176809880530034002818f17f200445918025199201240148ca910062ad2024c00d16d1009600680218e4231f400680b316d100760068c7c802b00346694011865e0036052804900220014113886d0fa2008421a917b001a08cc127801502360142006c01100920084540858b001a089c43b87f110ea21143c2886d0fa20d0c00e809f00aa001436a868704da156408d81ff031e2cf451d8b5f0a5a08b419385d915720fb40bd808716d60c2c2cd859d058e05c2010c01d16890036113886d0fa2007402a8005001a2eec5968233065228c40908abc801b00442c2822710da1f44024801d00aa00149d68a81086a15242b1811b0a4601441198197004209b434b800d004a16b40e18b6b18a201747ad804d27e6138c2f1815d069a19ac1c78199050a0a341758ec280bb0eac70a831e809300745b04025802238cc002806e803b00745218bba803b015400880050b160294007801d044e21ac4178025049208ec1238e3b127a020413e828b015a4d7c3e580a90dea1c842f28fd100861984294804900ca050c74a86be809347a431b805d0ca60edc3ee8048815300442c581808103004402a80a5003a47a40128249127a162c36a8081015217ac0bf8163206a0abc0918d271c9e4ff42948179173502a604080939296003a040c081004a09241544081802202940128247000a015471d858b015a4d7c760801d049224f411d80a9002a374c13f86d120264d34049894f076e0202056c01100aa029400e893d0b1617ac0c040a984fe029402a86d522d20e9432840258022162c01281808103089c43591e9002201245348593069a010c0a68ca28093015404f9296804b020400880a5009209d411388770fe2015400e809f004a253ca4b83b706a630848df828e804b027c00880a52636009421b842f1d8214a437a8081009203840e9827523d237cc3a18f3d076e0e5415b82ed051a1cfc0ed8a5e810300442c58055014a007401284370dea01248f4800f0daa14a407086510282035c0f4817f0bca020438182bd132e07cc09f40818aaa05f44f7822710d620bc8f4834300aa15cc337804300ca076c0a181791df60d5c73c8e191c5637c407591d880cb2aa45499377155d009600880a500ca09d430786f5034a0124054825b01021bd4008800f0b160154002817f0bca0b4c09e84a7059e0ce41958c3702b2124c18681d509620092054c011014a09d4368869d0d4218f44f584cb02fe13b2032c04900ca020600880a500aa007449e4065814a1bd48f4800f0daa07a40e181f30ca205fc05e4049802202941a18055003a003c00286d5016e085421a80db01ce008437a85590a4605fc2f2945922f2056426e82cf06720c34195804d009203a414291652a5230dc45584b1058a254c8eb81aa80ab019400886d50276007c1da809b00aa515415e82870512035a02ac13b00aa019400880ad085e10dc040852102d502060408a2480ab004405286d3015a1b4436680a9044e21dc3f891e90686003c04f86d50ca2070c0f990f3223e0d641aa835b0a5242ac8808fe31ef60b4407c81dd041201542288c0b15260bc40b84209814a1b4436986cd015247a46538cd10a6a122a0f9ccd5199902b600880ad003e2d92056c0ad1279079e1da809b1d4902b603280ad027702a45b040cb8a06010a056c3b502fe246a054c065002202948f48005015a10d4119823f049e005408d918f031d019663b80651689027e052804f86f2078419b401185ae004409d81e11b3e0b5c0088249009e21b43e88065062a07cc1938685015221ac89a8641000a051409d80b701961b540e185cb03ce1c147ab8f7b076e0a1404f855683e70b5c0088065000a48f2054c2d70022085406586d500ca1cac002923d05ae00440328315019602dc12482152636143c2e581c30dea1904002814502761b547ab8f7b051a155c0bf86d30b5613c405440ad815a143c26b88b1041107be7198042821b10bc08640158b1651e400a41ed8ae6010a0d9c34d008506960f98bba8327064c0d241b199ba4a9465441a5820231da0cec217036104f647b806e823300bc84a410d886e2892081c43118c1035e007894b02fe156203bd2c1062e07bc8e840578b26151a027c2270219008e86b90d30ac23fda003c007168a008c003807701824fdc02b8103229e015c027800d05c5024608c8f5a80ef008ca23804f0b6a16dc00680d700ee02447e440778a9e008c00380770dda00140a2800f145a4f0203bc0050a9e01dc0118135801e0514522817c80ef008c007854f000e193c0028134809f013c02bc0230451013e03b864f0a9a015c5cf8023001e153c0038005027a161c2c4916f0ff6028c0278143034a284209ec0230e4a17b209ac145145a05f203ed17f052603840f64077800e153c2a687250269015e3928fc48047008c2a7800527ee0512011c6c10bc6015c6cc873700ee008c03e83df1d85008e0e0802300fe3b0a03bc0570bd208643df4057800e153c0068005145a04f41198057031e531c12240578d82001c02b85e30e6e3e0c03b95050a9a3a54558867b082104f6003854f0a9a178c7c184cb0e4a04d44a88a3e826b001451c8b4f191a2cac6ef8fc5166501de26580f3201a275a02bc5e31f06132c3268a3e809f003409c89e70f7e0672009c3b52805001e00387250bd2) (ReplayFast.packedGroup 6 0x13941ba812682fb00240b883f30bed05c6004817128b61a5c34c8499070a512c084800b04ca14ac30289cf180a120a0b8c009070a1c9c9dd412781de041409340ad8436021c735409f815a028404f80a91cbd02b60b88e65015a39ba0bad11703ca39e20b8c0a500f2441a093d10b2246086c73b410980121c9c09340238212008a0b5c16b1cc639dc0568e6c82d705ac0528079220905ae88581e52229056e075815b21c505361d383a903fd01c60948070806b002401a8474820b04149ae8aa6820b167c0a6405d820a01720aecfd700f23f7a0adc0a121bd01d660380750521042645181e5021105660c484e4829b165c54841478c9a00220a1c0770b3e0952042c07f0109050607c876c81973d4c74188908133032c04c413f820a019209ece2f056630d2024c049114601e4084d0e11ff2158486e40018c221854728800105ce19a2075c0eb039e02a472540eb81d6393a06ed0cb03ca433206dcdc11eea073c7b340a78a960022045d0d51c96079486f408581060172035c04b01b5012603590e6805304244dd40218052012401080298a9e0e1400280850e520374932864f0d2e029c0a286090f6e022c0848028814f029c7aa40dd870a03742c48df503c6087a06ec54f070a0014042814501ba04ee7a581319e9a07946db40dd8a9e00140a28385010a029c7aa8f4d01ba06dc03c8db681bb153c1ae8385010a00140a2854d07ce174c2f188671ea63c746db800301ba07545fd896b049a264a053cf4d039e36da042c0a7000a040451680a7000a0404042820f1489048e01581ec823f047c8239055039e380a08fc11f00f202a4703411f9bfe02848254119814202a40a341018a9e002203ecf751e8e19dc7bd406ba1d615847fe4035926e14842f886c3086610ec42e8150802b00542a78bdf002a01f42a7811b006a0ddc0354035802a046c080811f0b1a01f449b80350d3e17e42af83bf0a960464250812302de06444be41238abe062c0e04035802a046c080811f0c7e01f4361854f126e18e40ba8123006a0542091c42f09c900d62c68035022a06a408c84a10381047e03e80150d8624dc31f87071d3d046e00a863f00fa1b0ca2d80150a9e13944a1811b18a21bac81681cf1bf1046e1d38b60820300542a7843709c903f645c81cf1401005600a807d016e012204cc04103d901f603e809917be1172067cca719a232fc5d88aa9183e166418381570a8502fe98e886309d901f603e8099126e01a4272843504622fba03ec099126e18fc1a18069175e139421a8cbf000a2ec429085290a96329c554816f100602fc0678cd10d8204c438f8ea3002201f2067c0051762329c1838cbf0dfe166406793e529ae0eec1c28c1e8133153c034809881d701e487640e98aae1c94073c557110e1bba072c4c91c5d036e015800d0085003e23c800e81af11ec00740bd8896003a056c461001d02a6233800e814b11bc00740a188e6003a04fc46d001d021e231800e8103136c007407788a2003a037c55d0b21010e2ba804280cb15dc021405d8af2010a02ac57b008501462428042809b16fc021404b8b06010a020c57f008500ae28480428053064c050401f8dda40b200ec15b001d00460ba86e8801b16ec0214009803a0124015801f001200340208549074e4a22006c02b002a0124002818f001e0044037801f00ca0024014800d03f61f4c02a8077013202040e18e8e803b00240148043005600742a48041001e012c0de80988097012405b8014803b0124015801f00120e9c3958c51003900ae024802b0086007c004804b003a1cac2c081808097004400e802b008615f404f8051062e005402583b7292e0e640cc829f1d8613c456984390cf1012e037809f0686017400f8065001200a402680a5230e209c4268005031e021c08f851d064e0ca46e584270d121a14119804b0c1a2a2c31f80990102188c31080fd058a10340cd409f813e0172015c04900ba00ac04fc055003e019400480290776005400880a500de461c4998d9e8057017400e80150022367c27a802b013e46b4052c009005222146e480b70131027e015806f074e0c5c00f8065076e0e6c0c18b950f3206b4006c00d156902660068cd8810f003472a4085801a28a2040c00d10f501be0068b2280cb0034615405d801a324a02ac00d17f101460068a0a809b00345024041801a32a2014c00d19b90086006801d03b2334a00fc011001a012400e810119922c8c00f8343000a00a200fc00d000a063c01080430092002466e8bf91fda0f240c18ab5003e2c8c02080e51991010609082a2803f00345fc8ab51fda060c01080430092002466e81931992013400f8c93008231f2026c00d0042010c1f3800919ba281465481b10f824b7410281f70cb2196c0ca402b801a10c408d80db1ca90086006800b065e2c8c0068049075a07f46648021005300345fc818f156a0096153800e804307840244009801a00140c78011001230ac0128021192600a401581f1058500a6006800918560f3c3918021030a0acc00a80b714290086006800918560e8c3918c51057100260068005031e00841ed8317009252540c180111646009466482010012324c72a887d0f32461c4138d1c801301240108009004a1562010c00d005200846644029801a2da40068005031e0044591802919a639545fc8c931266)))) (q (q (ReplayFast.packedGroup 6 0x54c723803b205a279409580fa817b001408082810169023603082810202013c0028fb7016a054a030c00502020a040a280071e3a013c7a68eff02e204ec6db93f50116038c0c782350bc6219c7a98bfb0a6a07846538a51011a02f40304073949a01cc1dd8257031d0a2e86c90d1039e3912069c10101a5037606e8e42851319546634287840e077208bc117022a0542141c5d5001318fc141807900110a162ca859f199502be0ca823f015d05d60f981470e0d05360ca8968815b05340568174829b398488681cf2205033e13e843c8017002c0a64075801601d205fc00b017d007e00580ce8013007c004428390520022003c00700110886110800881db03b4004422b84560022140d3f7001108e60058238827304e4004420b841600220ffc00b03fd07ae00581ea84ff2724004427d9bb6002213dcde7001109de751800884db28fc004426b8016179a10ec21d001109a655b800884cf002c6fb426580162cf2130c00b1675092e005824a84bf16e4004425780160da212ac00b162909460058942849f4704004424d9b3a0022123c945001109163f180088483002c12f423b8ce6002211bd30d001108c6005892c845f002c482422d801624a2114d2130011089e8cb8008844b2ea4004421f9f06002210ccdb90011085e7af8008842b5414004421180164b9a107c8c10011082638f8008840b1c9400442018dca00220fec6e3001107ee363800883ef1b1400441f38d8600220f8c6c1001107be0058c1883db002c61041e980162b920f1c00b178507860058c0c83bb002c60341db8016300a0ecc00b182d074e00583028393002c52f41c180162de20dec00b16ed06de0058bc083631bb400441ad8dde00220d5c00b184906a60058c28834b1b9c004419f8dd60022058c0b126f1036e004808b01b61bb47ba40db8c7e036a0adc60103a1050600583128243129453d41038206323207dc19f024103ae0758025804a2b62075cbcb08622cba073c07701cd03a60058c1e81cf01a488b40d58016298a05bc637256e199a045d0df01d6002407d808b016e1c94a2f80ab033e174c81881a5000a193c1ae9461087a493c4e28fb9136e419c87f8e4a81a700242a6864d01d102de004808b0a9a1c9407d81a51ea2001405b90ed01ce01a433140b78012193c110408ba062022c06a800b000a034c0c781a51ea203ec148812b21da250c0348663016e284206ac0090016193c4a1408b9c96022c0ad80090dce193c06a80fb8012002c0d490df0a9e029c069903101f6067c2f38077047103ee725903101c606947a8803b0a2a034c0a08ffd01f61db20a0c0d3014e40c40d285151c96038c7a8803b129e05047dc41a9828e03ac86f41a5800a437c07580ab02fb31d440a80090dc617f40d440d5831210f2069d031000a392c0bc8e9b1ea2005c05540c381a6030c06a84c902f90646004801d0c7e1bb400f882903ca40aa0c5c00900ee007c825402583162f64002818f032200941778a888323062c01281210012001c0028b9717b6002c603880115190486002818f024200243928a33016629ca090c0090016062c0128c0703f61f4c09081910dda00140a281a517ae01dc0348f6a834b2f5405b8b2e83230014559418b801600241be818b000a05147488c07150a02945c7418b804a14b42a940a583f6048478e4025801600246038025014a320c4d78bd10c9e1b1c748837d1cf654146458ca7190e08045dc83b7062e216c5a38c5d06d642040e440a58012002c0128c07000a02945ea8b7d06fa15346458201028a2b3c78e40a580160024012854d00ea02940c5837d17b1062e00580090c9e153403a8005028a40d478e8069024201cc73d8268814b00243278a4f06fa39ec81a8069150d00965448c8d0016002460380a5000a2e2c3e988f5190e1f443608024814b002c0048c07014a0eec2a68c8b0267020409940a5809e002c0048c8b0d8a301c0fd80050c9e325438f808112924de41db88490fa223d459382491b56254434f82fa809f153400440258e3e001c0a78c8a80430df4004400b80120e1400480a50e4e008400591c10c9e062c0c881a5004a2aa465f804f1631069600487270042002c8e0864f02ff020466040258012009432a81910e4e008400591c10c9e001452281451ea23d5c4ec895a809f05fc05891d2804b0024393802100164704327804f1fe206440bf8aaf198a2c7c0128bf2814b002c0108c8b01020024005802119161c9c8e0864f009e06440bf8a8517aa089457b4071814a01c20cdc51b13b9019601180648333419483181e51c1d065e7508008832b193c00440af8e6a02ba0c8c00903220084393800b2382193c0c9c43d09ca02aa065c0cb162e39320c8c8470011062e24c8008830b0204745417f82fe002c010855282ff0024002884a82e336dc03c8f4c824f165c015405781025302029c0090d8a015a018c053031d002e004800b0a4a22f2005c009024e1bb42a780a70016193c0b884e5175e162c0a493f5001229e40188a3882e3002409386ed015504b6096800882133014008828e8017029c4b580090016042439381270dda4eec3278c050c9a149c4e7854f02e20c048b988fd015505f67cf809882e31f7c1ff412780120e140938ee91179049e004945b0d320e14a82944b0a9e029c0b888d702fa07bc12d93f5186a) (q (ReplayFast.packedGroup 6 0x88c040813a811b086c87181a5014e001403d813103120512040d0d10436438c0d2800500f605e402b8a79094605541d48ed080cb40b40538005102a10f42508f4d00f63b6a030c01f10c200ce87080a7000a022c04980ab034a205421e8f4d03120a0c01940579db2079476d405583ca3b644d084a321a601940aa8941037226ea025c4b104e213b40788ee08087019c0c4401f803e010c02585530102022c2728baf061e19a45ef858b02924f945d0805500ae08bc32a823880af065425f4055a05a40cc29a8f8e8097007c0e1808d032a082c87281cf1ca1010e00f8c9f1956329c04080690caa022c1878669032a43ca01ad4a5050d007e00f88d50012001402c401f8012001400f89fd00b1007e00f8009000a00d402180590176031406380c9139651a40a140438aa6002400281b300fe016201ac009000a090c02c401f801200144fa8058803703f40cd401380920152004c0130012007c10a820903e237ec047877b013a05a410f811103ae07e2004c01f0036004c0028009009e040448088d911ae05b41ae8365027601cc06e40098036004c01a80a702de2ebc0458093034a00247878254806b004c480877b003e006c00283a7006a478c0838145102a2ebc8a1831d009605ac07d8597198100d600d83a7002624043bd801f000a00d41288372806b07142c7804b1c4603ec66084e50b2e05aa00fc01b0492007a00dc01300360814027816d02de00bc068824b16c209a413c8195052d006e0098035003607f4047816d02de04445d7808b015605442fe800904c228e41038cc0806b006c01a819504c228e46608207032100d600980a7003600d41308a3919820d741038169175e00240454035832a006e51d8013003605bc5d780928037004c480877b011e029c12786f300862d7c1328215040e40cc2cb8b6a8027006c2968013032a018401a85f10c0a015c5ef855280af004c029c195012500d60098053049206540308093061e00d2029c013003f065446e8a5a8037004c00d81e1003e237402b403581e61eb200fc0130492099400dc013032a006c2f8860500c2007c54080350a5202f47de81bf1ea9007e00d80610aa6004c0ca82690be2237411f810b0de607cc03080b9119650840e8401b8026006c65380570466092400f8b35000a03d40c7401f8026065410a8b668037004c0ca821500c2007c00d8be300a6328204dc849012f47fc33e937880a7004c0ca821500c201a4040808b21f20c3c05f82791e41006e0098195042a018405381f7015e06b407d86f30dea232ca10814d0036014c04b912b0f8a288a04bc215052e099c06c40578026065405380af0905014e00981950492120a00fc013032a1954034820a8027014c0e48061012e007c0298aa90136294c1dd8bb914f228e4009825080a701840588beb0162026c00f809700a6015c5f740b597ae04a45b840b18162007c04d86bb0776049c1038053250902c603081d90136007c04b805300ae03a200fc0610aa6026c37f809700c2001405380b114a6007c5498185154102c600293f5102a02ac0538097000a4fd440a809b0dfe01845d7830f017e19a49f280dd10f21c04065409b816a0184058809b0182022c272858b061e029c104809704fa060407980d3041207c400285230211034e9fa8a928183029c0408c9c816b02c403080c1016a0014040818f19162fac5508031029502d6002808b09ca09f405a8aaa818302c4030855303e200ae015800d0a8d026e05882150c7e034c0c580610a5a154c08685150136034c03b8fb701823d3407c8e470076311c3a591db1f2204ba060c0610a5a154c08680b1017a162c04b8215041207c4002817d0a4608f400880ab025a0304147410d8162034c03b82150c7e026c0308fb702ae062c1038bea8163034c04d806119962abc10380b100ee40b2058caaf01362edc0308ccb194a020405380b11919004e053801281f7332c27280810115004e03080050b1e004a069c0971552025c668809b012e034c0538ca7012e018465f92c717dd034e04d809700c2323410481f1000a32fc54a8bb08137018404d81e1039206ac00280a703ba07640de80810252022c27280d304ee098204dc09b039103060c080fe813706dc002852d012e01840ab809b0412154c7db807703de0704401883703d1026e0ab81a900ee3eda04bcc7703e6051c0d686f300c2508407d809b012e05d4060810d123503060a3809b01f6018404b8215061e489c095409783e6051c0d686f5000a025c18780f302ea097412c8298812f051c060809703a6084416c8636818307cc0a381ad018241dc29481ca813703ec08d84d50136054a0e5c1eb012d054e26a81f3028e06b4002815328c222d414a8815012e09cc0f54153828e027a04bc147000a0a5c14c826f012d026e0f98147035a1bd4379809b12364dbc20d88090395046e07d806103e6051c0d686f3000a004c030808b061e03ec0f98147035a1bd4379800501e60a5c14c826f18e103ce07981d281f7049c0408061028e046c0028a4501f5046e0458251206a40b408d8087205504ae0f98147035a1bcca108005138a004c1df825e824f01846604013813631ec00981e681f70014069c14504a23c72029c12700a502f62728375011502361448cca80c3034c0808005050201840038a4d009e174c04680bd031e) (ReplayFast.packedGroup 6 0x249a008c037014e00b4009809d002200cc00480030a52010c292811f006e029c0028057101610ec9f88ec506ea006400b80e7047100661d492fd1e7500460538013006e00b404e801900aa004402e4019814e004c01b802d013a00cc00480030a52010c5908019004200441ba91170a6a2a4a008c0330012000c0168525023e060413e81fe8013002c0538baf01ca0024272858b175e00b441b800b0066029c01180110a52011400e806904710046272858b0016029c5d780e5005a20dc02b8033009214ac13d801504aa0042011c0a701ca00b441b8057006614544a78029137614ac02980f7002a219c0828ef520ae1cbc7bc4011a0ae41442b08fea8017002c04c8055008200cc0168011004600740c081fe8047125427240118022029c005809900aa00cc001811f0a52005c11c8077011201341368022809b036c735807b1dd5008e05380330016026408f8055045e06cc4a780030a52010c0108231144208e432a801700ee008c0d38a7709363a32008c0a7001602640d980550066030c0288003023e14a44a780170472010c02d400b80aa00cc053800b01860134268811f002e08bc11c80770caa447c88c80a11ce1002e05380590022173c0198baf0016047a008c059074e015401980130ef6017400884350097095400e40118066015c01681f10026004402a8041010a03fc149812d0095017601980a71b2a047c0018017047214a4029805b80ee01a41ba911680b30104016815480af00cc29181010a42015402b804904a2007202bc52100050156016805a80a7010c00a8ab08097095408f404990161392022cc35003a005c142911b221e079473e4021808a008488a80a11cd901168918e7d00f2446a021c043004603ba021c11f137a0464558403f860e220c442888b0fa21f6c3f88327296a4812000c0df000100f645280008077225c00040399d2a000201bc201000100ce0d88000805b067c0004023804602a40508dbc8047371403c8f6a804302a40e78e76803f091c000401982ba3782009c0210001000e00081b1013e02b2000c001042a06540014009843e132c13640038026000c011801906ba0004004802d051e0d8412240138002082400481fb004637ec00f800300320d74a30843d0026001c0ef87af0d420d7c02e82170a8a04f2016c0010026001c096817f0115008e000800907b600040048023041e20441b340238032000400380230b86154a011c001044a007c0018019087a04fc000821f09960894024401f8002002400f83db044d007e000801f00120874136401f8002000c00c843d06ba007c09c827d1375007e0008019000e00342a940198026002400280a70455004e0018001000e01fc00c802d010602ec06484ed003e038422182370025007e0cb80008007000c053801f000601fc04182370046026200fc001000e08240048005049a0162001c001000e00242a980ab061e000c00f83db00020854107862b0cc9007e0008dad0011000e2e184cb043d00060018009000208141268b60800700041028003039a00041028009049a31da001c0090002040400f8005149a05140278205049a08ec01b8f4d1e9608d46db81710116178c433827b1ea64fd40018f4f129e104c4ef86191e19007e0048001040a0934002801f044200041028009047600cc01b8101049a094c00281451e963d340318db702e2022c2f1886700c213842718f531e3a2fec00184c103aa31cc39e93f505824bcc3348dce806f00140048101028a08141268a45026100ce0028001001204040a28205049a29e40ed8af1014a2e1a00fc001040a002412681cd18ed0006000800904ea051c00f87c91be5007e004800104ea007c11d86f5028e0a549fe803306be4be40c6863b021e1f2c0a080b6806700240fd9248803f002410685410d05005e0f0826b045a2c0a000c01700120014723801f01da393c04986f30dea021c27280011c8a37e411c84a100ce01140e3401f803e029c00281a5006605140be8159015500ce00b8db7034a007c0538195006606240c94033803e029c0028a44802f007c0028017007600cc0458093015605f40b84033801200e401f803d007600dc053800509ca00cc250849f17f63b24a109195030e2052019c0a7000a0a2c09d819900ae06940ca9195119e058c1314017803e029c002803303ca01e40e7808b0096014c0bc8017051604ec0d281590289005e004800509ca128424a849f00aa15140b38165002e010c0918f4f1ea626eca594055800a4fd40be81368087001400b804280a7029c0028191206a139424a849f034a05f49fa8f1d0a8a00c481981230b2e0624526404b8012007c01981e5039e01e404584e500c201b43a587570e921dd4029806502ca15143f98baf00960a2c0d28c7300a9012e00f803303ca073c03c808b09ca0184036874b0eae1d243ba805300ca151463984e5092a12843f9830f0cd23b74025841308fd01960028f8f1f7a3ed40be84a11dfe11dc75340619896038c250819080a7029c296800906860014192816102be064478e80f7280100ce00f852d00120d0c01985451f6e40b4071816102ee4a0a019c03303864392019c033003e002470680a7000a018463a8f4d1da251240a684e500a5018605584e5047a0532019c01f00123834053800500c24394019902d00ca4344272808d00ae))) (q (ReplayFast.packedGroup 5 0x460008009031e04a40ee800b001a013c5dc83ed0fda1f6c00880010252077405a927f194d004600082050012063c094827f148a040c5a5400d800204cc018400b8002063c004812903ba000c03983bb0502000409481dd001600c2004c005031e0034004801303c50036004800d0022005c0048013166d005e0048013040a02cc5e7401580020a04012401180262fb2006c00900170004009800b0fd602545ec400b8002004c00580eb17a9002e04a809a8013000400481dd060e40fc2138265043207b2004d1a10fa21fac3e791350d6600040018009001646843e887eb0faa2114643804f012e322a005c00123421f5441587850f9e1f640ab920509f205ec57f8035075208a46454009a3421f5441587d10fd621143e79135060e529481f80030012013c00586b31995002e103807126f1002601680030d6631a465284a516a5001e25c8f28800700040098007041207c42a98003001a002c8b7803d005600040048005000e000c006800b087a01bc00880a3002607c4104916f007a13940a2804300362862008c209074e4da2006c0010412004c0048139000e154c16a8011001a26ec01781f1022a000c1ae80cd0dd2045c30085c30b26060c21382931876047c89780748023004c4808ae080170054008800a802b00040018011001200140a282090942127c00d81811589004600080070aa6000c009820903e202bc21c84a5119609fc3748011061e127c079942102b60a4a008c0010412004c0048007000a000c21c88cb04fe12940a281f100221a7434f81a30df65084048877b043e09b42118e1280230004104827f000a02bc0038009028a154c0f8803b03a2031c06489371152199403e400b8002002400281348013000c10480090016062400287fb0bc1002e00080070aa6002c2a280030012520406780050b1e36543fd94130492010c518400b8002001c2a980030012520400981f10412002c2c7916f036a00f4918400b800207c40018009000e154c03580cf0412486c213800b089a20945af8a3b029e0992005c0011699002610481890002000c003820903e210f4013921b003e36ac12481bb0d3e0e5417d4003800e082400184e50312001c0254001800200b400483a7286900260048055006604040ff811e800300b400085251c7a1bec8fb40098066002400081f30202012402a802d000a015c272830f0b16060471d836f04b6084c0798113002a017ca1081a1005e0a940ff8f292052403c763901f008e1d749e74009800214a400483a71c7a2d82004c02d0a4e0552000c101001600cc05380090006047c2948011186a008408282850086005c01c8001129e) (q (ReplayFast.packedGroup 2 0x2a9453d8431028a48f412080068017000c06a40099556000e0028013000200240c7812900063254000800b031e002409481dd023a0494006804f002205cc0bc81f504060054183803f1e6a1aec90291a70c3606bc32d84c50fb620343f683eb0cea19dc00780d7002e018c297840d033a1a3200bc0011909) (ReplayFast.packedGroup 0 0xcc0018a3b001200040018205024100060018a3b0012002c00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38357 : (runProg 6 (evenMask 217) (s38357,get4 s38357 0) p38357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h80 h84 h93 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7372,(R u1 Z4 1)⟩,⟨Z774,Z4702,Z774,Z774⟩,⟨Z1654,(R Z5597 u100 100),Z1654,Z1654⟩,⟨Z2596,(R (R Z6787 u68 68) u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R Z7581 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4860 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1897 u53 53),Z5753,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6884,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4102,Z7796,(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z5021,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2112 121),(R Z6062 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3231,Z7045,Z3231,Z3231⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4446 u50 50),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1433,(R (R (R Z5359 u53 53) u100 100) u117 117),Z1433,Z1433⟩,⟨(R u126 Z2382 126),(R Z6630 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,Z7180,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7436 u80 80),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4744 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z6809 u68 68),Z2634,Z2634⟩⟩,⟨⟨Z296,Z3967,(R Z7613 u99 99),Z296⟩,⟨(R u93 Z1054 93),(R (R Z4883 u50 50) u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1963,Z5801,Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R Z6902 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,(R (R (R Z4238 u22 22) u53 53) u117 117),Z7835,Z452⟩,⟨Z1288,(R (R Z5047 u53 53) u117 117),Z1288,Z1288⟩,⟨(R u108 Z2164 108),Z6222,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3293 126),(R (R Z7075 u80 80) u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z653,(R Z4510 u100 100),Z653,Z653⟩,⟨(R (R u93 Z1499 93) u125 125),Z5390,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2418,(R Z6720 u68 68),Z2418,Z2418⟩,⟨Z3470,Z7210,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R Z7465 u80 80),(R u1 Z40 1)⟩,⟨Z897,(R Z4790 u76 76),Z897,Z897⟩,⟨(R Z1761 u100 100),(R Z5679 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 Z2671 56),(R Z6838 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4010 u76 76),Z7709,(R u71 Z321 71)⟩,⟨Z1129,(R Z4929 u22 22),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R (R Z6939 u80 80) u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4286,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1340,(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),Z1340,Z1340⟩,⟨(R u108 Z2219 108),Z6382,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3335,(R Z7121 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R Z699 u80 80),Z4590,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1574 u29 29),(R Z5437 u50 50),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2443,(R Z6743 u68 68),Z2443,Z2443⟩,⟨Z3521,(R Z7258 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,Z7521,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z4833 u76 76),Z935,Z935⟩,⟨Z1819,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1819,Z1819⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6858 u68 68),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4055 u22 22),(R (R Z7751 u28 28) u99 99),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z4982,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z5958 u68 68),Z2058,Z2058⟩,⟨Z3104,(R Z7000 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z518,Z4339,Z518,Z518⟩,⟨Z1384,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z1384,Z1384⟩,⟨Z2310,Z6526,Z2310,Z2310⟩,⟨Z3382,Z7147,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z4647,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R (R Z5477 u53 53) u117 117),Z1597,Z1597⟩,⟨Z2482,(R Z6762 u68 68),Z2482,Z2482⟩,⟨Z3609,Z7290,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z7381 u99 99),(R u1 Z12 1)⟩,⟨Z779,(R (R Z4715 u53 53) u117 117),Z779,Z779⟩,⟨(R Z1658 u80 80),Z5617,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2610,(R (R Z6792 u68 68) u80 80),Z2610,Z2610⟩⟩,⟨⟨(R Z269 u38 38),Z3885,(R (R Z7590 u28 28) u99 99),(R Z269 u38 38)⟩,⟨(R u84 Z1009 84),(R (R (R Z4864 u53 53) u76 76) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1908,(R (R Z5764 u53 53) u117 117),Z1908,Z1908⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4118,Z7803,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5029,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z6090,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3242,Z7051,Z3242,Z3242⟩⟩,⟨⟨(R Z625 u29 29),Z4462,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1475 93),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u126 Z2390 126),(R Z6650 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,(R Z7188 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R Z7442 u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4749 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1714,Z5646,Z1714,Z1714⟩,⟨Z2644,(R Z6815 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z305 7),(R Z3976 u76 76),Z7630,(R u7 Z305 7)⟩,⟨Z1105,(R (R Z4889 u50 50) u76 76),Z1105,Z1105⟩,⟨(R Z1973 u118 118),(R (R Z5812 u53 53) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6909,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z456,Z4262,Z456,Z456⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5200 u22 22),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R Z6294 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3306 126),(R Z7080 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4530 u38 38) u50 50),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5396,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2427,(R Z6729 u68 68),Z2427,Z2427⟩,⟨Z3489,Z7222,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R (R Z7471 u80 80) u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R (R (R Z4795 u53 53) u76 76) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1767,(R Z5691 u100 100),Z1767,Z1767⟩,⟨Z2694,(R (R Z6842 u28 28) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z326 71),(R Z4015 u76 76),Z7732,(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z4937,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R Z5848 u53 53) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3055 121),(R Z6949 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z491,(R (R Z4299 u53 53) u117 117),Z491,Z491⟩,⟨Z1361,(R Z5269 u22 22),Z1361,Z1361⟩,⟨(R u108 Z2269 108),Z6418,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3351,(R Z7128 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z703,(R Z4598 u50 50),Z703,Z703⟩,⟨(R u93 Z1580 93),(R Z5452 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2449,(R Z6748 u68 68),Z2449,Z2449⟩,⟨Z3547,Z7267,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z156,Z3854,(R Z7528 u28 28),Z156⟩,⟨(R Z942 u20 20),(R (R Z4839 u76 76) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R Z5724 u38 38),Z1825,Z1825⟩,⟨(R Z2876 u120 120),(R (R Z6863 u68 68) u99 99),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4062,(R Z7757 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z4990,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5978 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3115,Z7014,Z3115,Z3115⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4356 u53 53) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1389,(R (R (R Z5308 u22 22) u53 53) u117 117),Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R Z7155 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4659 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R (R Z5484 u53 53) u117 117),Z1614,Z1614⟩,⟨(R u108 Z2491 108),(R (R Z6769 u28 28) u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3614,(R Z7302 u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R (R Z7413 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z811,(R (R Z4734 u22 22) u76 76),Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z5626 u50 50),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2619,(R Z6798 u68 68),Z2619,Z2619⟩⟩,⟨⟨Z288,Z3911,(R Z7595 u28 28),Z288⟩,⟨(R u84 Z1018 84),(R Z4869 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1922 u117 117),(R (R Z5779 u53 53) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),Z6892,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4203 u22 22),Z7817,(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5036 u50 50),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,Z7063,Z3256,Z3256⟩⟩,⟨⟨(R u93 Z631 93),(R Z4474 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1484 93),Z5377,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2396,Z6702,Z2396,Z2396⟩,⟨Z3447,(R Z7193 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R (R Z7448 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z859,(R (R (R Z4773 u22 22) u38 38) u76 76),Z859,Z859⟩,⟨Z1744,(R (R (R Z5657 u38 38) u50 50) u100 100),Z1744,Z1744⟩,⟨Z2657,(R (R Z6822 u68 68) u99 99),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z312 7),(R Z3988 u76 76),(R Z7668 u99 99),(R u7 Z312 7)⟩,⟨Z1114,(R (R (R Z4894 u53 53) u76 76) u117 117),Z1114,Z1114⟩,⟨Z1977,(R Z5823 u50 50),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z6914,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z465,(R Z4271 u38 38),Z465,Z465⟩,⟨Z1325,(R Z5214 u22 22),Z1325,Z1325⟩,⟨Z2204,(R Z6338 u80 80),Z2204,Z2204⟩,⟨Z3319,Z7090,Z3319,Z3319⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4558,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5403 u50 50),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,(R Z6734 u68 68),Z2432,Z2432⟩,⟨Z3498,(R Z7241 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7477 u80 80),(R u65 Z68 65)⟩,⟨Z907,(R Z4804 u76 76),Z907,Z907⟩,⟨Z1773,(R (R Z5696 u50 50) u100 100),Z1773,Z1773⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6847 u28 28) u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4023 u76 76),(R (R Z7741 u28 28) u99 99),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z4947,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5856 u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z6975 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z497,Z4318,Z497,Z497⟩,⟨Z1372,(R (R (R Z5281 u22 22) u53 53) u117 117),Z1372,Z1372⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6442,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3357,(R Z7132 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4618,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1586,Z5464,Z1586,Z1586⟩,⟨Z2453,(R Z6752 u68 68),Z2453,Z2453⟩,⟨Z3564,(R Z7272 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,Z7545,(R Z164 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z4848 u76 76) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1834,Z1834⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z6868 u68 68) u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4082,(R Z7767 u28 28),(R u71 Z364 71)⟩,⟨(R u56 Z1202 56),(R (R Z5006 u38 38) u50 50),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2083,(R Z5998 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z7024,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z545,(R Z4423 u100 100),Z545,Z545⟩,⟨Z1393,Z5322,Z1393,Z1393⟩,⟨Z2339,(R Z6566 u28 28),Z2339,Z2339⟩,⟨Z3417,Z7161,Z3417,Z3417⟩⟩,⟨⟨Z759,Z4671,Z759,Z759⟩,⟨Z1633,(R (R (R Z5495 u50 50) u53 53) u117 117),Z1633,Z1633⟩,⟨(R u121 Z2535 121),(R Z6777 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7325 u99 99),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7420 u80 80),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z4740 u38 38) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1680,Z5633,Z1680,Z1680⟩,⟨Z2626,(R Z6804 u68 68),Z2626,Z2626⟩⟩,⟨⟨Z292,Z3939,Z7607,Z292⟩,⟨(R u84 (R Z1022 u68 68) 84),(R (R Z4877 u50 50) u76 76),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1955,(R Z5790 u50 50),Z1955,Z1955⟩,⟨(R u121 Z2956 121),Z6896,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4219 u22 22),(R Z7826 u99 99),Z436⟩,⟨(R u121 Z1276 121),(R Z5042 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6178,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3260 u125 125),(R Z7069 u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4490 u50 50) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5382,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2407,(R Z6715 u68 68),Z2407,Z2407⟩,⟨Z3454,(R Z7199 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R Z7454 u80 80) u99 99),(R u1 Z36 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R (R Z4778 u22 22) u50 50) u76 76),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1757,(R (R (R Z5668 u53 53) u100 100) u117 117),Z1757,Z1757⟩,⟨(R Z2663 u99 99),(R (R Z6832 u68 68) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4002 u76 76) u100 100),(R Z7696 u28 28),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R Z4921 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z5828 u53 53) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z6926,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z483,Z4278,Z483,Z483⟩,⟨Z1336,(R Z5240 u22 22),Z1336,Z1336⟩,⟨(R Z2210 u44 44),Z6366,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R Z7100 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z686,(R (R Z4575 u53 53) u117 117),Z686,Z686⟩,⟨Z1558,(R (R Z5408 u53 53) u117 117),Z1558,Z1558⟩,⟨Z2438,(R Z6739 u68 68),Z2438,Z2438⟩,⟨Z3505,(R Z7252 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3828,(R Z7488 u80 80),(R Z87 u68 68)⟩,⟨Z915,(R Z4828 u76 76),Z915,Z915⟩,⟨Z1788,(R (R (R Z5704 u53 53) u100 100) u117 117),Z1788,Z1788⟩,⟨(R u56 Z2833 56),(R Z6853 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z334,(R (R (R Z4034 u53 53) u76 76) u117 117),(R Z7746 u28 28),Z334⟩,⟨(R u71 Z1161 71),Z4956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2038 56),(R (R Z5864 u53 53) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6993 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z509,Z4331,Z509,Z509⟩,⟨Z1376,(R Z5287 u22 22),Z1376,Z1376⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6502,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3375,(R Z7138 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4634 u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1591 93),(R (R Z5469 u53 53) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6757 u68 68) u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3572,(R Z7277 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,Z7558,(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R (R (R Z4853 u38 38) u50 50) u76 76),Z969,Z969⟩,⟨(R Z1843 u44 44),(R (R Z5741 u38 38) u50 50),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z6876 u68 68),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4087,(R Z7776 u99 99),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5016,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2093 57),(R Z6018 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),Z7039,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z557,Z4435,Z557,Z557⟩,⟨(R u84 Z1425 84),Z5347,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2346 u125 125),(R Z6602 u99 99),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,Z7170,Z3425,Z3425⟩⟩,⟨⟨Z768,(R (R (R Z4680 u50 50) u53 53) u117 117),Z768,Z768⟩,⟨Z1641,(R (R Z5504 u53 53) u117 117),Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R (R Z7355 u28 28) u99 99),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7375,(R u1 Z5 1)⟩,⟨Z775,Z4706,Z775,Z775⟩,⟨(R Z1655 u80 80),(R (R Z5602 u38 38) u50 50),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2602,(R (R Z6788 u68 68) u80 80),Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7587,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1003 84),(R Z4861 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1898,(R Z5755 u50 50),Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4107 u53 53) u117 117),(R Z7798 u99 99),(R u1 Z401 1)⟩,⟨(R Z1232 u120 120),Z5022,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2115 121),Z6070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7046 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4450,Z599,Z599⟩,⟨(R u84 Z1435 84),(R Z5361 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2384 126),(R Z6634 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,(R Z7181 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R (R Z7437 u80 80) u99 99),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4745 u50 50) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5641 u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R Z6810 u68 68),Z2635,Z2635⟩⟩,⟨⟨Z298,Z3971,(R Z7616 u99 99),Z298⟩,⟨(R u93 Z1060 93),(R Z4884 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1965,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1965,Z1965⟩,⟨(R (R u121 Z2964 121) u125 125),Z6904,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z453,(R (R (R Z4239 u22 22) u53 53) u117 117),Z7846,Z453⟩,⟨Z1296,(R (R Z5052 u53 53) u117 117),Z1296,Z1296⟩,⟨(R u108 Z2166 108),Z6226,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3294 126),(R Z7076 u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z654,(R Z4515 u38 38),Z654,Z654⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5391 u50 50),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2423,(R (R Z6721 u28 28) u68 68),Z2423,Z2423⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7466 u80 80),(R u1 Z41 1)⟩,⟨Z899,(R Z4791 u76 76),Z899,Z899⟩,⟨(R Z1762 u100 100),(R Z5680 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u56 Z2672 56),(R (R Z6839 u28 28) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4011 u76 76),(R Z7713 u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z4930 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z5841 u50 50),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z6941 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4294,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,(R (R Z5256 u22 22) u100 100),Z1341,Z1341⟩,⟨(R u108 Z2221 108),Z6390,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3337,Z7122,Z3337,Z3337⟩⟩,⟨⟨(R Z700 u80 80),Z4591,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1577 u29 29),(R (R Z5439 u53 53) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2444,(R Z6745 u68 68),Z2444,Z2444⟩,⟨Z3524,Z7260,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R Z7523 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),(R (R (R Z4834 u53 53) u76 76) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1821,(R Z5717 u38 38),Z1821,Z1821⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6860 u68 68),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4058,(R (R Z7752 u28 28) u99 99),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z4985 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,(R Z5962 u68 68),Z2071,Z2071⟩,⟨(R u108 Z3105 108),(R Z7002 u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨Z1386,(R (R Z5301 u22 22) u50 50),Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6534 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,Z7149,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R Z4650 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1598,Z5480,Z1598,Z1598⟩,⟨(R u108 Z2485 108),(R Z6763 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3610,Z7292,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,(R (R Z7404 u80 80) u99 99),(R u1 Z13 1)⟩,⟨Z780,(R (R Z4716 u53 53) u117 117),Z780,Z780⟩,⟨Z1659,(R Z5619 u50 50),Z1659,Z1659⟩,⟨(R Z2611 u118 118),(R Z6793 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3886,(R Z7591 u28 28),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1011 84),(R Z4866 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1919,(R (R Z5770 u53 53) u117 117),Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4119,Z7809,(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5030 u50 50),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3243,(R Z7053 u80 80),Z3243,Z3243⟩⟩,⟨⟨Z626,Z4466,Z626,Z626⟩,⟨(R u93 Z1476 93),Z5373,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2391 126),Z6654,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z7189 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R (R Z7445 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4750 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u38 38),(R (R Z5648 u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2646,(R Z6816 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3982 u22 22) u76 76),Z7632,(R u7 Z306 7)⟩,⟨Z1108,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),Z1108,Z1108⟩,⟨(R Z1974 u118 118),(R (R Z5813 u53 53) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6910 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z459,Z4263,Z459,Z459⟩,⟨Z1315,(R (R Z5202 u22 22) u50 50),Z1315,Z1315⟩,⟨Z2187,(R (R Z6310 u28 28) u80 80),Z2187,Z2187⟩,⟨(R Z3315 u120 120),(R Z7081 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4539 u38 38) u53 53) u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u126 Z1539 126),(R Z5397 u50 50),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2428,(R Z6731 u68 68),Z2428,Z2428⟩,⟨Z3491,Z7225,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R (R Z7472 u80 80) u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z4797 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1768,(R Z5692 u100 100),Z1768,Z1768⟩,⟨(R u84 Z2696 84),(R (R Z6843 u28 28) u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4018 u76 76),(R Z7733 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z4940 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R (R Z5849 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3056 121),(R Z6961 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4300 u53 53) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1363 u28 28),(R (R Z5271 u22 22) u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2271 108),(R Z6422 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3352,(R Z7129 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z704 u80 80),(R Z4600 u50 50),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5454 u38 38),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2450,(R (R Z6749 u68 68) u80 80),Z2450,Z2450⟩,⟨Z3548,Z7269,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z159,Z3858,(R Z7530 u28 28),Z159⟩,⟨Z943,(R (R Z4842 u76 76) u100 100),Z943,Z943⟩,⟨Z1828,(R Z5725 u38 38),Z1828,Z1828⟩,⟨(R Z2877 u117 117),(R (R Z6864 u68 68) u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4063,(R Z7760 u28 28),(R u7 Z343 7)⟩,⟨Z1177,(R Z4992 u100 100),Z1177,Z1177⟩,⟨(R Z2080 u120 120),(R Z5986 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u108 Z3116 108),(R Z7017 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z541 u76 76),Z4362,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1390,(R (R (R Z5309 u22 22) u53 53) u117 117),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R Z6550 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R Z7156 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),Z4666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5488 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),(R (R Z6772 u68 68) u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3615,(R Z7305 u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R Z7415 u80 80),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4736 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R (R Z5628 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R (R Z6799 u68 68) u99 99),Z2620,Z2620⟩⟩,⟨⟨Z289,Z3915,(R Z7596 u28 28),Z289⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z4870 u50 50) u76 76),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R Z1923 u117 117),(R (R Z5784 u53 53) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),Z6893,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4210 u22 22) u38 38),(R Z7821 u99 99),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5037,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2131,(R Z6142 u99 99),Z2131,Z2131⟩,⟨Z3257,Z7065,Z3257,Z3257⟩⟩,⟨⟨Z632,(R Z4478 u100 100),Z632,Z632⟩,⟨(R u93 Z1485 93),(R (R Z5378 u53 53) u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,Z6710,Z2401,Z2401⟩,⟨Z3449,(R Z7194 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R (R Z7450 u28 28) u80 80),(R u65 Z33 65)⟩,⟨Z864,(R (R Z4774 u22 22) u76 76),Z864,Z864⟩,⟨Z1746,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),Z1746,Z1746⟩,⟨(R Z2660 u99 99),(R (R Z6829 u28 28) u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3990 u76 76),(R Z7671 u99 99),(R u7 Z314 7)⟩,⟨Z1116,(R Z4897 u76 76),Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z6915,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z472,Z4274,Z472,Z472⟩,⟨Z1326,(R (R Z5216 u22 22) u50 50),Z1326,Z1326⟩,⟨Z2206,(R Z6342 u80 80),Z2206,Z2206⟩,⟨Z3321,Z7092,Z3321,Z3321⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4559,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2433,(R Z6735 u68 68),Z2433,Z2433⟩,⟨Z3500,Z7243,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R Z7480 u80 80),(R u65 Z69 65)⟩,⟨Z908,(R (R Z4807 u50 50) u76 76),Z908,Z908⟩,⟨Z1779,(R (R (R Z5698 u53 53) u100 100) u117 117),Z1779,Z1779⟩,⟨Z2825,(R Z6848 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4026 u50 50) u76 76),(R Z7742 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z4948 u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u99 99),(R (R (R Z5858 u50 50) u53 53) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3060 121),Z6976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z499,(R Z4322 u100 100),Z499,Z499⟩,⟨Z1373,(R Z5284 u22 22),Z1373,Z1373⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6446,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3359,(R Z7134 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4619,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1588,Z5465,Z1588,Z1588⟩,⟨Z2454,(R Z6753 u68 68),Z2454,Z2454⟩,⟨Z3566,(R Z7273 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3862,(R Z7547 u99 99),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z4849 u38 38) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1837,(R Z5736 u38 38),Z1837,Z1837⟩,⟨(R u56 Z2884 56),(R Z6869 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4083,(R Z7768 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5008 u38 38) u53 53) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u57 Z2086 57),(R (R Z6002 u68 68) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),Z7026,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z547,Z4430,Z547,Z547⟩,⟨Z1421,(R (R Z5323 u53 53) u117 117),Z1421,Z1421⟩,⟨(R Z2342 u125 125),Z6570,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3418,Z7164,Z3418,Z3418⟩⟩,⟨⟨Z761,(R Z4674 u50 50),Z761,Z761⟩,⟨Z1634,(R Z5498 u50 50),Z1634,Z1634⟩,⟨(R u121 Z2541 121),(R (R Z6779 u68 68) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7336 u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7421 u80 80),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R Z4741 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R (R Z5634 u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z6805 u68 68),Z2629,Z2629⟩⟩,⟨⟨Z293,Z3947,Z7609,Z293⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z4878 u76 76),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z1957,(R (R Z5792 u53 53) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6898,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4226 u22 22),(R Z7830 u99 99),Z440⟩,⟨(R u121 Z1277 121),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6194 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3261 u125 125),(R Z7071 u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4494 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5383,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2409,(R (R Z6716 u68 68) u80 80),Z2409,Z2409⟩,⟨Z3456,(R Z7200 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7459 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,(R Z5672 u100 100),Z1758,Z1758⟩,⟨(R Z2664 u99 99),(R Z6834 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4003 u76 76) u100 100),(R Z7698 u99 99),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R Z4924 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5833 u53 53) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z6927,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z484,Z4279,Z484,Z484⟩,⟨Z1337,(R (R Z5241 u22 22) u50 50),Z1337,Z1337⟩,⟨(R Z2212 u44 44),Z6370,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3327,Z7102,Z3327,Z3327⟩⟩,⟨⟨Z687,Z4582,Z687,Z687⟩,⟨Z1560,(R (R Z5413 u53 53) u117 117),Z1560,Z1560⟩,⟨Z2439,(R Z6740 u68 68),Z2439,Z2439⟩,⟨Z3506,(R Z7254 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7491 u28 28),Z88⟩,⟨Z928,(R Z4829 u76 76),Z928,Z928⟩,⟨Z1789,(R Z5707 u100 100),Z1789,Z1789⟩,⟨(R u56 Z2834 56),(R Z6854 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4042 u76 76),(R Z7747 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z4958,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2047 56),(R (R Z5865 u53 53) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6994 u28 28) u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z514,Z4334,Z514,Z514⟩,⟨Z1377,(R (R (R Z5288 u22 22) u53 53) u117 117),Z1377,Z1377⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6506 u99 99),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3376,Z7140,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4635 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1592 93),Z5472,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6758 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3575,Z7278,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7559,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1844 u44 44),(R (R (R Z5743 u38 38) u53 53) u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6877 u68 68),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4091,(R Z7777 u99 99),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R (R Z5017 u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),(R Z6022 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z7040,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4439,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1427,(R (R Z5348 u53 53) u117 117),Z1427,Z1427⟩,⟨(R Z2347 u125 125),Z6610,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,Z7172,Z3427,Z3427⟩⟩,⟨⟨Z770,(R Z4686 u50 50),Z770,Z770⟩,⟨Z1643,(R (R Z5505 u53 53) u117 117),Z1643,Z1643⟩,⟨(R Z2556 u117 117),(R (R Z6784 u68 68) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3641,(R Z7356 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7377 u99 99),(R u1 Z6 1)⟩,⟨Z776,(R (R Z4713 u53 53) u117 117),Z776,Z776⟩,⟨(R Z1656 u80 80),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2607 u118 118),(R (R Z6790 u68 68) u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z247,Z3883,(R Z7588 u28 28),Z247⟩,⟨(R u84 Z1005 84),(R (R Z4862 u50 50) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1899,(R (R Z5757 u53 53) u117 117),Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z6886 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4114,(R Z7800 u99 99),(R u1 Z402 1)⟩,⟨Z1235,(R Z5023 u50 50),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z6074 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7048,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4454 u53 53) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1438 84),(R Z5365 u38 38),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),(R Z6642 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z7183,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7439 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4746 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1706 u99 99),(R Z5642 u50 50),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2640,(R (R Z6811 u68 68) u99 99),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z302 7),(R Z3974 u76 76),(R Z7617 u99 99),(R u7 Z302 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z4885 u53 53) u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,(R Z5806 u50 50),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6906,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z454,(R (R (R Z4240 u22 22) u53 53) u117 117),Z7848,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5053 u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2173 108),(R Z6254 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3302 126),(R Z7077 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,(R Z4518 u38 38),Z657,Z657⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5393 u53 53) u117 117),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2425,(R (R Z6724 u68 68) u99 99),Z2425,Z2425⟩,⟨Z3472,Z7219,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R (R Z7468 u80 80) u99 99),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R (R Z4793 u50 50) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,(R (R (R Z5683 u53 53) u100 100) u117 117),Z1763,Z1763⟩,⟨Z2674,(R (R Z6840 u28 28) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),(R Z4012 u76 76),(R Z7717 u99 99),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z4931 u22 22) u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5842 u50 50),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R Z6943 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4297 u53 53) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1355,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z1355,Z1355⟩,⟨(R u108 Z2222 108),Z6394,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3339,Z7123,Z3339,Z3339⟩⟩,⟨⟨(R Z701 u80 80),Z4594,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1578,(R Z5449 u100 100),Z1578,Z1578⟩,⟨Z2446,(R Z6746 u68 68),Z2446,Z2446⟩,⟨Z3545,Z7262,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R (R Z7524 u28 28) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R Z4837 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R Z5718 u38 38),Z1822,Z1822⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6861 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4059,(R (R Z7753 u28 28) u99 99),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z4986,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5970 u68 68) u80 80),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3107 108),Z7003,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z535,Z4343,Z535,Z535⟩,⟨Z1387,(R (R (R Z5303 u22 22) u53 53) u117 117),Z1387,Z1387⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6538 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,(R Z7152 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),Z4654,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,Z5481,Z1604,Z1604⟩,⟨(R u108 Z2486 108),(R (R Z6764 u68 68) u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3611,(R (R Z7297 u28 28) u80 80),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3660,(R Z7406 u80 80),(R u1 Z14 1)⟩,⟨Z782,(R (R Z4719 u53 53) u117 117),Z782,Z782⟩,⟨(R u1 Z1663 1),(R (R Z5621 u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u118 118),(R Z6795 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3895 u76 76),(R Z7592 u28 28),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1014 84),(R Z4867 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1920 u117 117),(R (R (R Z5775 u50 50) u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6890,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4191 u22 22),Z7810,(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z5031,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3247,(R Z7058 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u93 Z628 93),Z4467,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1479 93),Z5374,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u126 Z2393 126),Z6666,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z7191 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z4768 u22 22) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5649 u53 53) u117 117),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2648,(R Z6817 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3983 u22 22) u76 76),(R Z7636 u99 99),(R u7 Z309 7)⟩,⟨Z1110,(R (R Z4892 u50 50) u76 76),Z1110,Z1110⟩,⟨(R Z1975 u118 118),(R Z5817 u50 50),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨Z460,(R Z4266 u100 100),Z460,Z460⟩,⟨Z1317,(R (R (R Z5204 u22 22) u53 53) u117 117),Z1317,Z1317⟩,⟨Z2189,(R Z6318 u80 80),Z2189,Z2189⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4555,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R Z5399 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,(R Z6732 u68 68),Z2429,Z2429⟩,⟨Z3493,(R Z7238 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R (R Z7473 u80 80) u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z4798 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,(R (R Z5693 u50 50) u100 100),Z1770,Z1770⟩,⟨(R u84 Z2701 84),(R (R Z6845 u28 28) u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4019 u76 76),(R (R Z7734 u28 28) u99 99),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z4944,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),(R Z6964 u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z493,Z4306,Z493,Z493⟩,⟨(R Z1364 u28 28),(R (R (R Z5273 u22 22) u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2274 108),Z6430,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3353,(R (R Z7130 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z705,Z4602,Z705,Z705⟩,⟨(R u93 Z1582 93),(R Z5456 u38 38),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2451,(R Z6750 u68 68),Z2451,Z2451⟩,⟨Z3550,Z7270,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z7539 u99 99),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),(R (R (R Z4843 u50 50) u76 76) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1830,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1830,Z1830⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R Z6866 u68 68) u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4076 u100 100),(R Z7761 u28 28),(R u7 Z344 7)⟩,⟨Z1182,(R Z4997 u100 100),Z1182,Z1182⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5990 u28 28) u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u108 Z3117 108),(R Z7020 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z543 u76 76),Z4366,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1391,Z5317,Z1391,Z1391⟩,⟨Z2334,(R Z6558 u28 28),Z2334,Z2334⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),Z4667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5490 u53 53) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u80 80),(R Z6773 u68 68),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3616,(R Z7313 u99 99),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R (R Z7416 u80 80) u99 99),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4738 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z5630,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R Z6801 u68 68),Z2623,Z2623⟩⟩,⟨⟨Z290,Z3923,(R Z7598 u99 99),Z290⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4875 u76 76),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1951,(R (R Z5785 u53 53) u117 117),Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z6894 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4215 u22 22),(R Z7824 u99 99),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z5038 u53 53) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨(R Z3258 u125 125),Z7066,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4482 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1487 93),Z5380,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2402,(R Z6713 u68 68),Z2402,Z2402⟩,⟨Z3451,(R (R Z7195 u80 80) u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7451 u28 28) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4776 u22 22) u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1755,(R (R Z5661 u38 38) u100 100),Z1755,Z1755⟩,⟨Z2661,(R Z6830 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),(R Z3998 u76 76),Z7681,(R u7 Z315 7)⟩,⟨Z1119,(R (R (R Z4899 u53 53) u76 76) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z5826 u50 50),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,Z4275,Z473,Z473⟩,⟨Z1328,(R Z5217 u22 22),Z1328,Z1328⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨Z3322,Z7096,Z3322,Z3322⟩⟩,⟨⟨Z683,Z4562,Z683,Z683⟩,⟨(R u126 Z1546 126),(R Z5406 u50 50),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,(R Z6737 u68 68),Z2435,Z2435⟩,⟨Z3501,(R Z7249 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R Z7481 u80 80),(R u65 Z70 65)⟩,⟨Z909,(R (R (R Z4809 u53 53) u76 76) u117 117),Z909,Z909⟩,⟨Z1782,(R Z5701 u100 100),Z1782,Z1782⟩,⟨(R u56 Z2830 56),(R (R Z6849 u68 68) u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4028 u50 50) u76 76),(R Z7743 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z4950,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R (R Z5859 u50 50) u53 53) u117 117),Z2030,Z2030⟩,⟨Z3071,Z6984,Z3071,Z3071⟩⟩,⟨⟨Z500,(R Z4323 u100 100),Z500,Z500⟩,⟨Z1374,(R Z5285 u22 22),Z1374,Z1374⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6482,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3372,(R Z7135 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4623,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1589,(R Z5467 u50 50),Z1589,Z1589⟩,⟨Z2463,(R (R Z6754 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3569,(R Z7275 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R Z7549 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z4851 u38 38) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1839 u44 44),(R Z5737 u38 38),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2885 56),(R Z6872 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4084,(R Z7769 u99 99),(R (R Z386 u68 68) u80 80)⟩,⟨(R u84 Z1209 84),Z5013,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),(R Z6006 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z7034,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z548,Z4431,Z548,Z548⟩,⟨(R u84 Z1422 84),Z5344,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2344 u125 125),(R Z6574 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,Z7165,Z3422,Z3422⟩⟩,⟨⟨Z764,(R Z4676 u50 50),Z764,Z764⟩,⟨Z1637,(R (R Z5499 u53 53) u117 117),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R (R Z6780 u68 68) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3621,(R Z7346 u99 99),Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R (R Z7427 u80 80) u99 99),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z4742 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),Z5637,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6807 u68 68),Z2632,Z2632⟩⟩,⟨⟨Z294,Z3955,Z7611,Z294⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z4879 u53 53) u76 76) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1959,(R Z5796 u50 50),Z1959,Z1959⟩,⟨(R u121 Z2961 121),Z6899,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z443,(R Z4227 u22 22),(R Z7831 u99 99),Z443⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5045 u50 50),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6202,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3263 u125 125),(R (R Z7072 u28 28) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z647,(R (R (R Z4498 u53 53) u100 100) u117 117),Z647,Z647⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5386 u53 53) u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2411,(R Z6718 u68 68),Z2411,Z2411⟩,⟨Z3458,(R Z7201 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R (R Z7461 u80 80) u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z4784 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1759 u100 100),(R Z5673 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2665 u99 99),(R Z6836 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4006 u38 38) u76 76),(R Z7705 u99 99),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R Z4926 u22 22) u38 38),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5834 u53 53) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6930,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,Z4282,Z485,Z485⟩,⟨Z1338,(R (R (R Z5243 u22 22) u53 53) u117 117),Z1338,Z1338⟩,⟨(R Z2214 u44 44),(R Z6374 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3328,Z7104,Z3328,Z3328⟩⟩,⟨⟨Z695,Z4586,Z695,Z695⟩,⟨Z1562,(R (R Z5414 u53 53) u117 117),Z1562,Z1562⟩,⟨Z2440,(R (R Z6741 u68 68) u99 99),Z2440,Z2440⟩,⟨Z3517,(R Z7255 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R Z7494 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z930,(R Z4830 u76 76),Z930,Z930⟩,⟨Z1790,(R Z5708 u38 38),Z1790,Z1790⟩,⟨Z2868,(R Z6855 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R Z4046 u76 76),(R (R Z7748 u28 28) u99 99),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z4962 u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2049 56),(R (R Z5871 u53 53) u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6995 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z515,Z4335,Z515,Z515⟩,⟨Z1378,(R Z5290 u22 22),Z1378,Z1378⟩,⟨Z2295,Z6514,Z2295,Z2295⟩,⟨Z3378,Z7143,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),Z4642,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1594 93),Z5473,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6759 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3579,Z7284,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4857 u38 38) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1871,Z1871⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6881 u68 68),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u1 Z395 1),Z4094,(R Z7780 u99 99),(R u1 Z395 1)⟩,⟨(R u84 Z1220 84),Z5019,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2097 57),Z6030,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7042,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4442,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1429 84),(R Z5353 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2377 126),Z6618,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z7173 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z771,(R Z4692 u50 50),Z771,Z771⟩,⟨Z1650,(R (R (R Z5594 u53 53) u100 100) u117 117),Z1650,Z1650⟩,⟨Z2589,(R (R Z6785 u68 68) u80 80),Z2589,Z2589⟩,⟨Z3642,(R Z7357 u28 28),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7378 u99 99),(R u1 Z7 1)⟩,⟨Z777,(R (R Z4714 u53 53) u117 117),Z777,Z777⟩,⟨(R Z1657 u80 80),(R (R Z5613 u53 53) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2608 u118 118),(R (R Z6791 u68 68) u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3884,(R Z7589 u28 28),(R Z268 u22 22)⟩,⟨(R u84 Z1007 84),(R Z4863 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,Z5760,Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4116,(R Z7801 u99 99),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5025 u53 53) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z6082,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7050,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4455 u53 53) u117 117),Z621,Z621⟩,⟨(R Z1443 u76 76),(R (R Z5367 u38 38) u50 50),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2388 126),(R Z6646 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,Z7185,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7441 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5643 u53 53) u117 117),Z1712,Z1712⟩,⟨Z2643,(R Z6813 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z304 7),(R Z3975 u76 76),Z7625,(R u7 Z304 7)⟩,⟨Z1103,(R Z4888 u76 76),Z1103,Z1103⟩,⟨(R Z1971 u118 118),(R (R Z5807 u53 53) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z455,Z4254,Z7852,Z455⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5198 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),(R Z6266 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3303 126),(R Z7079 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,(R Z4523 u38 38),Z663,Z663⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5395,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2426,(R Z6726 u68 68),Z2426,Z2426⟩,⟨Z3488,(R Z7220 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R (R Z7469 u80 80) u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z4794 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1764 u100 100),(R Z5686 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u56 Z2683 56),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4014 u76 76),Z7725,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R (R Z5843 u53 53) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),(R Z6944 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4298 u53 53) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1358,(R Z5268 u22 22),Z1358,Z1358⟩,⟨(R Z2241 u99 99),(R Z6410 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3341,Z7126,Z3341,Z3341⟩⟩,⟨⟨(R Z702 u80 80),Z4595,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1579 u29 29),(R (R (R Z5450 u53 53) u100 100) u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2448,(R Z6747 u68 68),Z2448,Z2448⟩,⟨Z3546,(R Z7265 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,(R Z7526 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R (R (R Z4838 u38 38) u76 76) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1824,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1824,Z1824⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6862 u68 68),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4060,(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R Z4987 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),(R Z5974 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u108 Z3114 108),Z7011,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z538,Z4350,Z538,Z538⟩,⟨Z1388,(R Z5306 u22 22),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6542 u28 28) u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R Z7153 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4658 u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R Z5482 u50 50),Z1606,Z1606⟩,⟨Z2488,(R Z6768 u68 68),Z2488,Z2488⟩,⟨Z3613,(R (R Z7300 u80 80) u99 99),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7409 u80 80),(R u1 Z15 1)⟩,⟨Z783,Z4730,Z783,Z783⟩,⟨(R u1 Z1666 1),Z5625,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R (R Z6796 u28 28) u68 68),Z2613,Z2613⟩⟩,⟨⟨Z287,Z3899,(R Z7594 u28 28),Z287⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4868 u76 76),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1921 u117 117),(R Z5778 u50 50),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4195 u22 22),Z7815,(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R (R Z5032 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R Z6130 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,(R Z7061 u99 99),Z3255,Z3255⟩⟩,⟨⟨Z629,(R (R Z4470 u38 38) u100 100),Z629,Z629⟩,⟨(R u93 Z1481 93),(R Z5376 u50 50),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2394 126),Z6682,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R (R Z7192 u28 28) u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R (R Z7447 u28 28) u80 80),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z4771 u22 22) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R (R Z5653 u38 38) u100 100),Z1743,Z1743⟩,⟨Z2652,(R (R Z6819 u28 28) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z310 7),(R Z3986 u76 76),(R Z7667 u99 99),(R u7 Z310 7)⟩,⟨Z1113,(R (R Z4893 u50 50) u76 76),Z1113,Z1113⟩,⟨(R Z1976 u118 118),(R (R Z5819 u53 53) u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3019 57),Z6912,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z462,(R Z4267 u100 100),Z462,Z462⟩,⟨Z1322,(R Z5212 u22 22),Z1322,Z1322⟩,⟨Z2200,(R (R Z6322 u80 80) u99 99),Z2200,Z2200⟩,⟨Z3318,(R Z7088 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4556,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5402,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2430,(R (R Z6733 u68 68) u80 80),Z2430,Z2430⟩,⟨Z3495,Z7240,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7474 u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z4803 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1771,(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),Z1771,Z1771⟩,⟨(R u84 Z2707 84),(R (R Z6846 u28 28) u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4022 u76 76),(R Z7739 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z4946 u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5855 u50 50),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),(R Z6972 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z496,Z4310,Z496,Z496⟩,⟨Z1370,(R (R Z5279 u22 22) u50 50),Z1370,Z1370⟩,⟨(R u108 Z2280 108),Z6438,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3355,(R Z7131 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1583 93),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2452,(R Z6751 u68 68),Z2452,Z2452⟩,⟨Z3563,Z7271,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,Z3860,Z7541,Z163⟩,⟨(R u84 Z947 84),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R Z5730 u38 38),Z1831,Z1831⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z6867 u68 68) u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4079 u38 38),(R Z7762 u28 28),(R u71 Z363 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5994 u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3119,(R Z7021 u99 99),Z3119,Z3119⟩⟩,⟨⟨(R Z544 u76 76),(R Z4422 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1392,Z5319,Z1392,Z1392⟩,⟨Z2336,(R Z6562 u28 28),Z2336,Z2336⟩,⟨Z3415,Z7160,Z3415,Z3415⟩⟩,⟨⟨(R Z754 u80 80),Z4670,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5494 u50 50),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6774 u68 68),Z2507,Z2507⟩,⟨Z3618,(R Z7322 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R Z7418 u80 80),(R u65 Z19 65)⟩,⟨(R u1 Z821 1),(R (R Z4739 u76 76) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1675 1),(R Z5632 u50 50),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,(R Z6803 u68 68),Z2625,Z2625⟩⟩,⟨⟨Z291,(R Z3931 u38 38),(R Z7605 u99 99),Z291⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4876 u76 76),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1954,Z5789,Z1954,Z1954⟩,⟨(R u121 Z2955 121),Z6895,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4218 u22 22),(R Z7825 u99 99),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5041,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6162,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3259 u125 125),(R Z7068 u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4486 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1490 93),Z5381,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2404,(R Z6714 u68 68),Z2404,Z2404⟩,⟨Z3452,(R Z7197 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7452 u28 28) u80 80),Z35⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4777 u22 22) u76 76),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1756,(R Z5667 u100 100),Z1756,Z1756⟩,⟨(R Z2662 u99 99),(R Z6831 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3999 u76 76),(R Z7692 u28 28),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z4900 u53 53) u76 76) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),(R Z5827 u50 50),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R Z6925 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z476,Z4276,Z476,Z476⟩,⟨Z1331,(R (R (R Z5218 u22 22) u53 53) u117 117),Z1331,Z1331⟩,⟨Z2209,(R Z6362 u28 28),Z2209,Z2209⟩,⟨Z3325,(R Z7097 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z684,Z4570,Z684,Z684⟩,⟨Z1553,(R Z5407 u50 50),Z1553,Z1553⟩,⟨Z2437,(R (R Z6738 u28 28) u68 68),Z2437,Z2437⟩,⟨Z3503,(R (R Z7250 u28 28) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R Z7486 u80 80),(R u65 Z71 65)⟩,⟨Z910,(R (R Z4826 u76 76) u100 100),Z910,Z910⟩,⟨Z1787,(R (R (R Z5703 u53 53) u100 100) u117 117),Z1787,Z1787⟩,⟨(R u56 Z2832 56),(R Z6851 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4030 u76 76),(R Z7745 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z4951,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2036 56),(R Z5862 u50 50),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6985 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4330,Z503,Z503⟩,⟨Z1375,(R (R Z5286 u22 22) u50 50),Z1375,Z1375⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6494 u28 28),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3373,(R Z7136 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4630,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1590 93),Z5468,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6756 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3570,(R Z7276 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R Z7550 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R Z4852 u38 38) u76 76),Z958,Z958⟩,⟨(R Z1842 u44 44),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u56 Z2888 56),(R Z6875 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z387,Z4086,Z7774,Z387⟩,⟨Z1210,(R Z5015 u50 50),Z1210,Z1210⟩,⟨(R u57 Z2091 57),(R Z6010 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),(R Z7038 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,Z4434,Z551,Z551⟩,⟨Z1424,(R Z5346 u50 50),Z1424,Z1424⟩,⟨(R Z2345 u125 125),Z6594,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,Z7166,Z3424,Z3424⟩⟩,⟨⟨Z765,(R (R (R Z4679 u50 50) u53 53) u117 117),Z765,Z765⟩,⟨Z1639,Z5502,Z1639,Z1639⟩,⟨(R u121 Z2547 121),(R (R Z6782 u68 68) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7354 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R Z7432 u80 80),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4743 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5638 u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,(R (R Z6808 u28 28) u68 68),Z2633,Z2633⟩⟩,⟨⟨Z295,(R (R Z3959 u53 53) u117 117),(R Z7612 u99 99),Z295⟩,⟨(R u93 Z1051 93),(R Z4882 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1961,(R (R Z5798 u53 53) u117 117),Z1961,Z1961⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z446,(R (R Z4230 u22 22) u50 50),(R Z7832 u99 99),Z446⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5046 u50 50),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6206 u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3291 126),(R Z7074 u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z652,(R (R (R Z4499 u53 53) u100 100) u117 117),Z652,Z652⟩,⟨(R (R u93 Z1498 93) u125 125),Z5389,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2413,(R Z6719 u68 68),Z2413,Z2413⟩,⟨Z3469,(R Z7208 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,(R Z7463 u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R (R Z4787 u76 76) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1760 u100 100),(R (R (R Z5676 u53 53) u100 100) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2666,(R Z6837 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4007 u38 38) u76 76),Z7707,(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R Z4927 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5838 u50 50),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z486,Z4283,Z486,Z486⟩,⟨Z1339,(R (R (R Z5252 u22 22) u50 50) u100 100),Z1339,Z1339⟩,⟨(R u108 Z2216 108),Z6378,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3333,Z7105,Z3333,Z3333⟩⟩,⟨⟨Z696,Z4587,Z696,Z696⟩,⟨Z1563,Z5435,Z1563,Z1563⟩,⟨Z2441,(R Z6742 u68 68),Z2441,Z2441⟩,⟨Z3519,(R Z7256 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,Z7500,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R (R Z4832 u50 50) u76 76),Z932,Z932⟩,⟨Z1791,(R Z5709 u38 38),Z1791,Z1791⟩,⟨Z2869,(R (R Z6856 u68 68) u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R Z4047 u76 76),(R (R Z7749 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z4981,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u38 38),(R Z5954 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3102,(R Z6999 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z517,Z4338,Z517,Z517⟩,⟨Z1379,(R (R (R Z5294 u22 22) u53 53) u117 117),Z1379,Z1379⟩,⟨Z2306,Z6522,Z2306,Z2306⟩,⟨Z3380,(R Z7145 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),Z4646,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1595 93),Z5476,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2481 108),(R Z6761 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3606,Z7285,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R Z7578 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4859 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z5749 u38 38) u53 53) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 Z2897 56),(R Z6883 u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4095,Z7789,(R u1 Z396 1)⟩,⟨Z1222,Z5020,Z1222,Z1222⟩,⟨(R u57 Z2099 57),Z6046,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3211,(R Z7043 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4443,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),(R Z5358 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),Z6622,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7178 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z773,(R (R Z4695 u53 53) u117 117),Z773,Z773⟩,⟨(R Z1653 u80 80),(R Z5596 u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2590,(R (R (R Z6786 u68 68) u80 80) u99 99),Z2590,Z2590⟩,⟨Z3644,(R Z7370 u99 99),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38357 ok38357)
