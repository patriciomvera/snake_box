import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s16704 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8053932104) (lf 1138821) (lf 1138821)) (lf 69823216705591) (lf 1153058959936684220) (lf 85768618328092)) (node (node (lf 1220629) (lf 16845947016) (lf 1220629) (lf 1220629)) (lf 936861435992506508) (lf 3391845) (lf 918828888695078956)) (node (node (lf 12416508069) (lf 828755800930730020) (lf 12416508069) (lf 12416508069)) (lf 1835220) (lf 116557561364538) (lf 98963160858676)) (node (lf 12953460881) (lf 1957999) (lf 105559827677208) (lf 117654455763002))) (node (node (node (lf 11074117765) (lf 981901275053113428) (lf 11074117765) (lf 11074117765)) (lf 869299194305118384) (lf 17249067201) (lf 918820093944234012)) (node (node (lf 12215050386) (lf 1130500273828397082) (lf 12215050386) (lf 12215050386)) (lf 123709085573325) (lf 3416479) (lf 94566053920812)) (node (lf 1450121) (lf 15101305037) (lf 119856096428122) (lf 7822284278442500816950)) (node (lf 1387137825643986964) (lf 679987) (lf 116555346771992) (lf 139646433312826))) (node (node (node (lf 112710479126669) (lf 1144031961552830550) (lf 112710479126669) (lf 112710479126669)) (lf 46734412161093) (lf 3424565) (lf 1008892085149630492)) (node (node (lf 103914386186389) (lf 12349390984) (lf 103914386186389) (lf 103914386186389)) (lf 14430134467) (lf 9329000472) (lf 864790089333997620)) (node (lf 26941055082509) (lf 122610245099727) (lf 85769960259608) (lf 981884781439172662)) (node (lf 105015642841255) (lf 9224480056518695862450) (lf 139646433312792) (lf 981890278594658368))) (node (node (node (lf 9731940489) (lf 8053932132) (lf 9731940489) (lf 9731940489)) (lf 120410416455883) (lf 3342673) (lf 810742498040643628)) (node (node (lf 11476983971) (lf 6051225691885624573972) (lf 11476983971) (lf 11476983971)) (lf 1761367) (lf 954857688331354156) (lf 8265060178308352278580)) (node (lf 16040452263) (lf 6778560549) (lf 1008905279020367896) (lf 1008911876090232890)) (node (lf 34638576050203) (lf 16577650871) (lf 8264952078723155656732) (lf 1008918473160097864)))) (node (node (node (node (lf 1204363) (lf 981896875664425036) (lf 1204363) (lf 1204363)) (lf 140200551833775) (lf 1720444884563640382) (lf 7822284264148849655836)) (node (node (lf 46732801187861) (lf 138004682309742) (lf 46732801187861) (lf 46732801187861)) (lf 14027448523) (lf 3359091) (lf 954857685714108460)) (node (node (lf 11879637129) (lf 114361558679632) (lf 11879637129) (lf 11879637129)) (lf 1558297154224275482) (lf 9329115194) (lf 98964100431924)) (node (lf 1466419) (lf 17114718383) (lf 6711476248) (lf 119853613269050))) (node (node (node (lf 13221798021) (lf 116555346903124) (lf 13221798021) (lf 13221798021)) (lf 1153027620231119024) (lf 3449251) (lf 954848889755303964)) (node (node (lf 50031738724379) (lf 138001058660388) (lf 50031738724379) (lf 50031738724379)) (lf 123709085556881) (lf 3441023) (lf 7822239241346715402292)) (node (lf 58827831877675) (lf 14832738461) (lf 139647305891940) (lf 864791192066850870)) (node (lf 9002857885867424759956) (lf 2007251) (lf 119853479051288) (lf 105561169920064))) (node (node (node (lf 112711552835717) (lf 1008926170412744794) (lf 112711552835717) (lf 112711552835717)) (lf 117111747289221) (lf 3408183) (lf 9371954881531346681884)) (node (node (lf 990878240020267148) (lf 5682263784414951669772) (lf 990878240020267148) (lf 990878240020267148)) (lf 1744981) (lf 85771235573788) (lf 8265006135112823734324)) (node (lf 792728653582860428) (lf 1008928926708973774) (lf 954857684640038936) (lf 100062672486454)) (node (lf 7010591510958326464662) (lf 8523817079) (lf 7822194192156302082076) (lf 1008911876358930496))) (node (node (node (lf 14026940553) (lf 139646433427558) (lf 14026940553) (lf 14026940553)) (lf 981897982156300426) (lf 3490133) (lf 864785690750566444)) (node (node (lf 15235113123) (lf 7010456383720266088468) (lf 15235113123) (lf 15235113123)) (lf 188024407965783) (lf 94567328989228) (lf 954862083760619572)) (node (lf 20401496108) (lf 196820501061730) (lf 98964099989528) (lf 1144019866924613690)) (node (lf 1414162721943142426) (lf 3080313) (lf 810733702887145500) (lf 116555346772040)))) (node (node (node (node (lf 1597587) (lf 112157031956556) (lf 1597587) (lf 1597587)) (lf 139650796011694) (lf 140204310257855) (lf 864776898415689756)) (node (node (lf 117110136348821) (lf 138000119021610) (lf 117110136348821) (lf 117110136348821)) (lf 13893198023) (lf 3375481) (lf 981879283478380588)) (node (node (lf 1368201) (lf 1071961177267748926) (lf 1368201) (lf 1368201)) (lf 9224371956933029609626) (lf 112159514984524) (lf 918834384642457654)) (node (lf 12282405043) (lf 16040730801) (lf 1008918473160097816) (lf 123152416636986))) (node (node (node (lf 1269899) (lf 1144030862041235540) (lf 1269899) (lf 1269899)) (lf 14161584323) (lf 3326221) (lf 8043744272225569259548)) (node (node (lf 981870491076804746) (lf 138001058709546) (lf 981870491076804746) (lf 981870491076804746)) (lf 5839167571) (lf 94567328481304) (lf 819754095341912116)) (node (lf 94569476931722) (lf 69825498701915) (lf 774704900767711256) (lf 918834386253217846)) (node (lf 1396180759832092722) (lf 2023635) (lf 123152416636952) (lf 9371864829330008408128))) (node (node (node (lf 7527046280383705464964) (lf 1144034160576086106) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 116561924366468) (lf 3391803) (lf 1144000075715608604)) (node (node (lf 990895282651824268) (lf 7010429357724455305228) (lf 990895282651824268) (lf 990895282651824268)) (lf 1531270608053633044) (lf 119857237147676) (lf 864790092555223092)) (node (lf 11879702699) (lf 193520556818512) (lf 94566053412888) (lf 1144014369366786102)) (node (lf 9076653869361651826838) (lf 8523800679) (lf 774704905868115996) (lf 105559962189888))) (node (node (node (lf 10403094675) (lf 16845553800) (lf 10403094675) (lf 10403094675)) (lf 44535388872717) (lf 3359067) (lf 94566053527596)) (node (node (lf 12148056227) (lf 828755799856988180) (lf 12148056227) (lf 12148056227)) (lf 14967038103) (lf 12080414772) (lf 9371900851529957670964)) (node (lf 1450159) (lf 61030076801067) (lf 105557411708952) (lf 981896874993221690)) (node (lf 12685058221) (lf 2056413) (lf 819740900799725596) (lf 119853881704520)))) (node (node (node (node (lf 10000343173) (lf 112158239965260) (lf 10000343173) (lf 10000343173)) (lf 106115691421881) (lf 9445881521099733975230) (lf 85769960620060)) (node (node (lf 954862087519248530) (lf 138004682424430) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040845519) (lf 3473785) (lf 94564845912108)) (node (lf 1515685) (lf 14832853205) (lf 116557561659476) (lf 100062403706934)) (node (lf 819754100241744018) (lf 974931) (lf 1144026463994478616) (lf 139646433263674))) (node (node (node (lf 147339658756109) (lf 117654590095446) (lf 147339658756109) (lf 147339658756109)) (lf 14161633475) (lf 3195179) (lf 981870487519576092)) (node (node (lf 1946378253) (lf 138002266783818) (lf 1946378253) (lf 1946378253)) (lf 14698586323) (lf 12885426200) (lf 981883680853540916)) (node (lf 26941055131661) (lf 123710025195727) (lf 981870486713761816) (lf 954863183674900534)) (node (lf 101717107957911) (lf 2056371) (lf 8053882904) (lf 954868682172563520))) (node (node (node (lf 1433739) (lf 123153356193888) (lf 1433739) (lf 1433739)) (lf 14362984647) (lf 3408193) (lf 1144000075715772444)) (node (node (lf 6510092313) (lf 7010456379322219577356) (lf 6510092313) (lf 6510092313)) (lf 14832804037) (lf 810742500255236140) (lf 98962757976116)) (node (lf 11745452199) (lf 7181475939) (lf 98960878764056) (lf 105557948629050)) (node (lf 12953526455) (lf 7986798647) (lf 810733699665920028) (lf 105560230641728))) (node (node (node (lf 12013723795) (lf 138000521560112) (lf 12013723795) (lf 12013723795)) (lf 121509793849485) (lf 3408225) (lf 94565114118188)) (node (node (lf 810742502000967812) (lf 101165405749274) (lf 810742502000967812) (lf 810742502000967812)) (lf 15101255893) (lf 100064886734902) (lf 981883681927544884)) (node (lf 1450157) (lf 876589) (lf 7114014744) (lf 981901273039798330)) (node (lf 1564735) (lf 2105533) (lf 918820090991296540) (lf 6845923400))))) (node (node (node (node (node (lf 1204357) (lf 139646433312840) (lf 1204357) (lf 1204357)) (lf 106115691372719) (lf 2089087) (lf 85769020981276)) (node (node (lf 29139004497941) (lf 138002266390602) (lf 29139004497941) (lf 29139004497941)) (lf 990906280989769868) (lf 3457383) (lf 918828889097732140)) (node (node (lf 11208532105) (lf 101166882275376) (lf 11208532105) (lf 11208532105)) (lf 52232909905947) (lf 9328951354) (lf 98964100382772)) (node (lf 1581233) (lf 69826438324327) (lf 105560230330392) (lf 117654858416186))) (node (node (node (lf 13221601413) (lf 1008922871475208276) (lf 13221601413) (lf 13221601413)) (lf 9445602264933595545776) (lf 2105569) (lf 9371864809538799108124)) (node (node (lf 14362534034) (lf 138001058578458) (lf 14362534034) (lf 14362534034)) (lf 14027448525) (lf 3359103) (lf 1144008871808679980)) (node (lf 1515657) (lf 15101304989) (lf 119856096542810) (lf 8043645207327418089526)) (node (lf 169328347742228) (lf 1666396739890462770) (lf 116556286296088) (lf 139646433427514))) (node (node (node (lf 112711552868493) (lf 117655798104150) (lf 112711552868493) (lf 112711552868493)) (lf 55531042054213) (lf 3506485) (lf 1008892085283848220)) (node (node (lf 103914386137229) (lf 13288915080) (lf 103914386137229) (lf 103914386137229)) (lf 14430134419) (lf 9329115160) (lf 7527136372163099492404)) (node (lf 97318390292621) (lf 140202699612375) (lf 1144000075715018776) (lf 9371927874227233570870)) (node (lf 105015642841239) (lf 2007253) (lf 139646433427480) (lf 981890278997311552))) (node (node (node (lf 11879456909) (lf 139646433312868) (lf 11879456909) (lf 11879456909)) (lf 120410282221763) (lf 3375445) (lf 810742498980167724)) (node (node (lf 12013854883) (lf 6272586620770541846548) (lf 12013854883) (lf 12013854883)) (lf 1540295950055694418) (lf 119858310889516) (lf 918833286741590068)) (node (lf 16040583343) (lf 1603336999258325028) (lf 98962757812248) (lf 105559827677242)) (node (lf 1414164371814629418) (lf 25233924214) (lf 810733701544968220) (lf 112156897542216)))) (node (node (node (node (lf 1335435) (lf 981896876067078220) (lf 1335435) (lf 1335435)) (lf 105565935550638) (lf 1720444884563509310) (lf 8043645193033766928412)) (node (node (lf 117108525670547) (lf 137999850504204) (lf 117108525670547) (lf 117108525670547)) (lf 14027448519) (lf 3391859) (lf 954857686116761644)) (node (node (lf 1450151) (lf 122058140074078) (lf 1450151) (lf 1450151)) (lf 1558295504352788506) (lf 12885770304) (lf 1144013269855191092)) (node (lf 3691421747) (lf 139654017433774) (lf 7114129432) (lf 119853881704506))) (node (node (node (lf 9731907717) (lf 116556286427220) (lf 9731907717) (lf 9731907717)) (lf 1153027620096901296) (lf 3514795) (lf 954848890023739420)) (node (node (lf 155037179543579) (lf 138000521805872) (lf 155037179543579) (lf 155037179543579)) (lf 14027432081) (lf 3539327) (lf 7896026217641687826484)) (node (lf 163834346438699) (lf 8265136760400524181660) (lf 9329115242) (lf 100062269603894)) (node (lf 9002839869819446395028) (lf 2007219) (lf 119853881704472) (lf 918839883811356736))) (node (node (node (lf 112711552966797) (lf 119853881786458) (lf 112711552966797) (lf 112711552966797)) (lf 116561924366530) (lf 3424567) (lf 85768752889884)) (node (node (lf 990895282651873428) (lf 747678911399362572) (lf 990895282651873428) (lf 990895282651873428)) (lf 46734814781461) (lf 105563585773596) (lf 864790091213045812)) (node (lf 846773498580123788) (lf 1144037465621479630) (lf 981879282806915096) (lf 100063612010550)) (node (lf 9076653869361651925158) (lf 8121147495) (lf 8043555121041219354652) (lf 1008911876761583680))) (node (node (node (lf 14027202705) (lf 139646433427562) (lf 14027202705) (lf 14027202705)) (lf 981896882577490058) (lf 3539285) (lf 918828887084318764)) (node (node (lf 1351717) (lf 6272631656766815633428) (lf 1351717) (lf 1351717)) (lf 14430134423) (lf 94567329103916) (lf 954862083894837300)) (node (lf 106114751783085) (lf 7181459531) (lf 1144013269854748696) (lf 6711476282)) (node (lf 12953559221) (lf 2089211) (lf 9371756723147742019612) (lf 117654455763016)))) (node (node (node (node (lf 1597603) (lf 112157300392012) (lf 1597603) (lf 1597603)) (lf 1581121) (lf 140203773386943) (lf 9371810766343270563868)) (node (node (lf 117110136283269) (lf 138000521674800) (lf 117110136283269) (lf 117110136283269)) (lf 14966972619) (lf 3408249) (lf 981879283881033772)) (node (lf 12416589989) (lf 9224362949183415074970) (lf 13691076684) (lf 963870381587251254)) (node (lf 12148170915) (lf 2105553) (lf 112156897542168) (lf 6845923386))) (node (node (node (lf 1400971) (lf 981902373356781654) (lf 1400971) (lf 1400971)) (lf 15235326147) (lf 3293467) (lf 963856088875843612)) (node (node (lf 119857170497674) (lf 1130514568553513002) (lf 119857170497674) (lf 119857170497674)) (lf 6107603027) (lf 12080021528) (lf 9371765743541136310324)) (node (lf 95668988559498) (lf 69825498701911) (lf 810733698323546136) (lf 918834386655871030)) (node (lf 170432221601842) (lf 2023603) (lf 123153356161048) (lf 8043735284817523802176))) (node (node (node (lf 1187979) (lf 119854821359706) (lf 1187979) (lf 1187979)) (lf 117661570228418) (lf 3440955) (lf 85769021341724)) (node (node (lf 4362313753) (lf 693636815382593548) (lf 4362313753) (lf 4362313753)) (lf 186922681532436) (lf 10469851164) (lf 9371810779537410097204)) (node (lf 11879702695) (lf 15101321425) (lf 819754091852234776) (lf 100063612059702)) (node (lf 9076653868811560468630) (lf 8523800663) (lf 6715425576528734748700) (lf 105560230625344))) (node (node (node (lf 12013707411) (lf 137999045165082) (lf 12013707411) (lf 12013707411)) (lf 114912724082885) (lf 3391835) (lf 864785693166534700)) (node (node (lf 12148121765) (lf 828759098391920660) (lf 12148121765) (lf 12148121765)) (lf 14430036119) (lf 98965375451188) (lf 963869283015376948)) (node (lf 12953460911) (lf 61030076604459) (lf 116553870163992) (lf 1008918473160097850)) (node (lf 12685058205) (lf 2056381) (lf 819740901202378780) (lf 123152013983816)))) (node (node (node (node (lf 11074084997) (lf 1144026463994724428) (lf 11074084997) (lf 11074084997)) (lf 106115691421873) (lf 9445881521099197104318) (lf 8043699236229295472668)) (node (node (lf 954862087049461892) (lf 1130493676758532122) (lf 954862087049461892) (lf 954862087049461892)) (lf 1712209) (lf 3506553) (lf 94565114347564)) (node (lf 1351817) (lf 14832853197) (lf 117657073172566) (lf 100062672142390)) (node (lf 1482805) (lf 974899) (lf 981901273039798296) (lf 7114375226))) (node (node (node (lf 95117487743109) (lf 117654858530902) (lf 95117487743109) (lf 95117487743109)) (lf 15235375299) (lf 3211569) (lf 981870487788011548)) (node (node (lf 1946329101) (lf 93468555804714) (lf 1946329101) (lf 1946329101)) (lf 14295916739) (lf 116557561364504) (lf 98962757861428)) (node (lf 24741897609229) (lf 140202833862875) (lf 85768618082328) (lf 9371900852629469298742)) (node (lf 105015777091751) (lf 1859795) (lf 139646433263640) (lf 9371900858127027437632))) (node (node (node (lf 1695883) (lf 123153356243040) (lf 1695883) (lf 1695883)) (lf 117661570228418) (lf 3440961) (lf 7527082324569524437036)) (node (node (lf 11476967587) (lf 101166210973708) (lf 11476967587) (lf 11476967587)) (lf 14832803989) (lf 819749699509993516) (lf 98964100153396)) (node (lf 12819226795) (lf 7181492323) (lf 918833285130780696) (lf 918839882200645690)) (node (lf 12953526453) (lf 7986667575) (lf 7527082315773431414812) (lf 105561170198592))) (node (node (node (lf 14161207443) (lf 16845832328) (lf 14161207443) (lf 14161207443)) (lf 121510062301325) (lf 3440993) (lf 7822338316140471222316)) (node (node (lf 12282290339) (lf 12349390998) (lf 12282290339) (lf 12282290339)) (lf 15034138836) (lf 12214681654) (lf 981883682867068980)) (node (lf 106114751766673) (lf 827469) (lf 8053538840) (lf 116554944118842)) (node (lf 35738356244535) (lf 2007261) (lf 954848888547131420) (lf 7114358856))))) (node (node (node (node (node (lf 1335429) (lf 954875277900152908) (lf 1335429) (lf 1335429)) (lf 140200686117047) (lf 69826438225983) (lf 85769960505372)) (node (node (lf 46731190542357) (lf 138002669043792) (lf 46731190542357) (lf 46731190542357)) (lf 990904631520952460) (lf 3309935) (lf 918828890037256236)) (node (node (lf 1368229) (lf 107764488912964) (lf 1368229) (lf 1368229)) (lf 52232909840411) (lf 868410) (lf 1144013269855141940)) (node (lf 1450129) (lf 201218077835366) (lf 105561169854488) (lf 1008926169741606970))) (node (node (node (lf 11074183301) (lf 1008922871877861460) (lf 11074183301) (lf 11074183301)) (lf 1153027620231151800) (lf 2105537) (lf 8043735265026314502172)) (node (node (lf 14362787991) (lf 1130507970409906202) (lf 14362787991) (lf 14362787991)) (lf 15101206735) (lf 3383707) (lf 7084369478396991160372)) (node (lf 828759099600830600) (lf 14832804045) (lf 9329000548) (lf 864791190724673590)) (node (lf 103916265447573) (lf 2023669) (lf 1144030862041055256) (lf 105559827742784))) (node (node (node (lf 95118293049477) (lf 1008926170010091610) (lf 95118293049477) (lf 95118293049477)) (lf 55531042086981) (lf 3522869) (lf 1008892085552283676)) (node (node (lf 121506572181645) (lf 104465953783870) (lf 121506572181645) (lf 121506572181645)) (lf 14698569923) (lf 774704907143184412) (lf 7822284277342989189172)) (node (lf 103915460010125) (lf 140202699612367) (lf 810742494416699416) (lf 1008906378800791606)) (node (lf 105015642742935) (lf 2007221) (lf 6641602571436743295004) (lf 981890279936835648))) (node (node (node (lf 14026940557) (lf 139646433427556) (lf 14026940557) (lf 14026940557)) (lf 120410416439491) (lf 3391829) (lf 819749696892747820)) (node (node (lf 15235080355) (lf 6493947549655459119124) (lf 15235080355) (lf 15235080355)) (lf 1540295950055694418) (lf 981879286095626284) (lf 918833287144243252)) (node (lf 8781505959783715651750) (lf 1612353545167495266) (lf 98962892029976) (lf 105560230330426)) (node (lf 1414164371814629402) (lf 25233924214) (lf 810733701679185948) (lf 112157300195400)))) (node (node (node (node (lf 1597579) (lf 1008918473428697164) (lf 1597579) (lf 1597579)) (lf 139650863194294) (lf 141304358756543) (lf 864776897073512476)) (node (node (lf 117110136283283) (lf 1130514566540247052) (lf 117110136283283) (lf 117110136283283)) (lf 14966989007) (lf 3424627) (lf 963864884968865836)) (node (node (lf 12416508041) (lf 828759099868315690) (lf 12416508041) (lf 12416508041)) (lf 9224371956933029675210) (lf 12885884992) (lf 1144013269855305780)) (node (lf 3959857203) (lf 1958097) (lf 8053653528) (lf 1144034160575987770))) (node (node (node (lf 9664798852) (lf 1144030862041186388) (lf 9664798852) (lf 9664798852)) (lf 13356277955) (lf 3547567) (lf 954848890963263516)) (node (node (lf 85772310036618) (lf 16845947046) (lf 85772310036618) (lf 85772310036618)) (lf 15101206673) (lf 10469212184) (lf 819754094939258932)) (node (lf 783720904639398026) (lf 1826911) (lf 139647305891946) (lf 100062672257078)) (node (lf 9002857884217955877012) (lf 2056439) (lf 119854821228568) (lf 918839884214009920))) (node (node (node (lf 6346382602072256233604) (lf 119854821310554) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 112163408068740) (lf 3522871) (lf 85769021325340)) (node (node (lf 990895282651873420) (lf 6272559594774731063308) (lf 990895282651873420) (lf 990895282651873420)) (lf 186922681647172) (lf 116558702215196) (lf 864790091347263540)) (node (lf 846771849111306380) (lf 1843297) (lf 94564711235608) (lf 1144014369366769718)) (node (lf 9076653869361651925142) (lf 8121147479) (lf 774704904525938716) (lf 1008911877701107776))) (node (node (node (lf 936845489248239752) (lf 137998105640972) (lf 936845489248239752) (lf 936845489248239752)) (lf 981897982089117834) (lf 3359063) (lf 94564711350316)) (node (node (lf 55528894341157) (lf 6493992585651732906004) (lf 55528894341157) (lf 55528894341157)) (lf 14967038151) (lf 98965375107124) (lf 954862084163272756)) (node (lf 11879702701) (lf 7181459499) (lf 100062269456408) (lf 7114129466)) (node (lf 12953559213) (lf 2056411) (lf 7084369465202851627036) (lf 117654858416200)))) (node (node (node (node (lf 873787397950750852) (lf 112158239916108) (lf 873787397950750852) (lf 873787397950750852)) (lf 4362592305) (lf 9445881521099734106334) (lf 85768618442780)) (node (node (lf 810733704834072708) (lf 138001461198910) (lf 810733704834072708) (lf 810733704834072708)) (lf 16040714443) (lf 3424633) (lf 1008900881242652716)) (node (lf 1450149) (lf 9224371956382669815962) (lf 112159515033676) (lf 981884780365168694)) (node (lf 12282388643) (lf 1712305) (lf 112157300195352) (lf 7114358842))) (node (node (node (lf 1663115) (lf 981902374564741206) (lf 1663115) (lf 1663115)) (lf 13624729795) (lf 3440925) (lf 963856089278496796)) (node (node (lf 1286173) (lf 1130514568956166192) (lf 1286173) (lf 1286173)) (lf 6107619411) (lf 98965375057944) (lf 864790088797077556)) (node (lf 1417261) (lf 69825364451415) (lf 85765799510040) (lf 9371864823832450269238)) (node (lf 105015777091763) (lf 2056419) (lf 1144037459110920216) (lf 954868680830386240))) (node (node (node (lf 1433745) (lf 1144034160576118874) (lf 1433745) (lf 1433745)) (lf 13826056386) (lf 3522875) (lf 85769960898588)) (node (node (lf 6509797401) (lf 6272586616372495335436) (lf 6509797401) (lf 6509797401)) (lf 14295916741) (lf 85771235967004) (lf 918833285130944564)) (node (lf 12819243183) (lf 1153045214564942032) (lf 98959939239960) (lf 1144014369366818870)) (node (lf 106115288719541) (lf 8523800631) (lf 810733698726395932) (lf 105561170149440))) (node (node (node (lf 14161191059) (lf 16845684872) (lf 14161191059) (lf 14161191059)) (lf 114912724082829) (lf 3440987) (lf 864785693569187884)) (node (node (lf 11611185285) (lf 855785094202769428) (lf 11611185285) (lf 11611185285)) (lf 16577650839) (lf 98965375500340) (lf 963869283418030132)) (node (lf 12953460909) (lf 876645) (lf 123151745237016) (lf 112156897542202)) (node (lf 12684992669) (lf 2105589) (lf 9371765730346996776988) (lf 123152416637000)))) (node (node (node (node (lf 13221568645) (lf 963886876543598676) (lf 13221568645) (lf 13221568645)) (lf 141300197744825) (lf 2105599) (lf 918820092602056732)) (node (node (lf 954862087519248516) (lf 137999850618906) (lf 954862087519248516) (lf 954862087519248516)) (lf 53331750395977) (lf 3539321) (lf 94566053871660)) (node (lf 12416589961) (lf 14832853149) (lf 117657073287254) (lf 100063611666486)) (node (lf 169328347856932) (lf 811091) (lf 116554944118808) (lf 8053899322))) (node (node (node (lf 112709673787525) (lf 117655798054998) (lf 112709673787525) (lf 112709673787525)) (lf 8338874188302428700867) (lf 3375413) (lf 981870488727535644)) (node (node (lf 1279038238836817932) (lf 12349259912) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14295916691) (lf 15033171992) (lf 98963160514612)) (node (lf 3020251173) (lf 140202833862871) (lf 85768752300056) (lf 963870382661222454)) (node (lf 105015777091735) (lf 1859763) (lf 7114375192) (lf 963875880085143616))) (node (node (node (lf 1695919) (lf 8053899364) (lf 1695919) (lf 1695919)) (lf 58829979623499) (lf 3522881) (lf 7822230229749414133804)) (node (node (lf 12013838499) (lf 828755799320117260) (lf 12013838499) (lf 12013838499)) (lf 14295802005) (lf 94567328596012) (lf 7896125296833490157620)) (node (lf 16040452267) (lf 15235301538) (lf 954862082686615576) (lf 954868679756480570)) (node (lf 105565532897460) (lf 17114783959) (lf 7822230220953321111580) (lf 1144019866924957760))) (node (node (node (lf 12013756563) (lf 138001461084222) (lf 12013756563) (lf 12013756563)) (lf 121509793800333) (lf 3490145) (lf 7896125292435443646508)) (node (node (lf 12282355879) (lf 104465953898558) (lf 12282355879) (lf 12282355879)) (lf 1753300) (lf 100064887128118) (lf 1008905279289163828)) (node (lf 12953460909) (lf 827437) (lf 954868679756480536) (lf 116555346772026)) (node (lf 69823350956091) (lf 2007229) (lf 981870486714007580) (lf 8053882952))))) (node (node (node (node (node (lf 1597573) (lf 963882477154910284) (lf 1597573) (lf 1597573)) (lf 140200686117039) (lf 1720444884563640414) (lf 7527136358968959959068)) (node (node (lf 46732801155093) (lf 138003608567902) (lf 46732801155093) (lf 46732801155093)) (lf 990906280989720716) (lf 3482023) (lf 9371864818334892130348)) (node (node (lf 12416589991) (lf 13289062566) (lf 12416589991) (lf 12416589991)) (lf 1558297154224275530) (lf 9329000506) (lf 98963160875060)) (node (lf 12953460881) (lf 17114718415) (lf 1144019866924613656) (lf 119853479051322))) (node (node (node (lf 13221666949) (lf 116555078467668) (lf 13221666949) (lf 13221666949)) (lf 1153027620231151792) (lf 17248821441) (lf 954848889621086236)) (node (node (lf 1269787) (lf 1130496975964553252) (lf 1269787) (lf 1269787)) (lf 15101206733) (lf 3408255) (lf 7527091336166825705524)) (node (lf 1400875) (lf 14832803997) (lf 9329115236) (lf 864791191127326774)) (node (lf 9002857885867424759972) (lf 2056437) (lf 117654858416152) (lf 105560230395968))) (node (node (node (lf 112710479093893) (lf 1008926170144309338) (lf 112710479093893) (lf 112710479093893)) (lf 117111747289283) (lf 3359031) (lf 1008892086491807772)) (node (node (lf 846763051944411276) (lf 13289062536) (lf 846763051944411276) (lf 846763051944411276)) (lf 14698569875) (lf 810733704162213916) (lf 8043645206227906461748)) (node (lf 846773498580123812) (lf 140202699579599) (lf 918828887084204056) (lf 100062404050998)) (node (lf 135802505322647) (lf 2023543) (lf 7527046286976412385308) (lf 9371927879724791709760))) (node (node (node (lf 11879456905) (lf 8053932134) (lf 11879456905) (lf 11879456905)) (lf 927853687049044106) (lf 3424597) (lf 819749697295401004)) (node (node (lf 12013887651) (lf 828747003763834900) (lf 12013887651) (lf 12013887651)) (lf 188024407908434) (lf 11543593004) (lf 9371864822732938641460)) (node (lf 1450033) (lf 1612353545167495266) (lf 98963160465432) (lf 105561169854522)) (node (lf 1414164371814563866) (lf 25233924214) (lf 810733701947621404) (lf 116554944118856)))) (node (node (node (node (lf 1335443) (lf 1008918474770874444) (lf 1335443) (lf 1335443)) (lf 139650863194286) (lf 140204310388927) (lf 864776897476165660)) (node (node (lf 117108525670533) (lf 16845684886) (lf 117108525670533) (lf 117108525670533)) (lf 16040730831) (lf 3506547) (lf 963864885371519020)) (node (node (lf 1515687) (lf 909828291207708714) (lf 1515687) (lf 1515687)) (lf 9224371956933029675162) (lf 868424) (lf 864791188308705334)) (node (lf 3959873587) (lf 1958065) (lf 981896874993221656) (lf 123152013983802))) (node (node (node (lf 1155211) (lf 116556286476372) (lf 1155211) (lf 1155211)) (lf 13624713411) (lf 3383707) (lf 9371900838335818137628)) (node (node (lf 119857237680266) (lf 138002266636362) (lf 119857237680266) (lf 119857237680266)) (lf 1728595) (lf 85771235328024) (lf 819754095073476660)) (node (lf 95669055742090) (lf 53332690034775) (lf 139647305891960) (lf 8043699250522946633782)) (node (lf 1396180759832092722) (lf 2023651) (lf 123152013983768) (lf 918839885153534016))) (node (node (node (lf 7526974222789667537028) (lf 1144034160576069722) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 116561454579844) (lf 3359035) (lf 85769960849436)) (node (node (lf 8117414155484147122316) (lf 828743704692031500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 186922681647124) (lf 954848892238331932) (lf 864790091615698996)) (node (lf 846773498580074636) (lf 6510338129) (lf 94565113888792) (lf 100062672502838)) (node (lf 9076626847213796245654) (lf 8121147447) (lf 774704904928591900) (lf 9371954901322555981888))) (node (node (node (lf 10134659219) (lf 16442900616) (lf 10134659219) (lf 10134659219)) (lf 1679437) (lf 3490135) (lf 94565114003500)) (node (node (lf 11611185315) (lf 6494019607249497178132) (lf 11611185315) (lf 11611185315)) (lf 16577716439) (lf 954862086377865268) (lf 954862085102796852)) (node (lf 12953460911) (lf 7181262891) (lf 100062672109592) (lf 954875276826345530)) (node (lf 12953559197) (lf 2105595) (lf 819740898920677404) (lf 119853479051336)))) (node (node (node (node (lf 9463472261) (lf 1144026463994675276) (lf 9463472261) (lf 9463472261)) (lf 175926223028272) (lf 9445881521099734106302) (lf 85769021095964)) (node (node (lf 954848892909928580) (lf 16845947030) (lf 954848892909928580) (lf 954848892909928580)) (lf 16040714439) (lf 3449251) (lf 1008900881645305900)) (node (lf 12416491657) (lf 15101305051) (lf 116557561544788) (lf 100062269489206)) (node (lf 12282388627) (lf 140753461969072) (lf 112158239719448) (lf 8053882938))) (node (node (node (lf 1155085) (lf 1008923970986836054) (lf 1155085) (lf 1155085)) (lf 15235342531) (lf 3490077) (lf 981870487385358364)) (node (node (lf 1946378261) (lf 138001461477438) (lf 1946378261) (lf 1946378261)) (lf 14430150867) (lf 9328607256) (lf 918833285130829876)) (node (lf 26941055131685) (lf 123710025195735) (lf 864776894657298456) (lf 954863183272247350)) (node (lf 101717107957927) (lf 2056403) (lf 7114358808) (lf 954868681233039424))) (node (node (node (lf 1695889) (lf 123152416669792) (lf 1695889) (lf 1695889)) (lf 14362927298) (lf 3350935) (lf 1144000075715657756)) (node (node (lf 6510092317) (lf 828747003226963980) (lf 6510092317) (lf 6510092317)) (lf 117112149942421) (lf 85771236081692) (lf 954862082686779444)) (node (lf 16040468655) (lf 6913040483) (lf 864790088797028376) (lf 1144014369366933558)) (node (lf 12416639157) (lf 7986798679) (lf 7084360458003596869660) (lf 1144019866924908608))) (node (node (node (lf 10403111059) (lf 138000118906922) (lf 10403111059) (lf 10403111059)) (lf 112713566560397) (lf 3318163) (lf 94564711465004)) (node (node (lf 12148056197) (lf 882806691967041556) (lf 12148056197) (lf 12148056197)) (lf 9076798001593970114710) (lf 98965375615028) (lf 981883681524891700)) (node (lf 11879686289) (lf 876621) (lf 6711361560) (lf 112157300195386)) (node (lf 864795044384964764) (lf 2105565) (lf 864776894657544220) (lf 123153356161096)))) (node (node (node (node (lf 10000375941) (lf 981901273845153876) (lf 10000375941) (lf 10000375941)) (lf 141300197744817) (lf 17249067233) (lf 918820093004709916)) (node (node (lf 118209782145171) (lf 1130496975293464602) (lf 118209782145171) (lf 118209782145171)) (lf 184724396580940) (lf 3219847) (lf 1144008871808630828)) (node (lf 1515697) (lf 15101305045) (lf 119856096395354) (lf 1144014369366425654)) (node (lf 169328347856916) (lf 811059) (lf 116555078336536) (lf 8053932090))) (node (node (node (lf 95118293082253) (lf 1144031961552814166) (lf 95118293082253) (lf 95118293082253)) (lf 1613893) (lf 3391797) (lf 9371927859933582409756)) (node (node (lf 86322065875085) (lf 13288784008) (lf 86322065875085) (lf 86322065875085)) (lf 14698602707) (lf 819224) (lf 98964100038708)) (node (lf 3020251149) (lf 140202833862863) (lf 85769020735512) (lf 981884781036519478)) (node (lf 101717107859607) (lf 1728691) (lf 8053932056) (lf 963875880487796800))) (node (node (node (lf 113261375783050) (lf 139646433280100) (lf 113261375783050) (lf 113261375783050)) (lf 113813212455107) (lf 3547567) (lf 810742497637990444)) (node (node (lf 15235063971) (lf 101165137297428) (lf 15235063971) (lf 15235063971)) (lf 9003002017000365523092) (lf 918828891312324652) (lf 8043699249423435006004)) (node (lf 12819226791) (lf 6778806309) (lf 981883680853491736) (lf 981890277923356730)) (node (lf 34638576115755) (lf 17114783927) (lf 8043591149838238384156) (lf 1144019866925072448))) (node (node (node (lf 14161240211) (lf 16443293832) (lf 14161240211) (lf 14161240211)) (lf 990906280989769924) (lf 3514795) (lf 8043699245025388494892)) (node (node (lf 100067236438178) (lf 101166211170340) (lf 100067236438178) (lf 100067236438178)) (lf 1835222) (lf 100064887242806) (lf 1008905279691817012)) (node (lf 11879686289) (lf 630829) (lf 981890277923356696) (lf 1144030862041055290)) (node (lf 69823350956087) (lf 1810621) (lf 1008892084880883740) (lf 139646433263688))))))
set_option maxRecDepth 524288 in
private def p16704 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfac39187c704021d7a3a1c38b04b11c561f683eb0e8607f438a48a58066261a44fc0db0295050e03781bc825f00bc0a1812e82b300cc0ac489d815216a2230c155041d115e0fe821688a31284228443188c2115c218415981c2056409948958ea6159c37680850bcd1d4e3a98083010e18aa3a9c5a1011214fa393c003002e034405846a3856610aa239c4a7094211ca24ac49709291196250846482df06340cf40b381661d4c0b78727093e225424f83f307de227444f893907e60ee41d681d3039a03f44c4810103b2051c351489d92720fcc1dc83ad04261a8c29681d3039a03f44c488a68e4f05bc452889d12f214b610987270a5a24aa4bcc3ef07e61d4c0b788a5113a227e1138972913b227c07e889c8d470fac33786a303fa19d244fc16f0ea602cc44e88a512720fcc1f583ef1312227c4bc866f0d4607f433a81d9044525e61f98978913f22941f9889f12f3051c08088a292e71c9c3b2489f87d6227c337493987e600cc017814b09d105be3a9816e914f04040a34753830602cc3a9889b933a26423a9c179113622943a983eb0d4607f40c18674913f1a8c10086668e4f0fac39381fb04021f72393c3eb0eaa07f4393489b823e127c3a983b9075a0fac0e6889b02ea1a8c44f866691370ee41d681cd0ea60fac44d87270fba227e10088b691370ee41d681cd0ea60fac45b81fd03f61d523a9c1790cdd14b60ff871a889f25940ce41df854e0e5a059c0b30a0905be4ce897e81670fac059899d12f104d61e98333081502ce05989a2823b06340ce40b3826a0fac08e80b3031e08040fd852d0fba05bc0ef889e82df0fac29681f9026a0ee44d289390e1605bc09883a7801e25ca0b7c3eb134e229a059c11d03f202cc22784a5092204d41f983b9075a0fbc3a981fd074e26ac018849f039a1c9c111816f025e22c23a9c11d03f2267c24f89aa874f0fac1d381d90fba25843ed43a787d61d544b0875281670ee41d6889b03f204740f4818f031a26ac24f899f03fa26bc05981011342074c39340b3893e00c41f983a707da0ee41d681cd0d6206a403880b2935f0ee41d689af134224e40e686b0935f0fcc1d383b90d9e1c9c0eb81a6935704d444f803303bf04c4070889c823b077c451811d10e5269e076886283bf07e41f581df040207ec3ee89ab134d26b60c1822693570fcc1f7811f044d269e1f983ef044926961f983ef134a03ac1f581db10d61c2c0ce88a1888a117c24e891683bf127c0ef81f907720eb44cf81fd114203ac4d3810103a61c9c4d08753033a26a61e48438934f127c1f983b9075a0fbc4d348a1893e0fcc1dc83ad07de22844d3c1cd0e4e26960c1822291430ee445081d712721c9a450c49f133e22843588753079210ec076874891430ee41d688a0933f0ee41d683eb0eaa0734450c10f03a5226e4cf89a2823b047408b88a1026e226a4d1c8a5093e22524d0c1d903b61ac24cfc99d07d625e60dd8979041d26760b1815504b125e60c189789253063c10081e4915b24a443941bb8376059c12c816307d622b414b838a93370a3c02f41bb82ce06ea4c5c061131526660388972837b06f40504997831a06744cac0e503c9264e252844e93230fac107498f83b2084221dc19d087325941f24169887210ec0b44969831a0a2e4b483e484b306ec44781bb07de0e5c456828b04b1263600b898c84eb09d41cb498d80c200b24c5c02f002e013213ac28904e90966179825884eb00bc1f6827492f306ec455449f806225e221dc49f087506ee0af83f307de0fac0dd498981c204ca0ddc211041e06ec115497f87e60fbc1f5821112fe083a4c3c0db026525d61f983ef07d625d24c2c3ed015f00c4057498380de02824c0c183045525fe0ec822a92fb00cc4be427584ea09a2499c035126525e61f6897892fb056c097497b806225e603b80b292ef0154108497580aa019c115820e92e70fb44b5c0310165247e1e4891e889b0fac0b1820e885b10b42264955833e03964aa844e81c7038c07283c0928707bc194894288570b3c23483e70856126a251c3c912d610be21784a292e30104143496f87960f8a4b6c469031a10ac221819e92d70f24205494b9296113a4b4c19f12cb124c21fc4a1087d116e1e2896488531254214845b042d10be217849107cd259e15882ce85c70f5c1714965832206a24b1c3a1033d25861e483e692bf03642a6495d81ba00524adc467059d25661ea840a888f1294223447986a21194250847892af0ad41844955894a10f24a9c18b033d254618d8400891b12341d1494f85560e5a233c49708cd25362318471894a11c24a5c4a50921112e214844b03612526231846d894a11b24a3c945078110d621a8441892e11020b9c18702e6017a4a2c00f00220d724a1c041019925061ed82e4927f07bc200412d82b204b223dc351092a125c23d493d85620b3249dc035052208d41364939878a076c0f581a6926f0fac210893583da100206ec0dd01be0f02129c29104a524ce149826c92630a6402f492f86420a0a496c321050d24ae1f587a09253220c1828886845b08b412a492780d200b2492c32903ea10021dbc3b7075207bc491c32908011206250848092430c84200491f87ca102448ec491123712942514919879a0f9a48bc3cf07cd245615d82bd0029244e0c781fb03c503fe070815901fd) (q (ReplayFast.packedGroup 6 0x78227bc8d5017223540178033016e2332277c52109a9135e19180cc89870de428a44bb85660b3a25ac03500620c6447144af895e130c25a80890975130e042808309dd12be25784c7010e133a0d8c3db036104be28484ff09ee278426b80a90a46130c18c851913ae063c01a80310112067c21e844312360e8c4b3851d139a0afc297812f04022742261c50909ee278426b80a90a4613fc01a8031139607840d4851d065a0abc15c8519098625261ed808505ca252416749e183de076c24f49df8566021c4eec2cf13b7067c4ecc41708d5127e0178009000200c424f44f7805e0024000803109ee135c0f781db093f127c06349d5805e00cc0a548e3857206a227bc9d513b202d40178009000200cc01881db0986025427b80831192238409d88e293b302d40178009000200cc018811303b6130c04a84f701062324472813911c52756275802f0066275427581ed005e00cc089814a93af076c27b49d582ea05224e9c42104512746196895891a307b446848d5805e00cc01888d50176238a4e7c3ff11a300bc01988d08a4302a429049cd806a00c446cc2bf068604ba468c175029512a646888d88897112c254442d836210b424e49a1878a26824e5c0350062272615f81a8938f002405049b583da26d2474c3ff0455236647480bb11b1234605b80b911a1271607380e90781270e133826d063626ba239c35706b61d22184c4730611270611b8254937f00cc0ad805e937b107c12949bb82f607b4021814a93570a444d54153832207cc0a949b982b6082a4dbc329009603424dac175045526ce18f840093630f2435149af857e088204ec0710159026604e8003013126ae11a825484a3012c0a7424b8496001c12849a7857205824d2c3e105ed268e0c18108934307ac200499f832206aa4c8c453088205ba4c4c32d0441256e211840088cf119c229447592b611d24c0c425130125e6212840092e70e6c1f34931859e020406848b98572069a45ac3b1034d22ce0b68978915f0e241c3805f115b0ab41aa48ab8712017a44cc0910359225e04480bc912706340f4422382ea088a448c453092a0f9a445c28d055a017a444c2b30615221e0ad8210910b0ffc13f4883863606a243bc26904da08bc49647c7864603423c2c07701410d061a082bf034d1c9e03b80ac8a5b01f405640af85d6069a03fc0ad015e01fc0d3450b86ba0f02282c327080112960f9815089430c8413f449f81360c9c0664497867e107c247c38704a512360c8815089130f7420f833d0451121e21082de890b0c94200448383ea053223fc1d1049d11f60e381c3078111de0b1893088df06340f14393872610020a2c1450801087610e840088d3003c07c43138626082a22fc0dd01f11176188843c88ab104c10743a7841a082c1ee831382c6094a119c3a7062507461198231078105a620f83dd067a094a095c13702d204aa0e4c1c907660742222c019005910de24b848c8837117c22e441988be115220bc45f0889105623f847c874f11fc23743a388fe11a21c7c47f086d0dce243848286231294188431588ee1212189c48f07450c4624483a2861f056c099430d8a5a25ca096c03302590146017805083570f140d541ad878a06b2133c03504cd09ae01a826a826700cc0994131806604c2182c3eb08350b7e1f5841684a70fac20a422987d61062110c3ed061d07861f6831083530fb418941a787da0c32027c02f009d0136017804c82c30f0c16f4153878a06a20a8c3c5034d02b601880ac816300c4058412f87da0c52090c23504a503263a986bc818f03241ff80c6821308a41fc8220802f04bc45c812f116e005c084812f07de0fcc1118151093e224c10a812082a3054400b412f825e005a086c883021a22ba097c123025d054624f888e825f127c438412182b2142c44b81611121042600b810900ce00b400c803107e60fc41f687268213029c059803111060e3c444837310ee05441d38132802f048400b8873021a228a00bc017024221f408688b6802f0fbc1f98109044e04840ac812f002e220a097c12102120fbc1f982270222056443c830511321282084c1210f8e04843c2812f024204240ac888910ee0dcc0f08504825f04840a983eb025e21b614c838a825f048409787c7821221f2097c121025e1e160848882825f04843c28109025d1e160908159072204243c24161852e05823c2c87703c21e12090c1211146048c439478d803a249a090c121099722dc091887c82430fbc1f98121044e22ac265898d10e9132e1f983f1019a085444580b909951c8e14683968943222443b837303c21f1a00bc4a100c2005c0168882894322cc45a83f309410c161f6887710f222b40f08722825f0fcc1f88889115a221c3c68877025e0334182886c8f0b0fbc1f8835507da22b444387851109048609088748f0b0d3c3c2489985320582448c89906e622424c3c17100bd1c8e10a875e8e2b1c54391478d87da0fac0f084050f190c1605c830484d300d4134497f85e6028a4bcc17f00bd24e60b1838a914f0714108488d87da09b601a826c8f8f08543b2416187d605841c5412f82a204ba250c88d029604e4250466980660574099801307da0a54136463f82ba0e2a182c3ed07d61014182863e894308540f086688917128424583a28e2b0fb41f5871503f607fc3c6472387da) (ReplayFast.packedGroup 6 0x1d461e483cf07961d42542c2b7144d24ee49d80a105ed2a0e0fc82289447288c1424a41845e099a342c68514812a06117826a94ff0f241e7875494fb199c24f854e94f70df433a417182e2049253cc325008e09241434a77853a0d4221ac18b010610d405e4a7586b6297a539c3770e6129c6014802502c110a621483e494df0e040b3839694db11ec4b04835856220d24b8c32912e129ae1bd880a94c70a245314a6983162332533c3771011299604384da94c70a9c1344a61810a15aa52fc3e709320dcc1b24a5786ea295a52eca5d14be0df44144a5f86f2297634483750d15296632a83790ba1294e529837514b1294e529864c94b70df4350444f889e245a52cc37d0b9d295e1bc867294ab0dd4529c3790b9929460c1812c949f0a9c1aa4a4d948e292e3308a4986fa1c024c3c185130d291e1ba83790cbd291614d881387020e5a076c0ed09ef062c0ce4239847213da342c37706f21a12340c68110260df4341c37b0d05204e34d837f1025290e1d8822094831a841bf88188d030ddc1ba83790d010086010804e947f0ddc1ba8804947b059c0a349e58112136e26d89e4946b28d44304a339466193240ac37706ea205211dc23b06b9253604484db129928ee1448295072d28e6144826692c71b8c1bb870085a3258c1684a3786f61eb251ac37b103128ce1bd861e94630ddc3d54a2d945a1b96380837b0dc90a4611a829104cd28be1ba83770c3928b61bb83750dc528ae1ba8858889f062c2274a2982c60e5a513c3eb07ba0f02512c0d701a616ba4f9c1ed13e525364a683e692cb25941f449ef93de1832511c26d05460a1a29fc0d70a7d02ce05480b29443029c449409b8022001c04d4931809607d449883e89437286c4174a1f8792287604386a294370dd44154a1986ea213250bc179029d10261ea81ff0811285604080a7019d24c6194849308ca24c2504c2a708462822509c8b3072d2846210825281cb03942374a0f83fa25844a5846e935326a40b7445d831611744a949e587ce124c21f846513c9283627c826c941702240438542941305e41cb494d9192124a444c2b3111225341664a0790b60cc44294a0586ea1c92501c3750f691f261ba87c894030e9420049ff85460a54096442b856210aa4fec17b029d27ee44980e5023927e61ad831093ef07f43cb49f5848624f24f9c175029d10ae1e6842a93e305f40964891879222424cbc1fd132d27be06a858093db0dd43db453381b214ca4f5c0550266003c05649e982ee053a412c82306ea20924f3c6fd06ea1bfa4f2c963059d278e38183750e1113b619184ec93c301a422244e187861382450c3291141277621289b493a710844e949d784d2099c15c822f02c110d621a819e93a7081427f448787ba121a4e8c29908260d2a4e6c343135d21a620f822887af0f5c1e683d310d1095e1f0825693971b643f380890c29271e15c8220880f0f24203412d884a0e5a070c0e1025906f603b81bc936f0c8c0fa895a9293008c0264935803a00b2491c32901a1243e1928160885f0acc1664407885e101a47cc0f902490e4e18d828284f709ec1c948e78602239617f88e3864a0adc0b04039828200e2470c42306a92356094891288730f3c21c895291a70b7412748cd87c60c442484517878a145a464c43f034522ee23d83e8914f0f2420348a180960a1a297c11f072d14ae21f819c896312c41f44523810e0b4a290c41b0955146e0fa89b68a2f07cc4914515863a1002119c3d704660b8a284c08712cd140618e80d0852f0a5c12a448f883a123a0afc15f114d13fe1ef82de89f30b0427bc23b078113be0398005032602521a0c31b04c20d02276c1f5019a1f1c275c07112d513a614a823b04cd139627284e90a76021c31344e9810602242ce44e58ac6178c04286e889c30adc26fc3e107811376213893489b70e641cd89dc89b30c8c1aa44d787be08144e944d5857e069c4d582f6896f07d4025814a825f04bc25b84dc825f04bc27583790a5513160a088dc898700d4018831d03c113061908508896b0ca4141436b86fe130a097c12f06f20df4292412f8012136c09784e1031e0f3c1b540b991ce02e4467436d862e13fa1b5c03500660f9c24984d709be12d424584e906d60db448744b5806a00c415782b311061392097c4db0012271c09784b509ca00c426084c5015223e2260c02f006207bc06780810122245c26c84b1892610fc0b7412f864a044e26b84de801304bc00484d511a2136c0ed811303b61364258818f0982131226bc37709d1135600488d109b9127e0c58083033d00260978009093e13e2264c1ef005e00c426b44b786f2141a24fc1db096e13b40c5849f0992130604188a1033d127e276818b096e00bc01881ef122e124c21f819f0102021c06783270a0100264f08008822707bc24f4009938e0024089812909a9044e0298001006600b445d4009801200040ed8095138e00bc01884f70226076c28a80090002025427b812909de00d401889cb0352078425a851b055e0cb428b84fd12921302277c0090002025427b812909dd14560048001012a13dc09489c70a2a0024000809509ee00bc0188113822602ec4694113805e00c446481390276239408988e08a3b080448f451589de0c6c1bf85148a33124c21f811c8a1300d401782a7050513fe01a80310676))) (q (q (ReplayFast.packedGroup 6 0x10ea36ac4210449026e013809b049d167e002800f012d091636c86d5048a1b5a29ec53d0b3e021404485648b3f167c04186ea88ff008c23f4313862608a24d9c0cd003e032a428c37b06ee218a423c1ed15dd20ce04e89c8903f0f7420e82de8eaf07fc3ab480b884624823c4c4231365147e1bd8375101503d607a8a168737092448742cf87960f241678850873307c4079848c84db0a1c141822f04d90b3e1e5884707960f34419833d0f1212240fc82f9103e147c1cd83c7073222bc31c83e90926114423281e5016e0b3a571c011000e0252570c085010e177a530c7530acd27de044896d05a5266e1f6831b13230f14571489983e62262479c3750f2110b6100818f0859233e032804c919707bc11342f5884a2b820dcc0a301420bac17a81b880d701ac0ab899a80f701e403d410f9196043c467482193222be2391c1f5007e0342247c41d00be22ac391848e8dcf0dec37345478a8e15341bf85928d0f0df4343454786fa0dec2a344a9904212a246bc179166920861be84e48173235c05c465d93ee1f522e4c7b503fa1dea2e2c1ff1041152648b874c8a8b1ee430880890da114c623a85a4895312a429885c9010e1712298c083010a1972254c5490a6202242a242158952085446b88f2941704ec0a6477f845e093a29ec53d0c52021c2f24475941629842f54307856611d4183473b8e761dfc0fd87ba8a4b0dec1bb8524968f0acc04282ce9297245c4a58912968b00bc0188327162d2d0e1918ade890700bc019848282770004005813a91db10944d0413b82f203e209cc13b027223b202cc059025e082a5a0c12909892cfe0f68222801307640044b3d93262be259dc01300220662441c011058a02b44414b3984c20ce40d34b37829a018c0274b3583e203cc0a34b3387860bf2295c4810a560e7c1b14b3186c60e7c0ce459786f6165a597c3750c2d0d1e1a3848e965b18b404385e8965704a40f44a3d83f6244c10b812714792ca601f814e8a0b0f0c0fa8504964f10840f6820504452c9604e888295df0f0c1f68aee914f0cc445340b1862e0c8c0584b2387fe052a590cabd045e005a58fc201031e078a03ac07100ea088258ec32702c112360eb848c89430a9c25048d78176235a0aec15d02652c6e2108ad904510e861d082e691af02dc46b4b1980e6025258bc1ef019929061398a4090e726144394a41851229023e7c0ad0b6b000c2da4649831e07922dac011049901de03b80a28b0f000c01645438a861f3c2c380d50c25150e2a1864901a616d22a1c0d901ae150a58ac22f150d2c4e0f68175028d2c464c68124961f0c5c19d8220961b0c644e6466b95ba19aa0f5c02901f1054e048815283ab07ac0ea4b0b870227c2584c641160f0dd432241d583aa1232582c1ed02fa10941134a3580522b0a40ac8151469271e18c89c696071084580c1ef07861412225c41d045104d61e9844b02692bfe0fd8af895fb02244a94afb831628a257cc18d03c92bde053892895eb07bc0564af381120b4a578c3bd075e073a188c18d06212bbe18c840089ff107427f4aed824e051a575c04f029d298e531887695d327140994ab180962ac20edc1eb03b52b9e21384d890f30c5c43c406f80de028a0b5c17b02d6017a572c66715af0df43a449db883e0c5c56b45098a1206344ed439187220c12571c1f108012b860b9839695bf107c1f5840095bb0634514c083051522ae1c388aa82ab05545144adb84c2069a56cc20700bd2b5e19d835493fb00fc4fe4ad5805e00d41424ad3806200d40d44ad183de2602083c10703a507361de83af03992b3e0e781cd01fa083a420c1ef0f8d208641087de847b0b0411e43d787ae2102566c38b072d2b2e0a6814f02da04ca43cc337135d06ee0dd887895932ad400b490d826e085a480c13708dd131648684c512012b0e01a8ac2958b0fb45624ac783fa0792562ca9709bf0afc26f4ac3845e0052560c42502fa051c55fc30f044d198e35f8662957b223400b48358146073a181c45109160c0c0f248218f4607ec3ab481d903a20d44104ab5947609a2216c3c9085a25820ffc1ff15692aee0e7807b80f60f0255cc055041d1afe35f81290e112a5e0ca8ab8837306e41e0438b80aa015c1c542e3952e0b8a55cc19700292ade2268016956b1d9c10087288f3b1e7c1c1879c95670f8416181970781256e191895a896b012c25a471d83fa078a0ffc1ff03fa1c72039c07300ea0f02558c3290509039608e81fd01c92abe28c896089db017c01f84ec90830f2c4204aad807e052a555c1f5007e05ec0a54aa9858a099a12fc92f10ee097c4994431866a10c20edc1db130129a61ac8a6882a303c40a84aa783fe085a218c2b505c90a7e218829e954b0cfc18248af883e0c8c4578252903b0acc15a881c95470aa4150805e95170dec36f493b951624ea343c37b0d0d2a862128173045503de123816081e303c407b8014953f0de43e94a9d8d3a0de44304a9b86fa0dd43504a69879e29a254cc37d06ea1a4a54bc46d09210c261e982b5066a0c242054047808e248a54ac18b010e067a549c18b07b610da548c0a701952a3e121842e93b7021c4ed4a8d80ba0574243c421090e0d241824a8b852609a223cc81904820a7423c842e9513008c0674941856a0cbc4a04a878526099a4fcc463079627e223dc47b07cd) (ReplayFast.packedGroup 6 0x206a0e7c89110a5066637e85e301ae1b2a085c10b057e07d41ff89af0e4e26944d581a6821707b41fc8199021607d40f881ed039e07fc14882ef03f607f42fa873b0112136c3ab42ef83da07c40fa820d07fe0bc40ee88fc852307fc0f681f103ea042c0e7820d05de1acc0fe85d30d5202640ee82910aa50bbe0ff81ed03e207d408581cf05de0d442f5839381a615aa177c1ff03da07c40fa810b039e07ec10680990ad217a417786ee83ff07b40f881ff0da207c40f681ff0d4a1b4c0fa810b039e0d461ea820107fe128c1f3832d092626bc2288af685df0774148c08511e907fe0f681f103ea042c0e782bf07fe0a440f681f103ea042c0e783410fbe07fc177434182160cdc18043138f921f2a177c1ed021607d40f885450e5206341ff89af014e25543244291852217b44f2872085230f3c1f3896909261244309845112360804494854312b1073e1ff82f1039e1da438783d50d6a17dc0c5857114521d9a139c0d901a617fa0e7c1dd039d08ee0bb84da839f073c2ea822f81a615520e7c09911be05de0bb85fb010e14d20bbc089010615ca085c22f068207d41ff82bf07fa05dc0858343161a233439389c11349042e1ff81f5045e05dc1f082bf03da08ec08581a90e020bc40e7423b87fe07d4117817704c60afc1fe83f304761c04007835d156508ee11d822f057e05e4487834107f209dc1398397023218fc0a4423b845e07d41ff826311a60bc417c817703e207b41f9823b06ea1c2444189650102067c0c486d709c108ee11782bf03ea0ffc040817707c2098c56981f107fa0ac426a86d7065a137c56281890092067c1438443082e0a6c20a849d06a20fa442d417783e207b40ee81ed07f2066411782bf03ea0ffc0bb8b250352243c39388bd131a1e341c9419986860f741894177845e07d41ff82f1057e0fe40cc890f073609cc45e802d02ee2b320ccc1f507fe06644d780750159066615f81f503e20ff41f982ef0dae01cc1e084ef0331073e03e8ace82170ffc0fa83f307fa098c0e783e1057e2b4c11d810b032e0e6c00a410b87fa0ffc0fa82bf07c2098c56983f311a616c414880150a7e012408581790249042e0858159029108ee1fe83f304760f02148c3fd07e609be4a28ab2839f0f8415f819501c60bc40e7422f857e07d41ff826f010205843d783ff057e09bc040816103ea08bc54382bf01020584117824d000602b44d7426f84de0bb414886b084df0ffc0f681f103ea09bc42482f90c421b0c32282f1057e26943ad816110662b8c543475b87fe07d415f875b0f5f16d4380475b87fe07b40f881f504de0bc442482f90c421b0c32282bf162a2692361c7b10d8626a43ad46458c8a176c06b86e08c8b19143b980d70bf119160c689a905160f3c39a46218c421ebc06b880e8b630ffc4f0898d050d13d627a87cb0c8a034c2d8498981d6265a274c4e9034d25760fe84a2919b0afc4e6852d144d1c2e17884d484df09bc0fa81f106ee0dec38542f185e21c9c4d748b9917220b2441c8830df922e64f286508e171934158886113ca20a2137c1f503e207b41ff826e8a87029c4c4426f84de0be4385854310930afc1a18b0d07ba1ac4393829105ed1c2e17c837b0e120f24423870b065a26bc053884911071b2c06c856290930dec4b0849308a22124429860101aa15da429c1fd15f121261bd89ee908f1e3c32086fd15ba16ba385c37b0946258424d84150e1629dc0fe87a48e170dec3b58a770f1d1c263ea870790b203642dc43ab87660eac1dc83bf15d11c0605681a88dff08044ac46f99432214a1e8c84506ea21221b3c3d106cd098e13188828deb07bc4fe46ed884a211a07bc32501ed1b3e18b8b388d7b076459340df81be07aa358c31911710d1e1ee83468cc3065c55d45e7879a297a218c3d30861159e1038a8c89bf0fb426f43d787920f5a29fc02512b9087e011822f04ee093210dc21b043e100227ac4f501aa036430744f58a7e160a171c5b706fa153a158c2b10d9e0b8c52786fe866707ec59a42e583b21b52158c2e30dfe0ac42f380d50acd0ac621282e30dfe07bc172832d09ea1bd4199832f0e161be426b87070d621c041ab83d915de1c2437686bd0562063c46644f585ca109417186ff09ea1c2c19886f914921984423830089eb13d44d68a4a85cb292c27a82e50dea26b43848b4d169707e458249ad83de0f741a38b05040e2d2c56c42e5884a26b40fc8709169a0fac525850505ca1bb25a6c4a30e152d2e4fe88a5155526b60f7842513592d2606d815c85cb0ac41e683e7092211b417241358402063c09a4b35831e06c2290c3d303fa115c290840a95230c8456f46e581022a42171c2e30dc9293e06c85668f130f0c3c446e58dca24662118321149d0b8e1a9842305c60e5c0bc8a4a85c71c24196838105c6101c38542e386760cf437c86f50e0e0ad4384832d05c62462550c35706c929ee021825e92332584385833d12321bd2111c1ed084a088a50bc37514f50d9e1ad838306cd184e3dd80890c2501fe03f81e093930f7c41a409b85ba026a469c02711a514561f685148cf30dd433c498f82e6109446546eb85e201da22ac29902c6104c37589c908aa07bc018898f154127460c0822a88cf119c57c445582c611524e4cb17041d1bae18e832313a11b5e571835d128a001404a443b8796)) (q (ReplayFast.packedGroup 6 0x942215c115072d0bbe19d8b0f155207820bbc2ef02ee12f418d8575085615661a18572885705dc25e85750856155c20e899b0ab110ae0bb84bd0aea1074215899b099d15d625e80db0ab515a60f7831d0ad22b7a29ec37b0a7910ae3fe87eb139610aa2b9c3dd0e1515c645a82608ad70f7c457456986da0cec1d288ae8abf085c0938167096d155607589f28a2f1304153841d11660e5c53d88aa82ef156c17784bd0a2e036c2a981770abe1fba0bbc5550c3215a40bb86da8ad307b41f583c51016163406a87f68aab15542b48b2f06ea0d0406a87f48ad30acc0f6841d07d60c844d082e50ad205dc0e745698c2e176453485ee8aab18542aa855d8fe603542c445558ffa0acc20e83eb064226843fd86d913961fe40c689f90975145e28b82ef85de1f9a28bc55b0aaa154c25e855d0a2e156406dc41d07d624941d2817904a212dc06d8561826605740ad82de8a2f145c2ae455f86ea1fc228bc3eb083a145c1ba87f50c2e035c3d3455d8ffa1e943f9855d0db2279426d861501020ca40fa804b02da05e4067814b01d6029c09389fa8abb0fac20e851701ae18522aac5550ab7133c2abc37d0cf1155625e8321083a0fac4c885550aae15661ba82b10c2e27944004557854e107402584b502f228ec43b4555883a12f419083eb13221ff436c8a650b11154e3b583750ed915161f5851685cb081417245438096053229fc41d092e222c50944bd897a1f8c29ec3750fc914de1ba8800897b0dec1bb87fa84c30cec4de417f85fa0f744d7878509a905b6025825102da05fc19480cf097a0a8c25a82611596003c4b5407b80f6028a1dbc421076d14d60fc88ca8a67109c0f7822a8a630c644d3452d87ee0e5a19bc33709a907ee0fd890d122514660fa814684a307d4128450d804e2a22280cad90da9133e3fd83790ced0eae0ad83aa899b1dd41bf866c898f22ac56c881e897b00c402f4245848a1ba412086e287eb0fd41fe822a8417082c5088210861302a4184430784ba0c1a25cc91502c10b1e16382c5002912ce1568396895f03ec09240e181c225f40e544ad8a320f8a242c3c30909125648b891d081104e609c810e818f125406344a3818e034418e896a892b14044bd44758506252413f44678096288a231ca9b15390c2e0fa830a88830f7c19d886883330ad41978232821707d40cc830b02160664220846301a616ca231c0d7088306640f6842f8faa0dd43ed43a393b212ea1c9c12703cd09b61ff826c8617193c1ba865484e7021c2774199861606642588272859b27b43da427383da042c166876103ea09cc2ba42cd83ea07b416685f701aa15c2166c1f50216035c166430b8616042c0f881ed0726158406b855687270c2c08581f103da0e4c06986c887270354185c1f103ea042c2f081ed0a66175a0ccc1ed03e207d4085830b05620dd40cc436f86ee1b8a185c30b03ea07b41b78581010618321b7c1ed03ea0c2c1ba85830106183a185c30b01b20dbc0fa84ac86df035c185c10b097a07c40fa810b0106190c1e58b07108d0b362ff80d90a6908ee017814882ab0554107422f88ea14c431780830de1073e1ba82b082ef0224277410b821607d40f882f9061608bc0bb81cf059a08ec25642cd8c7a0f5431684ef0c0908ee166823b0bf50b361e483e7092610fc0b780870999073e2ef85e90bba17542ec83c912ba0f9c196849308ca10bc12089190bb505de117830b03e20be408581f502ee034c259417781a60b341ea808902ee073c054859a859b0b342d189a90ae50b3626d85ad0af612ec0c680a908c6264c563422f86160be408581f503e20ffc1fc84b9045e0b3404484db06de0f7419e822903f2034c2d6857b097602a4233436f81a6170a166c2cd03f2122406985a4859b034c2cd85a30ae602a457c845308821254251816e845f08bc069855c845f08bc23a8085095e0f7419e82530452157c2aa855902c607e4054839305660b3444484631326079c1b78a6087270904267855a845f08bc1c983dd067a08a40fc83a301a615a21d1c3a301a6157a1d1c4bb0152118c1d18993093625cc0f244b985f2042c0fa81f107fe0fe425c85df0bd617a42ee85d907ba0cf4129822902c6131c35183cb0bc9131e2ee84a3098e124c232842f0482176c267caa306a912e60f881f506160be408583ff07f212e431785fb0c5a133c1ee833d04a608a40c6816303f2143429683e70926127421f8451083606740f1821701d6049c0b3835502920a3c032805e8a5b0f2c29e450d92d20f2c31444b9869a12e431e85390bfa0b3c5708968897312e411d8604897313bc25c83d489df25b425d44b989b6021c25644a392de14f2185c2f9021607d40f881ed09460c2c30486110bae299429b430b85f20fe418584b913ca1ecc2be87bb0eba020c1ee833d04520634054816f03f22652185c2f90d8e1b4c36286b50aae0acc1ee833d045202a45a381f908c611c44c9830b03ce0dbc15844b985f20fe43e287b907aa1f7c3b384bb07ba0cf411480a908c607e459e44a383da07c40fa84a309721b1c36286d10aae02144d844b98a1a128c1e484b9010625a426d875c8947182c30486110bae287c29b43d587aa2cb404280830ddd0f562d18541011215a21a8c52d128e02b21a0c58906ea162a177c3750fd10a461ba85a082170d0408541ff86ea) (ReplayFast.packedGroup 6 0x186406c869486670f3c1f18493087e0ccc1ba86e912a60204272851b147d0cce07783cf07c6124c21f81dd06660d8c1ba839d080b178c0698562873b042c27b80eb01fd0d8e19980ef06c60dd408581dd079e0f8c249845102f203fc25b80eb024e113c48986ba86c70dd42fe80ef06660dd40ee810b01fe03ac22780d905f21bf2199c0ef02160f3c1f18493087e077407f80eb06ea1a8c36540ff82f203fa174c79506f61dda077c0ef05f90b9e3568a650ad90b8e1ba857683630f1430940ef85ce101417381b105d20b8c15884fd0c8a0f8c249843f09022b94239874906f61ccc344817904a203ac07781a306c6245429b42e783620b9a174c62f0c910b9e3a383750e9d06c6322833305ce0f8c248846d088e0bfc1ba87d10f7a0d6c52f82e9084606c41c08383065a07e418287d686670ccc1ce840586b619141f1849906e60da21cec3330aca0dd42ff43338aca19141f1868f0922111c41d83330f290b9e32283e3092211b422387bf0fb206c417382e903f20e741968a5f070210143ee85ef0609159617181f50c8a0f8c24883c30aca18bc0ee81790c66190c2e9465387d61074282464388da111c17381b1056a1c544ad82fe8c67124c21f84f701d6194c17f45ef883e0bfa2b2c2e303ea19141f18493087e05e431781dd056213dc07580ff828e053c07f8b1085c71594324856505c6295c32283e309262954228837501a616f62a688d50aed15be1bc866c85c715942ab864507c615bc06982e28adf124422385ee8acb0bfc31781790c8a15942b785bd0c660ddc32183750ad9190e211864515ba28a438c87110e260e7c15388130bcd18ce21186ad0d5e1aac1ac837b0bce1b6c35345bd86ea17c22b7c2b10be615bc56e871a8acb18bc0bc864507c6124422385bd0c660f8c24984510aca10e436783750aee190c2c0456587c612641b9856506b60da2329c14f0f12263443d45658d9a034c2b2463386ea18cc30683330c0116f621183e30922111c24c8373092610fc1588653087216f4360837b0b2a2a8436dc2a7102518be17f827581e605e40f8814f0786108c18f878915be083400b862f04e9194e32685b7093e0ac22dec653010616f22d3c0830b4d1b561f6895082db07d40b644cf8676133a259c42309651b4e153892c857705dc3ff40f7857603da368c1ed15811b3e1e78afa8d1f0fa4248844706fa1a3c33a46c9831606ca347c6670d1e0ccc33746c589ea0dd4189c6c5144a27bc18946c58c1a14ec06c86408d8729f42e746c1810617be31a860f0666180a2f2c04313d10efe0038049004e288a1d0c0d30c3d0af62e0865701a61f7204ec5e504ce02742f741ab877e0af415d80f1035506c61d081b080e30c8c4208071162d1ad60c78b2a8d670fe40a34495870612521c8c391044d1aa6146828f04151a961e783cb0e8d1a8e08e84f70e2d0cbe3c3832f0f0118b61ba862c8d1307d402280f48cf300140778aea8cd320a44f2864c8af7104c2bd464587961912332c8f30f1d198602a80570422263a324c6490cca0dd4333464986f22b5a2bec1930af919161e683cf0e790eee18b83ba804300840a343bb875e0eea321c0b715fd18be4c888d70cd2005a316c7250e8a03642b6462986f20ac2310c3170e011866094894a860f021c18344e984a228c21ddc3bb067613a41304617867e017a27fc209071213fa299c323084e24fa163c2c7034d08760ec81750a65086610c821c8c2707cc4ad4299863e0a6447042ab83ee1e22010c02102950a8e15582a300bd01ce4a280728c171a7c1bf88168b9b18741bf85cc8c131a241bf88048bff0de434c45fd86ee164a2fdc54d06f216da2fbc3170801014600180508beb0adc17b45ef938e0a4c2f245ed9366014458b45eb8a621f3c4e345e585720c643808071035117861e183ed05720f022eec851102d176600f814e8163017c05882ad11c111fe13f847f050517561e4833108f5174e1ba86f28b870dd42d34557942e155a2d8c89b15790ce60ec81810211099619c81a70d9e2b9c1328a388aaf2a7c339453d8cc220d2204c40914de2a9a25ac2a704a212d445080290efd14de11f8081163910b629b853d085a155a2a9c1ed090910b62168552835f08040d7455782ee155c3ff457583ea157602583290199155e1ba88028a7b1cac1ba872c8a2f080448d899312b20cb432480a7138d0d0621388ca830f061c4a741778a2e155c1a0851707d605dc20e81ed090a14f228bc3eb02ee10741a08b010c2a1dac2ae834102ee0f0c1f5831f05f22b7c47681ef0b85133e19f851686830d0426785378a6e1ff2267c575099e05dc2e985b10baa1d6436085d7810612c22eac41d07d6155c17f810b090a0dec06b87e08ba716c42ab8177083a0fac4c883250a7a16c62ba80d30f49133e2ba84cf01a61ea2267c5d3099e15d40bb82f906ea1db415885b10fd9174e0bb831f083a0fac4c88557099f05dc17c8575016a133c2e1876a899f05dc18f841d07d6264426745758aea2cbc30a45c38ffa18543f585890db216c61e68adc8383070409245ad864e0f0c49b45a587d62c0a02cc20500b22b622d1c96b162d166e10384ec8a8707d42a1458d931a1f1a2c5c4d900be01943e3457b884215ec113457d8b3e06b22bdc187084215ea263c347098d15ee0b988ab154915ce07584bd82f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a14005c00b0732133a006c13911d5002e26781910906076c34081ab004e00f4005800d00b60d742d884e0807b054c19283e103220f1404b8093011a00f44f088cf009a004c12382d7050a123427c8395020a06ec0e5404d802a03c407d852e807b025c0468093007a0c940a983e10322076c0a88013048e0b5c143848d009a04140aacab9039505461f0819103b600540a880fb07f205540e5409781ee072201ec32502a60f840c883c507d613fc20e8347089609bc2428a0d00be261c1518283110a262c01e8247002a03c42574027899e06ac340848306020f840c881db08460a9c01384a5036210ac22681050395009e2608321054e06441e28215004e025c2cf826306dd08561f08191078a116c0e483f309f211fa0e4c3c508b6267c1f9826f01e106ae34084cf09060bf40a982ff09be06ac04980270a5a1b4a0d5c325099e120c0a982a709be061423a842303b6267c0d581050856045413b82991272072403b8a53042a155a29ec86310be0ccc41f44df864a054c0c883c507be2b7c26f80fb05ae04144cf42d7878a024c04682d68a5f0e540924185830a0e2a296c04d00c60e2a274c89b002d05960b2805e89bf0f7c1f589c9128a14f21d5c6870c15098e131835d09bd0b5e1ff83f307560d7400a83c105ae2b521d5c24704720eac467888487970f341e588388907076c0eb808488970c642ac442f854e14ba202c1db090610140ed820d078a133c27480f303e205e40a7898d10fa202c40a440583b60214202842f03b6021427480f303e205e40a7852d00960364225452d810a036429644e983b613a2217c1db085d14b606b85408997132c2b180d90c8d0e2e1c584b284ff14b413f45638b0a132c308442f810a10ba25ac4b50a8106ae56a81aa890702142e2402785ba009a1b5c1db090602140f8836a835706ac0b041298f2e04a434e454595022c542f5448383b6120c27445258f3a1e8a288c37510cd0dae54d836a89fb18241bd837d0cf513d659b814686d7021454e411386d6044a274c08508c5133e0ed80848997035406987cc896b16cc06b8584892b0fb42fb448381e603fa239c067029d112e2cb85b88877260c108834b05ed10261ba85b8880b28ac42d43a787e20fb400b8b21074d09ae49d801104d50ece23b812c87232b641c843ab864a0a121d3c28704d1025e0088007012d0cd641e884d066a21921d0c42713a10bbe18b82ee842301741084027804e234c008809686df1284499891886cf0a9c26788e086c70f7c1304333879a29d205bc853016e05ba0c9c19305bd0c36019802f1416052a174c3dd08950b9e24188b31652017a16fc3b302ba0eac16f42c98a4a14420ccc35b03310af651f89e5145d07ee1ba8a7283e70dd42fe41b386ea158a077c20d116d021604284fb01de021450283750ada034c2f840ef810a03bc0d981f30c92108c17c83c501e626dc0bc840507da09441068ac883e7021431641b3810a03bc31682f906ea0b9c39b40ed928a289a042c1b301de02140fd80ed03e60f3c1f1849d0836124448d868108460a9c20482bd09120cf41d341f3836613d4076c1b3010a03b40fd82c903e60f1434082e31016083418684ca859309d41be82c884eb16dc06c885683f702142ab40ed810a0f3c0d983e3093a106c2498451087e03bc158818b033a09d407682e903f615e454a877c85d3153c54a868a81db0be416480ed03f61e52164c69701b2153a13ac2b10cea03b43e94085879e06cc1f1849d0836124448d849308a203bc0858085059209d41e280f3147a13d421182e910160a9c204892a85d328cc169837b01a616da169c3a10b2901ce039809685930214077810b02f20f3c0d983e3093a106c249845104ea03cc1288a3d05d109d6077810b079e06cc1f18493087e0ac427b80eb066502161e781b307c6124c23285830592183c3e982750f6e021416982430f4d09d60d98583079e0f8c249843f0592183c24f82b104ea13d2164c1b301de1f4c0bc810b0fb20b240798251146d0b261588333031603ac21d41b3859206cc1ba83630aad06ce16481b306ce0dd42ab83790d32125434f43678d020b8e20e854483670f3c1f18493087e0b240d9837506f2291c54a854c85930dbc079837506ce245c24e841b09261144077810b02f228f41648473096a034c17144b58c961254328447384a20ddc40b849510210b26077810b06de03cc0bc814f06ce245c24e841b0926114451e88d7078a0dd40d982c907d61074202857d073a09ec0ae8396880b0fac08583c512b60c021b7c37506ce245c249843f03660b241b784e512a610121b7c37501de042c0d9817905920ccc075844f06de12d41804367879e0dd41f1849906e61f4423983670fad11ce0d983cf06ea0f8c249846508e613a43068581010a0b4c5a387c10f4a09043d5841d133513a6079817909d111ce1e783e3092610fc2c08a950d950cce0ee80fe836706cc52e81b3066611cc1ba84fc8a6f0fac20e899089fb1674069862688e706cc5014333866607c40d983c514060dd42ce882701b2208c5a1849510590d8e1bc8a5301a615320d9c33308e6245c249845103660d8c07744738aae06ce1ba81b304ea0c4a1cec3770ee906ce1e783e30922111c0798899031206ca199c33314ba0ccc0778557079e0f8c249845106c70dd417c85bd0ade) (ReplayFast.packedGroup 6 0xf7c08141cb806608ea0dec00f032a03ec41a41bb828e0564092418f808e02120a1c43f08a2050a023c00b008d039e1a28ada808f06f4059818f01ce07bc0238b45084a1984242802d030606ec1134047811e011a0dec18f0b4a02ca0dcc119044506961d68a00831f0c0405980e712320a9c264818314a20d0423b804108a9050e0b786e515f103b60a181bd019501460e5805112d5039e0c780b30b4a0c040598183031e0d042b481f901da194c17c81b907c6124c248844702d206940c5837d0d060d641bd80e7091506961bd86b7166a1b720b4c37509f503b60c18341040e13240b480ed034905a619182c702d20bf20c7c18f016610940c186810dda141455a8017042226743a1418f86021a04059817d06822b440f7830d0cc2084408c817d068226fc58940b3816602120aac3570bcd02ce005837503aa05540c780b307860c9449b82b10cae0f0c49b8755031629fc51485c081670fa4249818f056205540ea81f3087e092c059875312a5092e232843f11a207b40aa86030c56047407583610bca24f4263863483e720c44f28656831f0ac41be85cf0cde199c0c783cf1452153a0eac3750016092c15881f302aa07544b084911236124c228843f084a05f40598afd089e03ac5898127163e1df4376879104de1e2a059c42503da279439c86ed090a1c6c0598740849707cc0ea8155084e0ac40f689610926119421f8403054e27c41c0891f03f2088c08c8b130c7e0a542508017047e12145798739093e16820f9c5f303aa0ac44b0849308a2113c0758b13024e2c7c30141d580162584249843f06ea0ac41be86c281ff009423480948133002c07f80990dc6026407f861d0eea175c2c94099801603fc1bb87950132258c41d864d031a0f3414580830b6d0276249843f08a202da04cc00b0132027407f83770c9a0be406b8856813b03fc04e89628133002c04c80ff0d9618342c0808309621d8a07fc37b01320dd416987ac81d302240d1836105a1039e33f82b50cf9026604c80ff03aa1a0400584211626039c4b181f30dda159c09980e9051a0bfa0a9c1530df9075634080ff0d7a055600583e9092610fc1bd8154839319443a683cf031628a42dd41538b5e190424f874481ff054c2ee80ff02a602640e4880d03aa1bb4404822f866229b4203829b161507560e481530c3a026440680d50a8d07260ea89610922246c589812701fe1bb40c184250132054c00589dd03b208bc13781c90ded08be2d786410dfa1b3c3a241d58132054c1bf85cd0d2a03542a6415586ea05520a9c1d502a608bc1bd86230b321b3c39a824583b22772117c3ab02a72584248891b03aa03fc1be837b045e1bb40c18425001602644ee81d9048a09bc0a9861a848b0f24584859115ba1dca117c3c90489075607f800b01321b9c005896109220dec117891b084a060c37086ed04ed03fe180809981fe075414b809905f209fc125825907ae151c2668add0b9909fe0ec818304fb0814084424b84fa03fc04c82f9052e0f5c1be824586f6151c33585c6813303fc14b81d903aa026416b84e5049623dc13f824485af03fc14b81d504fe09f214bc18303b2109c58981ed167e0e8433c830e84ff12a426d84fc84fb03fc0ec81d513ba08be1be837b0cb506e617c864481ff060c213868111a22c4c0f689f301fe263411783eb04fa0e342bd86d106aa003c00980e907f606e414b88be84fb23444f884b3054a2b64582422f85ae0e043a881ed07c62d2c2498451087e049c005891f04fa09fc1ba846f12561e2411789530e3d0b5e0f68183096619e42138abe858f0e1c2138413115a0162096c4b3025a0a9402c42c38dd2254c39b42bd86420d9a073c0e705bd0a361e18a84830f10940c34285930a0d42058c03101610a0e005845e84ff002c373427d8b761944382849f0e9909ee27580d084f3290c50841a5899207bc2108ae7055a0692132c4c90646099402f41f384f228fc53281f284f316dc532882883932584249845104f21bb40e48601169611ba0e4c9610926114421f81c902de224c041889c839315dc06a878e813b0af4334404d8572027402681c884f3066c27289a90c0227943bd42778dbe09be4538a450ba9098e1c0851c84b3197c1bf86e28473058c1134215967608e201ac031006a0782104c1ef0a2907c656182c683af0ad4188405180a201c20e5c32303de17b20e4c09d0a6106c61a184d680e30c8c03885a2835b0c5c19b41ab82ea09620d2c2a507210276571809c8327259457e41558562187c399849f0b29054e39786df0d9e163a0a8c423092904a62138494820b0744062410386a62a8c104886881e7028c0e940f1851e0a3418240ed8822104c29f40c581ba142a01ec3eb138a1582013c32908cd008e0118aca8017002c01384050732118a013c03d05c6009a01ec0c5080a0e6401e40c587d6009c1e2803d01e607c420e853711ae05e4242814f04f615f413c827d02ba09fa04bc10302aa00b2049c053005901362a285b50c41009e026836b0732009a046c65d10c901ce094886080b70b0c076404d83ae1014026803d00b6046408f81a50a6e03140a7405b807a01340d2811f0232075c20283eb078a02341ee805b0bb201ca046c2fd007a013402dc1d7080a0b6c29b404d8232075c202841d007a07c446b8193035900f60058462804f)) (q (ReplayFast.packedGroup 6 0x54003801b09c2031411b80488027004c056401b87d6006c43d401383b6004c00fc3ef04fd004e003801507c20adc1e184e1020a1b5c15b816107ee09fa003c10b002a004c1f082b7078605e40a3814f131a007c003841d0079007e1f8887b02c2076410f8017156e06aa003c3e1056e0f0c27089c506ba001c0e880f7163a058402783f700ca018a009c01f002a0f8415b83c3004a1384009802301c60d72011c013002a0094270835d00ce008c1f0801503a60094270801302160adc1e189c504aa051c02e82db01ba0d1c107406780460f8400a81d3004a1384578801302160adc1e185f505b6100410c840d06ba271403b4013802a0094270802302160f841e18013046e17d416d840100ce2bc40e98219081a0c3c03bc4610d65019e1e1802505b6042c200815902f21aca012c0230216039443840238046023c179810b01ca00940df88c2804b042c0bc81ba8047008c01281ad064a0efa012c09f00cd008e18c82f0802b008c17c82b7002a2c740b083f704fe1b1200ac081032206540cb802300ee00540c4809a802b0c9456a802511c6005404a82351561026e40a83e9092610fc0cf8a2c80ef01dc09181b7118501de0ca810b00ee263446340779596012608d88c6804709140c8809b0322065c024802f02f20be40118195002a26341238ac30312042c0578319035203a45778077014e0cb445e81190d66049c40a83e90926126c2288415027601d40f4866514ee1dd209dc37506f6073c449877681eb09dc29289fb04c902be085819d015a0c9c06540ad85f21b12024c1950046064408582dd1596012407b8a9702762752024c3c30772042c16c82dd01a206540cb8191015a2b2c20080eb0312107421281790296049c05781190171008e0ca810b0045009608582b700920e6c0128aca803f007c08580f4833b065c4b540e5931a11cc01640af81ca0fa4057849306f610fc0ce85e281bb086c06e41dd899612d20c0c4210302232a0e6c2410a45070608f88c6835b026440a41a9857214c410f81a8834f298c497417f801607720b6c3811411041e168808102da03ac59840e7858e15da063c231018d025e18d80e68037006c04b410383de128a074c03503e103060fa82e68163108c217407f80ba1aa203ec28f0531014e029866080eb1dac03e82bb0ffa26a403a86150106162203ac2bb0ffa0f2421683e50926114455780eb00fe1e942ad84251626049c23781f900e901fe15d87fd07920f9424e841b0926114455780eb03fa283c22b80e9024e059c28c867680fb002c36c407583b22cfa034c4ad0cc9013600580b113b601fc03a804d06da0cec1f680c107be1104081806b045a0eec02f806902fe0bf41e182b9138e1ac429885e100fa041c0e0417f93b60db41ef822d02060eec220833b083e01fc03a831707da15640d6858b07fa0962060c9db00ea0cec18b817f0d62290429840b1862e0cec13083b1034e0d8c4ed807f00ea05fc48c89d680ff0cec18b8289051e15c203ac33b123201fc18b833b00ea276c0608261051e02c417740c193b60cec18b83b1034e002c5718a3881630cec11680b080ff107c18b807f07622c3c06081a480ff276c18b833b00ea08b4130828f00fe02c4587407f883e0ea403f80c10a2901fe4ed8261051e0cec48c82ee809b013415689da809b0a840058569009a01fc0e6805904150a8619d89188417122417e407f839a0cec26b841f062e017402b89db05120a84078828f041601fa0e6c33b09ae0db418b8569039a002c026817e839b0c5c0e6893685a704e43ea42c786ea15e2160c37d06ea153a15ac37b0b1d0aa64c68b16851b0f6c14640bb91ba02ec478426585620e0c38640af8c46176c2fc8a0f0c0d01de03b86eb015d018e0318acc8417082c02883b104c901e6154897080b7028403c805a854b0f0c40582f909421b4c090898d11010a7e27f841d05460e5a0d9c1b305610a5e532882c819f0ca40fa804b019e150a07cc013000e03e2138c0a91251096e0fe891e845b0cec130816310d1019e0058094807323ec46080390b0e25fc4834039920e015c116825b12160a5c48488c100ce018448188db04e200e41a7829e84b7241c02b82ed04b600444bf88fa807300e408d88fe852f01a4460422d845a2412067c0cf024e288210bc1f512c207f4249849d08a2106c2ae821702ce029c1c984b6852709445a484b6835706ac44d428d8566022422e428b8a3602040b7843d087e264c22c855f08dd0a060fe804b0502116421f845102de285457c428188ae059c2ae8251014e262213fc1d9136909de288885c849f13940c783d4839b0cec20f83a504c208a40b18aa313b506d600582b0818f0b54127400d818e0032074c9010851024e232843f01d100060008092820f06d40ee40b7882e106405b40e58bd2196430280e50c2103761d783bd020e073203ec3c101ba01f451a40238052008a12fc421041108f6339895f0d2907ce1fb88e8827307cc11e82ff040607640c1842704560ffc1c58138847b07644d14141858208f417b8293069504e602f82a507662382081c10313b5043e15189ff0501031e0878139028223ba037c06f018d0966175847c81471744041855080f701ec4a280a284972b8c07b423b864e023c2868b1c84470e041b241f393a6081419c88aa83ab0ab4020825e8207) (ReplayFast.packedGroup 6 0x1304012400d806213fc00c8497009a002c02f800d004b28b404c80eb07d2124c21f806680330f7c0188277005e009402683dd103a00d41e383a5007e00640208a9106160224028845d02d101463a5883d051a2132020c3df0062118a00cc031003100fe1ef8031102900d650d83df00630024042402f86ae0d6c430402587ba0bea00cc00b13c5002600c8681006a01640048019003e01dc0978069054622ac528401f83de250c02084eb1245006600c800900ee011c02c8035084200bc00f803100fe081c012805f007e1bd2018c29b001603c4114832d0692004445d8030803f016403b800900160f1c1f1849108da111c24983dd00320a6c02381ef006a108400f80eb02ea14d402887450cca2cd441b405188a211ec197805115da11ba00fc3e3092211b4249843f003e11ec197811d00a31ab437b89410de500fe103807f114a2aac56c402f80b20ca40258035005d00c64f38845101a16bc42b83071049006600c8059084205d4465401980b2009400c8057115627c2017c1ef04f62c5a012c1ef006200bc4e780cc803301640f7842102d62b64115803f00da045c37a400980b207bc01a84210992002400c8ae7067e05ac2cd82268033016403b8009099200d42108353004a0064114807f1635006602c8421064607bc0d2400980b200d4035800900e201440328ae708262942004c323099210841a08009067e0062035c059006a1084035808f060a0cfc004408f8992081c551807115ce010430b406b884207bc03584c915462b9c19f84130302017a03bc05903de0b92035c1570471016601a800b00b2076408c804701321a941f1849308a2119403586ad0dee178c0d98b470dd20f0c19289370d76197c05486b5056101ae02386a507c6124c21f809900d615dc38b849f0c0101ae228843f008e002c01a816f049e0f0c192893700d6020c529406b8ada14ec2d4854d01521ad42db40598016060c000827d001606cc073818d006a011c352853b0b5202a41f1849308a207940fc8108806b00d41a1801c801307bc4658225001205ca01ac059006a135c0238077011e029c04584c300d5023e03b8059006a135c023808f074a097c045408f80ee016401a84d7008e10841148a1101160e1c261831d03f2011c56c803f0e4602044108717079e062c1f28493087e15540d0408b813203ac22781fb0e9100d6210831b126e00d4045407780b2135c0238421001613cc03b831b126e022e1d483a5012e08841148a1115b205ec4dd829313d501de26b80470016258a02cc68109ae002c02c83b7012e0c740f7812f0842293432481a508722c6c040804101a101ae18e8421044209e40f083b1058a0a54114826712862b6202cc681084201dc0358381060a094c0c383b1012e016203bc00b09ae271c526864914a6064c52e406b8636135c023800b014e1c9c03583dd09a901ae35283e3092611445268649089e062c0358379027a07a43ca406b8d361a34199869880cf04740d180c906ee019a034c05d040e0e2424340678ede27942fc401b8772006c454406383b20002030c2ff000e0c0202dc91908ee077a027c05712ea0e9a024c08907460682021c1cf0ded00ee348802b86f2212a013c78b06ee1dc2012c05500ae13b2011c84f06ea215200fc06913cd0066182806b06a9005e432804d10b100560258840801b0ab402181a6800b10242df40038102033a000c001030610941fa89b5021221ec45e8003038a070c0e3812500f603e417580c480070294050805b001e000c0af88f88003060c212811b131a27cc002800107ea26040f9810907e607bc0fc897d002e026400a8019017602e40068663014e19c4051882080331b5c22289e100322c644bb840f072d005e0f783f3002e1b5c2228019163225dc2078186802f263400b878d126a09b44bb8559003b013417f4017931a1b4c473400d898a003404186be802b19542e88b410c090006002811b131a000402b89f3030604241088387098e04b417f40058236060c00f8003003a0064002805d131a00040c1810f13e626040818af501320052002c11b131a27cc0c1801f000a04c401580010222005c0b2820300bd005e0c180170211007e0008927005a015c08482f5002f081449c401581722962008c011064e042c0658021000e005c00a820c802f007c00ac0170029007e085832700220adc11d801f0042001c0bf80850b8a231200fc02d00c2033200bc011064e008400382b705f20b7400b817f010a1714077401787da0ed41d682a9003e10ec00b826b004e260c0a0401f85e621c2008c179002202fc085814f0116007c0a5803b000e00840bf80eb137202440538085024e05742e280f5122100460118025002200ee376896a804b0adc58e8025049a0adc193810b000a01145388aca804b008c0ba80230042001c25b8251110e06e2011c0070046001c04280210b8a146c0038021041a05fc15b8b1d049a00744624023810a03dc40a4021800e008404283eb021610842428023013204644da4023800e00842d680848043194c15b83dd0046108401283c3007a0fac0858421090a012401d81750041012615b817502922c8c5384025804600941f5810b084212141ee82b7078600f408c84f4804b2774011c2f903b9007e44f814e800f004c003801f002b10942824007800e04641e182b707c2))) (q (q (ReplayFast.packedGroup 6 0x9dc011819910b100860f685270042015402e81190a010086010804d0dda0bea010c527114a0084327817d03da052c01b86bd0e961e5c0058703004602a421a85b8804305f401f401f8a4e0f741a384c700aa00e43cb8021003e1a1402088a50181008600587030c9e00e40118527098e0634054807f067a0de434e81ed0042018c415832b009203ac2f2407f80161c0c0c680390046135c174874b04ee07e41ec835b15f20de4229869d086e0084159882a80730d1c1ee800b07d6024415f8343036201fc46c803913850256048864f01a616e2048c46300ea1f541f680850e0d01d61f6831d03de01ce2128052802f16e43278073002e1e5c011831f010605bc054843d0886034c2388993071e1f5444980bd05f204fc41e869d12ae018c19a401780e60d342dc864f0106149c00b879702de10f428b874b01a60be416940738b72193c041882b00e60fb418b879702de142421e8443107a264c1c7887901a6029c3ea8893112e01d409f869c80e716e401187971056193c04184ee80771f5410e87d5084e07bc191803b034a01cc0ec83b901c222c2047c3eb010a2a72045c01108c502260448820810f002c3814003823a05bc0758002807300e410a407b807201ea01ec0390079021601c89b680ff00e414240778072249203ac03909b901c601c89c480d700e4490406980720512031c039126d014e01c8400808f00e41e0404381aa193a013c027010900ae01c8a710505009e0138649008e00ac00480430922111c1e786c8808725842a4403b807214ca013c02b00b200ec0138043013203ac004804700a60264075804712c2124c21f8063129a13dc3a287310e6e0a7437685d50045018e04c80eb089e17c2021c0270012011c01d802b03b607244b08043092610fc0a94043845e008c0f686ed0012011c27288b912c2124c21f8465058612ec011803907da0c6c4bc4027805600ec0ba804304a203ac0318aaf0cca2584248891b004d018e004804700a7113c3a64043805600ec004804700a61d341e783e70926119440b80590b760734021882c80a700e4015803b008e0f24212820900460f9c248891b08da009c2d78a1d0862209400888368087004417f403b8076010c4b08493064607b4015804702ea0d040fc891f02861e541c18792802b00e42138015124a26642ba40438076011c004803910c6132421381ed02fa05444db89dd160a008c029821100b609a440b825d021900ee01580470012072401c81ed005600ec09480230086258421c84930106114413880e6808700e4015803b03da010c0948023064213744c280470e2e02a443981231145010e023808a8077011c2f8864d031625842498491123600e422883c903da04a430080230a3a1bfc1008b1f06e20c0a015c1db008e00ac314865e8057076c00480470e0a0ac44b08491123600ac4f38039030607b421280090e0a09bc1bb80230daa1b8a015c1db084a002402387050d5a05f44b181df04c61aea013c03903de10940be826f0a2a008e37c8043004e008c006802b0ca600ea015c0270df2010c011800d0ca62a62013c02706f200ac3c3802b09c601a4015800b0ded00ae1ba8027804e1be41f4849d083612641b9849308a210fc1e4802b008602d43e1878b0d26115c12d800b00d60ac409b811c80af04740c68074804f212c0218027064e00ac535800b0f86010c0fa878b05020ac2013c063004e1e1c00586f907d2124c232843f0902010c35c80570ef1009e01380638df20fa424e841b09320dcc2498451087e0f2402180b500e2115c12d816700d6049c28c80eb023a018a038c02b0f85018e005806280d707f438e81e7073e02ac219831506d20e12031c6f90056010c37b86c7042e2a2a015c6f90012008c00580630dee1e1c01580698df2010c425896113522abc249808101d611440678a668057018c348802b00c71be41be8063008e076400580010a95018e03086f90012008c03180eb155e0dd43c5406382ea010c128851e8087010c03480048087010c03580690569010e035804307d201c41be849d00c601a42bf85390a96039c05b82bd004501d624e841b0926114422b812b0e3901c60058069036501ae2d4806980d2010c03580d30f8901ae031834d059e01a40358083008625a4069875e80d701a4005804301a61b1a034c0690c6218f431c80630c6e0df41bd81550b9605b430d406980d20be403140698c7a002c2ef806909b61892031c06300861f0c1ba87c080c70f4406b84d0808701c402180630012008c3c3863700d626a2038c04300c6002401183c906ea18ec3c58add0b55010e005804280d3020c043862480c701a40058063000901a603486f9001202cc011873f0c6e0f240c58a290b5101ae04185a880d3002c37d80b30ded019e42881ff102d00e60338123022200e2033cb3310de0bcc43f406587a606ba030c3750369016603a83750a1d015e26d89310596041a028c05102ee090c00582b1001a19544fb879e80a30034417403181ae1952006c00d00610106459803f83ea2ab4247400d80160034526803594ba299416085fa801b0034030402f95461362006c00d006200bc27f8019092e013400581f5061a13b2017c02f0982044a017c4ff0032125c00688af00be1a04012c04d03a900360068a5d001a294c005800d13ca2932006c00b001a) (ReplayFast.packedGroup 6 0x400880b100fa002444682aa80230034003800f013200d41538325001200442508121003d0046008800d000e003c04c8249054e108c00480010016262c016804f03ee01aa008c00d000e002c00480010021003e004800700020034005800f0232046c008c87b0555003e0138009000e002c07f800f001600240f5819501be00a406382ff07c2006a007c00d11ca1a04004c00d004e00241ef83eb000e004404c803902f2107427f800f063e01a424782ad023601b2004c007001200460068007004e004c17f8003079628241c08919057a0cb42038003000e002c32887990e0a2b742dd400f801a009c003801305fd001e01b801d03ea012c00384b7022a0532003c037003a00fc00780070979003e01f800d001e004409982d500e100460068027006e003c124824700662a5c00e804b03ea004401f80fd02b601bc0e9401d803a000401b800d001e091c02e85b104920154016802701fa00fc19380c7005605c4020800d05f200740008037001e091c02e85b1004e03f4124803d152e00fc03d81d302c602c200ec00d004e00dc0078249048e00f454b8025008200fc1f48493087e008400e816f01020be40178915008a010c02340458082108c01b800d001e091c00083f30b1a13a42d8887b023e28ea021c00d006e003c123835c805f108c0de80b110da00ba00ec037054e000400580030d960074382403d807a0102012c00300490106000800300820de4001800d05fe0044000823c808309d43e9403f807e00dc0068027001e091c12b83df0492061401680410162231a020c0370006009c1ef83e10702246419684070a7900fe01383e105fd003e0068037001e238c04080110006010c2588024801f0bfc0068037004e0c9c01e8423054e1b4c25082a500f229e44c680c3024212e40e08b1d00b6003c07d8195076203ca01ec4c1006f00dc00683ed0d0200ee008808505fd00de011800d07d2000400580030d02258c00886530bba00dc1bb87d300921e5201bc3e9000600dc403403980060b2200dc047000f03ac01380010232006a000c027000e002c0ec8001000617ea01ac2f90019001e00380268013002c04c80eb0071001e00680070012002c001803501d600ec28184f3155e14a201dc00d000e04e201ac175039604e2006c003097e011401f8a65007a010401a803f000600340fa83230ef617241f4814309250036020800b001a00ec1f44045807e00340018296807b010401f8a65007a2092020c301006a00540058003008a01042ce4049892610fc02b4035806a00fa022c0030016139426d803e8087002c526404180020764013403f8016000c278403d80060b3406c859c8077000c41682cd0dd2189c04e877a8073000c4b18067155e0e743ca40258ade1e52010c4c100410076211803c80070dec00183750a25000e02c806107d2124c228843f007200741ba802500061e0c00885730efa090c2954025804a0dd400e80610336063c1f48493087e00e4301863502de001c44a402586ea00ec18d83ed00c2063c1f48493093a00e401f8007001a024c0128830807f01841ba801d07d2124c21f87830b4e05ba00ec01d07d2124c232805913ea00ec0308451087e00e4020808106ea00fc00184d2807f1df401f8531047e14aa020c01d07d2124c030843f007223240b78375007f15cc301401d87d2124c232805913ea00ec18d83ed00c2127401c801d06ea00fc012c77d016e0094166403f80c20dd401d83e9092610fc01c803f02de039c37680d30ec900fe030801d07d200ec1ba849d0072020c07380b70dda160a00ec03b003a0dd401f87a10eca013406b8664803b0dd4170803b003a01842eb85c0807f0c6c1f68025007100ee03083e9092610fc2488023007e0474020835f00750106030818f07d2124c21f803f08a200e4001846500b2008c5478043008201840c783e9092610fc0b780830072001c2e14043831e0fa4249843f00c200fc22880390006119402c8023151e010c1f4849300c200fc011843f02de020c2328059151e0a42021c03900830dd431580070c6900fe01c818f07d2126401f800700460dcc1ba85070f060f3401b81790f421e6c14f8357044500fe1f4849308ca01640118a8f06ea1df201ec3e9093a106c22b8a6f04b500ee1e681d680730df41ba84e6806f12442368430803f0a1c4c588c6803300640f78175029e0114072801903de05d40a3815910e9006608d887b03720fc40f7810101da223a00ac42704fe00540138814802f1e5c00c8865006e007c00b803b0e9608043ea832303de021c0c68143089200e4415806505f220f201cc01f002e1f5403a8023010e1e5c1398004802f00dc00b8086806f21640028043003e1f542318087000a21643cb818d0032219429380750046277c4158011107a04d409c874a804b07b4039401f810e006404a821310ca1e5c046818d003e20f419a83d30a42102c0b384a7095610fc22880b7023a1c7432780eb024e04dc28c869c803f1c1c3cb80950046001417c82731055006600c8005003e193c06987d4803f007c3cb402187be15ac27f8497004a017a00fc08f00161c0c0c68091004600144ef882b01160bfa00cc46310c21af43a5806300161c0c3cb818d003e20f420e801900422c4c093803d055e09dc1ad8a930466114c1968a8303c5006600c8319063e)) (q (ReplayFast.packedGroup 4 0xdd40004003803a006c001800700120054005800d03fa001400b8018800b001401180070016002400a800d03fa004c184800f05f20042002c009002a007c00c80d30009007e00983ed0076000a00ec37b0001004601080108027000c00480150026004400e80d70031007600f802300120054003800b063a07d400e800d050206d2009c01f00460fb4042800d036a001c0058009002a07f400c801f0046004c3a980b7011211ac053887912ce003a010c00901ae005200fc1b5002600340c689df0009005e14581b48003000400b40058002001200ec0011029006e00088188033000432a401580021f6a009c001105d0046000885a801f0004421400d80021e7a005c00110d50026000800b00121952005c001000e21ac005800d140e216c21280590046000c00c850500ee11e4417400980020034004885a801b000400181db05621e7c0058023002a19540068083000900360548b4b1041002e00083ed000607b4212805306362052004c00101aa0012003c001002e00243ed8421000e0fac028800108c6154c40a40098002005c52d80010012216c00082bd102900260008031000f000400b837d0d42036c40a400388c60006003800100060c4c003800f013200340048001001600440588013156e0aaa009c00d000e003c04c800b0496) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16704 : (runProg 6 (evenMask 217) (s16704,get4 s16704 0) p16704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  intro h3 h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h116 h117 h120
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s16704 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1566,(R u126 (R Z3210 u118 118) 126),(R (R Z4973 u93 93) u114 114)⟩,⟨⟨Z440,(R (R Z6004 u4 4) u35 35),Z440,Z440⟩,(R Z1973 u118 118),Z3776,(R Z5262 u114 114)⟩,⟨⟨(R u84 Z998 84),(R Z7502 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z4384 u93 93),(R (R Z5404 u114 114) u117 117)⟩,⟨(R u84 Z1225 84),Z2825,(R (R Z4832 u76 76) u114 114),(R (R Z5553 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5766 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1653 u80 80),(R u126 Z3294 126),(R Z5010 u124 124)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z6252,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,Z2058,Z3875,(R (R Z5308 u117 117) u124 124)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u126 Z2388 126),(R Z4636 u117 117),Z5433⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2947 57),(R (R Z4864 u76 76) u117 117),(R (R Z5583 u93 93) u117 117)⟩⟩,⟨⟨⟨Z288,(R Z5810 u115 115),Z288,Z288⟩,Z1723,Z3566,(R Z5036 u114 114)⟩,⟨⟨Z684,(R (R (R Z6808 u4 4) u19 19) u28 28),Z684,Z684⟩,(R u121 Z2123 121),(R (R Z4036 u76 76) u117 117),(R Z5340 u100 100)⟩,⟨Z1088,Z2438,(R (R Z4749 u76 76) u124 124),(R Z5484 u117 117)⟩,⟨Z1378,(R u121 Z2964 121),(R (R Z4900 u76 76) u117 117),(R Z5626 u114 114)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1899,Z3696,(R Z5204 u117 117)⟩,⟨⟨(R u65 Z849 65),Z7054,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2189,Z4216,Z5366⟩,⟨(R u71 Z1174 71),(R u54 Z2579 54),(R Z4792 u76 76),(R Z5514 u93 93)⟩,⟨Z1461,(R u121 Z3060 121),Z4945,(R Z5656 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5726 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1597,(R (R Z3233 u61 61) u64 64),Z4981⟩,⟨⟨Z459,(R Z6028 u4 4),Z459,Z459⟩,(R u71 Z2007 71),Z3833,(R Z5271 u114 114)⟩,⟨⟨(R u84 Z1002 84),(R (R Z7592 u19 19) u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2318 u46 46) u61 61),(R (R Z4416 u93 93) u124 124),(R (R Z5413 u117 117) u124 124)⟩,⟨Z1235,(R u120 Z2860 120),(R (R (R Z4843 u76 76) u100 100) u114 114),(R (R Z5561 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5775 u114 114) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1657 u80 80),Z3333,(R Z5016 u115 115)⟩,⟨⟨Z609,(R Z6364 u28 28),Z609,Z609⟩,Z2071,Z3883,Z5317⟩,⟨Z1032,(R u126 Z2394 126),(R Z4692 u114 114),(R Z5441 u124 124)⟩,⟨Z1337,(R u121 Z2952 121),(R (R Z4877 u76 76) u114 114),(R (R Z5596 u100 100) u124 124)⟩⟩,⟨⟨⟨Z292,(R Z5819 u117 117),Z292,Z292⟩,Z1756,Z3574,Z5041⟩,⟨⟨(R Z700 u80 80),Z6885,(R Z700 u80 80),(R Z700 u80 80)⟩,Z2136,(R Z4068 u93 93),Z5345⟩,⟨(R Z1125 u118 118),(R Z2449 u79 79),(R Z4774 u76 76),(R (R Z5495 u114 114) u117 117)⟩,⟨Z1388,(R u57 Z3019 57),Z4927,(R Z5632 u114 114)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z5868 u115 115) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1921 u117 117),Z3713,(R Z5222 u93 93)⟩,⟨⟨(R u65 Z856 65),Z7059,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z2214 u11 11) u35 35) u44 44),(R Z4240 u117 117),(R Z5376 u114 114)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R Z2637 u19 19) u35 35) u52 52),(R (R Z4797 u76 76) u124 124),(R Z5520 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4950 u124 124),(R (R Z5668 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5738 u114 114) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1605 u79 79) u93 93),Z3256,(R Z4989 u124 124)⟩,⟨⟨Z485,(R Z6188 u11 11),Z485,Z485⟩,(R u71 Z2016 71),Z3858,(R Z5286 u114 114)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z7740 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2345,(R Z4532 u114 114),(R Z5420 u93 93)⟩,⟨(R u121 Z1265 121),(R u120 Z2914 120),(R Z4852 u76 76),(R (R Z5568 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5785 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1694 65),Z3380,Z5021⟩,⟨⟨(R Z650 u93 93),(R Z6456 u28 28),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u57 Z2086 57),(R Z3984 u76 76),(R Z5323 u117 117)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2404,(R Z4734 u76 76),(R Z5458 u114 114)⟩,⟨(R (R Z1364 u11 11) u28 28),(R u121 Z2956 121),(R (R Z4885 u76 76) u117 117),Z5607⟩⟩,⟨⟨⟨Z296,(R Z5831 u115 115),Z296,Z296⟩,(R (R Z1764 u100 100) u114 114),Z3591,(R Z5046 u114 114)⟩,⟨⟨(R Z704 u80 80),Z6892,(R Z704 u80 80),(R Z704 u80 80)⟩,(R (R Z2161 u46 46) u58 58),(R u3 Z4089 3),(R Z5350 u124 124)⟩,⟨(R u71 Z1158 71),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4782 u76 76) u124 124),(R Z5502 u115 115)⟩,⟨Z1392,(R u57 Z3029 57),(R Z4935 u124 124),(R (R Z5638 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5964 u4 4) u11 11),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1937,Z3733,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u84 Z892 84),(R Z7108 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u108 Z2222 108),(R (R u3 Z4289 3) u114 114),Z5381⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2732,(R (R Z4813 u76 76) u93 93),(R Z5534 u93 93)⟩,⟨(R u126 Z1544 126),(R u126 Z3198 126),(R Z4960 u114 114),(R (R Z5683 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5748 u117 117) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1633,Z3260,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R Z489 u76 76),(R Z6232 u11 11),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u71 Z2023 71),Z3862,(R (R Z5298 u114 114) u115 115)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u126 Z2380 126),(R Z4584 u124 124),(R (R Z5426 u93 93) u115 115)⟩,⟨(R Z1282 u93 93),(R u57 Z2940 57),(R Z4858 u76 76),(R (R Z5576 u93 93) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R (R Z5802 u114 114) u115 115),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,(R u65 Z1703 65),Z3519,(R Z5031 u115 115)⟩,⟨⟨(R u16 Z654 16),(R Z6548 u28 28),(R u16 Z654 16),(R u16 Z654 16)⟩,(R u121 Z2115 121),(R (R u3 Z3997 3) u76 76),(R Z5332 u93 93)⟩,⟨Z1079,Z2429,(R Z4743 u76 76),(R Z5469 u117 117)⟩,⟨Z1370,(R u121 Z2960 121),(R (R (R Z4892 u76 76) u114 114) u124 124),(R Z5615 u124 124)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5841 u114 114) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1816 u67 67) u100 100) u115 115),Z3615,(R Z5056 u124 124)⟩,⟨⟨(R u16 Z777 16),Z6923,(R u16 Z777 16),(R u16 Z777 16)⟩,(R u108 Z2173 108),Z4192,(R (R Z5357 u100 100) u114 114)⟩,⟨(R u71 Z1167 71),(R u57 Z2512 57),(R (R Z4787 u76 76) u100 100),(R (R Z5509 u93 93) u100 100)⟩,⟨(R u84 Z1425 84),(R u57 Z3033 57),(R Z4940 u100 100),(R (R Z5643 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5988 u4 4),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1959,Z3759,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R Z915 u114 114),(R (R Z7178 u11 11) u28 28),(R Z915 u114 114),(R Z915 u114 114)⟩,(R u108 Z2269 108),(R Z4316 u93 93),(R Z5393 u117 117)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u62 (R u54 Z2781 54) 62),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z5543 u93 93)⟩,⟨Z1553,(R u126 Z3203 126),(R Z4968 u93 93),(R (R (R Z5693 u100 100) u114 114) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5704 u100 100) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1584,Z3211,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z452,(R Z6008 u4 4),Z452,Z452⟩,(R Z1974 u118 118),Z3789,(R Z5264 u117 117)⟩,⟨⟨(R u84 Z999 84),(R (R Z7578 u19 19) u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2308,(R (R Z4400 u93 93) u114 114),(R (R Z5406 u114 114) u124 124)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2836,(R (R Z4834 u76 76) u117 117),(R (R Z5555 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5768 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1654,(R u126 (R u120 Z3304 120) 126),Z5011⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z6256 u28 28),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R u120 Z2059 120),Z3880,(R Z5309 u117 117)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u126 Z2390 126),(R Z4644 u124 124),Z5435⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4866 u76 76) u124 124),(R (R Z5586 u93 93) u124 124)⟩⟩,⟨⟨⟨Z289,(R (R Z5812 u117 117) u124 124),Z289,Z289⟩,Z1726,Z3569,(R Z5037 u115 115)⟩,⟨⟨Z695,(R (R (R Z6811 u4 4) u19 19) u35 35),Z695,Z695⟩,(R u121 Z2125 121),(R (R Z4044 u76 76) u124 124),Z5341⟩,⟨Z1105,Z2439,(R Z4750 u76 76),Z5487⟩,⟨Z1379,(R u126 (R u121 Z2997 121) 126),(R (R Z4903 u76 76) u124 124),(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5859 u114 114) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1902,Z3707,(R Z5206 u124 124)⟩,⟨⟨(R u65 Z851 65),Z7056,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2210 u35 35) u44 44),(R u3 Z4221 3),(R Z5367 u114 114)⟩,⟨(R u71 Z1175 71),(R (R Z2584 u52 52) u58 58),(R (R Z4793 u76 76) u114 114),(R (R Z5515 u93 93) u114 114)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4946 u114 114),(R (R Z5657 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5728 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1600 u79 79) u93 93),(R (R Z3234 u61 61) u64 64),Z4983⟩,⟨⟨Z473,(R Z6052 u19 19),Z473,Z473⟩,(R u71 Z2010 71),Z3835,(R Z5273 u117 117)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z7594 u19 19) u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R Z2320 u46 46) u61 61),(R (R u3 Z4453 3) u117 117),(R Z5414 u117 117)⟩,⟨(R u57 Z1239 57),(R (R Z2877 u115 115) u117 117),(R (R (R Z4845 u76 76) u100 100) u117 117),(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5777 u114 114) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1658 u80 80),Z3337,(R Z5017 u117 117)⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u15 15),(R Z6408 u19 19),(R (R (R Z621 u5 5) u9 9) u15 15),(R (R (R Z621 u5 5) u9 9) u15 15)⟩,(R u120 Z2072 120),Z3886,Z5318⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2396,(R (R Z4716 u117 117) u124 124),(R (R Z5448 u100 100) u114 114)⟩,⟨Z1338,(R u121 Z2953 121),(R (R Z4879 u76 76) u117 117),(R Z5602 u114 114)⟩⟩,⟨⟨⟨Z293,(R (R Z5824 u114 114) u117 117),Z293,Z293⟩,(R (R Z1759 u100 100) u114 114),Z3575,(R (R Z5042 u114 114) u115 115)⟩,⟨⟨(R Z701 u80 80),(R Z6888 u19 19),(R Z701 u80 80),(R Z701 u80 80)⟩,Z2145,(R u3 Z4069 3),(R Z5346 u114 114)⟩,⟨(R Z1126 u118 118),(R Z2451 u79 79),(R Z4776 u76 76),(R (R Z5497 u114 114) u124 124)⟩,⟨Z1389,(R u57 Z3020 57),Z4929,(R Z5634 u117 117)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5871 u117 117) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1922 u117 117),Z3715,(R Z5224 u93 93)⟩,⟨⟨Z864,Z7083,Z864,Z864⟩,(R u108 Z2219 108),(R Z4248 u124 124),(R Z5377 u115 115)⟩,⟨Z1210,(R u54 Z2725 54),(R Z4798 u76 76),(R (R (R Z5526 u93 93) u100 100) u114 114)⟩,⟨(R u126 Z1539 126),(R u126 (R u121 Z3151 121) 126),Z4951,(R (R Z5674 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5739 u114 114) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1606,Z3257,Z4990⟩,⟨⟨Z486,(R Z6192 u11 11),Z486,Z486⟩,(R u71 Z2018 71),Z3859,(R Z5288 u117 117)⟩,⟨(R u84 Z1007 84),Z2346,(R (R u3 Z4537 3) u117 117),(R Z5422 u93 93)⟩,⟨(R u121 Z1270 121),(R u120 (R u116 Z2921 116) 120),(R (R Z4853 u76 76) u114 114),(R (R (R Z5572 u93 93) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5791 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1695 65),Z3447,(R Z5023 u114 114)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6472,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u57 Z2089 57),(R (R u3 Z3985 3) u76 76),Z5326⟩,⟨(R (R Z1075 u93 93) u117 117),Z2407,(R Z4735 u76 76),(R Z5460 u117 117)⟩,⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R u121 Z2957 121),(R (R Z4887 u76 76) u124 124),Z5609⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5833 u117 117) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1813 u67 67) u100 100),Z3593,(R (R Z5047 u115 115) u117 117)⟩,⟨⟨(R u16 Z770 16),(R Z6901 u11 11),(R u16 Z770 16),(R u16 Z770 16)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R u3 Z4105 3) u117 117),Z5351⟩,⟨(R u71 Z1161 71),(R u108 Z2485 108),(R Z4784 u76 76),(R (R Z5504 u117 117) u124 124)⟩,⟨Z1393,(R u57 Z3030 57),Z4937,(R (R Z5639 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5968 u4 4),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1951,Z3735,(R Z5241 u114 114)⟩,⟨⟨(R u84 Z901 84),(R Z7118 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u108 Z2224 108),(R Z4292 u114 114),(R Z5384 u114 114)⟩,⟨(R u120 Z1217 120),Z2735,(R (R Z4816 u76 76) u93 93),(R Z5535 u93 93)⟩,⟨(R u126 Z1545 126),(R u126 Z3199 126),(R Z4962 u117 117),(R (R Z5687 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5749 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1634,Z3261,Z5004⟩,⟨⟨(R Z490 u76 76),Z6240,(R Z490 u76 76),(R Z490 u76 76)⟩,Z2030,Z3863,(R (R Z5299 u114 114) u117 117)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u126 Z2382 126),(R Z4608 u117 117),(R (R Z5427 u93 93) u117 117)⟩,⟨Z1288,(R u57 Z2941 57),(R Z4860 u76 76),(R (R (R Z5577 u93 93) u115 115) u117 117)⟩⟩,⟨⟨⟨Z285,(R (R Z5803 u114 114) u117 117),Z285,Z285⟩,(R u65 Z1704 65),Z3546,(R Z5032 u117 117)⟩,⟨⟨(R u16 Z663 16),(R (R Z6752 u4 4) u11 11),(R u16 Z663 16),(R u16 Z663 16)⟩,(R u121 Z2117 121),(R Z4012 u76 76),(R (R Z5334 u93 93) u114 114)⟩,⟨Z1082,Z2430,(R (R Z4745 u76 76) u114 114),Z5472⟩,⟨Z1372,(R u121 Z2961 121),(R (R Z4893 u76 76) u114 114),Z5616⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5848 u117 117) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1817 u67 67) u115 115),Z3616,Z5197⟩,⟨⟨(R u65 Z843 65),(R (R Z6961 u19 19) u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z2175 108),Z4196,(R (R Z5361 u100 100) u124 124)⟩,⟨(R u71 Z1169 71),(R u57 Z2518 57),(R Z4788 u76 76),(R Z5510 u93 93)⟩,⟨(R u84 Z1431 84),(R u57 Z3034 57),Z4941,(R (R Z5648 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z5992 u4 4) u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1965,Z3760,Z5258⟩,⟨⟨(R u84 Z945 84),(R (R (R Z7217 u11 11) u19 19) u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u3 Z4353 3) u117 117),(R Z5395 u124 124)⟩,⟨Z1222,(R u62 (R u54 Z2789 54) 62),(R (R (R Z4824 u76 76) u93 93) u124 124),(R (R Z5545 u93 93) u114 114)⟩,⟨Z1554,(R u126 Z3205 126),(R Z4969 u93 93),(R (R (R Z5694 u100 100) u114 114) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5711 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1586,Z3231,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨Z453,(R Z6012 u4 4),Z453,Z453⟩,(R Z1975 u118 118),Z3824,(R Z5266 u124 124)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z7589 u19 19) u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2310,(R (R (R u3 Z4405 3) u93 93) u117 117),(R Z5407 u114 114)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R Z4836 u76 76) u124 124),(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5770 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1655 u80 80),(R u126 (R u120 Z3305 120) 126),Z5013⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z6260,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R u120 Z2064 120),Z3881,Z5314⟩,⟨(R u84 Z1017 84),(R u126 Z2391 126),(R (R Z4680 u114 114) u117 117),(R Z5437 u114 114)⟩,⟨Z1326,(R u121 Z2949 121),(R Z4867 u76 76),(R (R Z5592 u100 100) u114 114)⟩⟩,⟨⟨⟨Z290,(R Z5817 u114 114),Z290,Z290⟩,Z1729,Z3570,(R Z5038 u117 117)⟩,⟨⟨Z696,(R (R Z6839 u4 4) u28 28),Z696,Z696⟩,(R u121 Z2126 121),Z4056,Z5342⟩,⟨Z1119,Z2441,(R Z4768 u76 76),(R Z5488 u114 114)⟩,⟨Z1384,(R u126 (R u121 Z2998 121) 126),Z4921,(R Z5630 u124 124)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z5862 u114 114) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1908,Z3708,(R Z5216 u114 114)⟩,⟨⟨(R u65 Z853 65),Z7057,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2212 u11 11) u44 44),Z4224,(R Z5369 u117 117)⟩,⟨Z1177,(R (R Z2634 u35 35) u52 52),(R (R Z4794 u76 76) u115 115),(R (R Z5517 u93 93) u117 117)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4947 u115 115),(R (R Z5659 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5732 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1602 u79 79) u93 93),Z3247,(R Z4985 u114 114)⟩,⟨⟨Z476,Z6080,Z476,Z476⟩,(R u71 Z2012 71),Z3837,(R Z5279 u114 114)⟩,⟨⟨(R u84 Z1004 84),(R Z7633 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2342,(R (R u3 Z4461 3) u124 124),(R Z5417 u124 124)⟩,⟨(R u57 Z1242 57),(R u120 (R u116 Z2910 116) 120),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z5565 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R Z5778 u114 114),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,(R u65 Z1689 65),Z3339,(R Z5019 u124 124)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z6424 u19 19) u35 35),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R u120 Z2076 120),(R (R u3 Z3973 3) u76 76),(R Z5321 u114 114)⟩,⟨(R Z1072 u117 117),Z2401,(R Z4720 u117 117),(R (R Z5450 u100 100) u117 117)⟩,⟨Z1339,(R u121 Z2954 121),(R (R Z4881 u76 76) u124 124),(R Z5604 u117 117)⟩⟩,⟨⟨⟨Z294,(R (R Z5826 u114 114) u124 124),Z294,Z294⟩,(R (R Z1761 u100 100) u114 114),Z3579,(R (R Z5043 u114 114) u117 117)⟩,⟨⟨(R Z702 u80 80),Z6889,(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),(R u3 Z4081 3),(R Z5347 u115 115)⟩,⟨(R Z1127 u118 118),Z2454,(R (R Z4778 u76 76) u114 114),(R Z5498 u114 114)⟩,⟨Z1390,(R u57 Z3021 57),(R Z4931 u114 114),(R Z5636 u124 124)⟩⟩,⟨⟨⟨(R Z386 u80 80),(R Z5956 u4 4),(R Z386 u80 80),(R Z386 u80 80)⟩,(R Z1923 u117 117),Z3716,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨Z882,Z7084,Z882,Z882⟩,(R u108 Z2220 108),(R Z4260 u93 93),(R Z5378 u117 117)⟩,⟨(R u120 Z1212 120),(R u54 Z2726 54),(R (R Z4807 u76 76) u114 114),(R (R (R Z5528 u93 93) u100 100) u117 117)⟩,⟨(R u126 Z1541 126),(R u126 (R u121 Z3156 121) 126),Z4953,(R (R Z5676 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5741 u114 114) u124 124),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u16 Z1614 16),Z3258,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R Z487 u76 76),(R Z6200 u11 11),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u71 Z2019 71),Z3860,(R Z5292 u114 114)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2347,(R Z4540 u117 117),(R Z5423 u93 93)⟩,⟨(R u121 Z1276 121),(R u120 (R u116 Z2923 116) 120),(R (R Z4855 u76 76) u117 117),(R (R (R Z5573 u93 93) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5794 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1698 65),Z3454,(R Z5025 u117 117)⟩,⟨⟨Z652,Z6512,Z652,Z652⟩,(R u57 Z2095 57),(R Z3988 u76 76),(R Z5327 u93 93)⟩,⟨Z1076,Z2413,(R (R Z4737 u76 76) u93 93),Z5463⟩,⟨Z1368,(R u121 Z2958 121),(R Z4888 u76 76),(R Z5611 u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5834 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1814 u67 67) u100 100) u115 115),Z3596,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R u16 Z771 16),Z6920,(R u16 Z771 16),(R u16 Z771 16)⟩,(R u108 Z2164 108),(R Z4108 u117 117),(R Z5352 u100 100)⟩,⟨(R u71 Z1163 71),(R Z2504 u80 80),(R (R Z4785 u76 76) u93 93),(R Z5505 u117 117)⟩,⟨Z1421,(R u57 Z3031 57),(R Z4938 u93 93),(R (R Z5641 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5980 u4 4) u19 19),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1954,Z3737,(R Z5243 u117 117)⟩,⟨⟨(R u84 Z902 84),(R Z7128 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u108 Z2225 108),(R Z4300 u117 117),(R Z5386 u117 117)⟩,⟨(R u84 Z1219 84),(R u62 (R u54 Z2777 54) 62),(R (R Z4819 u76 76) u93 93),(R (R Z5536 u93 93) u114 114)⟩,⟨(R u126 Z1546 126),(R u126 Z3200 126),Z4965,(R (R Z5689 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5759 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1639,(R u126 (R u120 Z3292 120) 126),(R Z5006 u114 114)⟩,⟨⟨(R Z492 u76 76),(R Z6244 u19 19),(R Z492 u76 76),(R Z492 u76 76)⟩,Z2041,Z3864,(R (R Z5301 u114 114) u124 124)⟩,⟨(R u84 Z1013 84),(R u126 Z2384 126),(R Z4616 u124 124),(R (R Z5429 u93 93) u124 124)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2945 57),(R (R Z4862 u76 76) u114 114),(R (R (R Z5579 u93 93) u115 115) u124 124)⟩⟩,⟨⟨⟨Z286,(R (R Z5805 u114 114) u124 124),Z286,Z286⟩,Z1706,Z3563,(R Z5034 u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z6754 u4 4) u11 11) u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u121 Z2119 121),(R (R u3 Z4021 3) u76 76),(R (R Z5336 u93 93) u117 117)⟩,⟨(R u54 Z1083 54),Z2433,(R (R Z4746 u76 76) u115 115),(R Z5476 u115 115)⟩,⟨Z1373,(R u121 Z2962 121),(R (R (R Z4894 u76 76) u115 115) u117 117),(R Z5619 u114 114)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1879,Z3619,Z5198⟩,⟨⟨(R u65 Z845 65),(R Z6972 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u108 Z2177 108),(R Z4200 u93 93),Z5364⟩,⟨(R u71 Z1171 71),(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z4789 u76 76),(R Z5511 u93 93)⟩,⟨(R (R Z1443 u76 76) u124 124),(R u121 Z3056 121),Z4942,(R Z5649 u117 117)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5996 u4 4),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1968,Z3762,Z5259⟩,⟨⟨(R u84 Z948 84),(R (R Z7248 u11 11) u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z4356 u117 117),(R Z5397 u114 114)⟩,⟨(R u120 Z1223 120),(R u62 (R u54 Z2790 54) 62),(R Z4828 u76 76),(R (R Z5547 u93 93) u117 117)⟩,⟨Z1557,(R u126 Z3206 126),(R Z4971 u93 93),(R (R (R Z5696 u100 100) u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5719 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1588,(R (R Z3232 u61 61) u64 64),Z4980⟩,⟨⟨Z456,(R Z6020 u4 4),Z456,Z456⟩,(R Z1976 u118 118),Z3830,Z5267⟩,⟨⟨(R u84 Z1001 84),(R (R (R Z7590 u19 19) u28 28) u35 35),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z2316 u46 46) u61 61),(R (R Z4408 u93 93) u117 117),(R (R Z5408 u115 115) u117 117)⟩,⟨(R u120 Z1228 120),(R u120 Z2859 120),(R Z4837 u76 76),(R (R Z5560 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5774 u114 114) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1656 u80 80),(R u126 Z3306 126),(R Z5015 u114 114)⟩,⟨⟨Z599,Z6356,Z599,Z599⟩,(R u120 Z2070 120),Z3882,Z5316⟩,⟨Z1023,(R u126 Z2393 126),(R (R Z4688 u114 114) u124 124),(R Z5439 u117 117)⟩,⟨Z1336,(R u121 Z2950 121),(R (R Z4872 u76 76) u117 117),(R (R Z5594 u100 100) u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5818 u115 115),Z291,Z291⟩,Z1743,Z3572,(R Z5040 u124 124)⟩,⟨⟨(R Z699 u80 80),(R (R (R Z6841 u4 4) u28 28) u35 35),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u121 Z2128 121),Z4060,Z5344⟩,⟨(R Z1124 u118 118),Z2444,(R Z4773 u76 76),(R (R Z5494 u114 114) u115 115)⟩,⟨Z1386,Z3018,Z4926,Z5631⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1920 u117 117),Z3710,(R Z5218 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z7058 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2213 u11 11) u35 35) u44 44),(R (R u3 Z4237 3) u117 117),Z5372⟩,⟨Z1182,(R (R Z2635 u19 19) u52 52),(R (R Z4795 u76 76) u117 117),(R (R Z5519 u93 93) u124 124)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4948 u117 117),(R (R Z5666 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5736 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1603 u79 79) u93 93),Z3255,(R Z4987 u117 117)⟩,⟨⟨Z484,(R (R Z6184 u11 11) u19 19),Z484,Z484⟩,(R u71 Z2013 71),Z3840,(R Z5281 u117 117)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z7646 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2344,(R (R (R u3 Z4497 3) u100 100) u117 117),(R Z5418 u93 93)⟩,⟨(R u57 Z1248 57),(R u120 (R u116 Z2911 116) 120),(R Z4851 u76 76),(R (R Z5566 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5784 u117 117) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1692 65),Z3341,Z5020⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z6428 u19 19),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,Z2083,(R Z3976 u76 76),(R Z5322 u115 115)⟩,⟨(R (R Z1073 u93 93) u117 117),Z2402,(R Z4732 u124 124),Z5456⟩,⟨(R (R Z1363 u19 19) u28 28),(R u121 Z2955 121),(R (R Z4883 u76 76) u114 114),(R Z5606 u124 124)⟩⟩,⟨⟨⟨Z295,(R Z5827 u114 114),Z295,Z295⟩,(R (R Z1762 u100 100) u114 114),Z3589,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z703,(R Z6891 u28 28),Z703,Z703⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z4084,(R Z5348 u117 117)⟩,⟨(R Z1128 u118 118),(R u16 Z2463 16),(R (R Z4780 u76 76) u117 117),(R (R Z5499 u115 115) u117 117)⟩,⟨Z1391,(R u57 Z3022 57),(R Z4933 u117 117),Z5637⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5962 u4 4) u11 11),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1924,Z3722,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u84 Z891 84),Z7107,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u108 Z2221 108),Z4276,(R Z5380 u124 124)⟩,⟨(R u84 Z1213 84),(R u54 Z2729 54),(R (R Z4809 u76 76) u117 117),(R Z5532 u93 93)⟩,⟨(R u126 Z1542 126),(R u126 Z3195 126),(R Z4954 u100 100),(R (R Z5681 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5742 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3259,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R Z488 u76 76),(R (R Z6208 u11 11) u35 35),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u71 Z2022 71),Z3861,(R Z5294 u117 117)⟩,⟨(R u84 Z1010 84),(R u126 Z2377 126),(R Z4576 u117 117),(R (R Z5425 u93 93) u114 114)⟩,⟨(R u121 Z1277 121),(R u120 (R Z2928 u118 118) 120),(R (R Z4857 u76 76) u124 124),(R (R (R Z5575 u93 93) u114 114) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5796 u114 114),Z247,Z247⟩,(R u65 Z1701 65),Z3456,(R Z5030 u114 114)⟩,⟨⟨(R u16 Z653 16),(R Z6536 u28 28),(R u16 Z653 16),(R u16 Z653 16)⟩,(R u121 Z2112 121),(R (R Z3996 u76 76) u93 93),(R Z5329 u93 93)⟩,⟨Z1077,Z2428,(R Z4738 u76 76),(R Z5467 u114 114)⟩,⟨Z1369,(R u121 Z2959 121),(R (R (R Z4890 u76 76) u114 114) u117 117),(R Z5613 u117 117)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5839 u114 114) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1815 u67 67) u100 100) u115 115),Z3613,(R Z5053 u117 117)⟩,⟨⟨(R u16 Z774 16),(R Z6922 u28 28),(R u16 Z774 16),(R u16 Z774 16)⟩,Z2171,(R Z4116 u124 124),(R Z5353 u100 100)⟩,⟨(R u71 Z1165 71),(R u57 Z2509 57),(R Z4786 u76 76),(R Z5508 u124 124)⟩,⟨(R u84 Z1422 84),(R u57 Z3032 57),Z4939,(R Z5642 u114 114)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5984 u4 4),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1957,Z3756,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R u84 Z904 84),(R Z7129 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2241,(R Z4308 u124 124),(R Z5391 u114 114)⟩,⟨(R u84 Z1220 84),(R u62 (R u54 Z2780 54) 62),(R (R (R Z4820 u76 76) u93 93) u114 114),(R (R Z5538 u93 93) u117 117)⟩,⟨(R Z1547 u93 93),(R u126 Z3202 126),(R Z4966 u93 93),(R (R Z5691 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5763 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1641,(R u126 Z3293 126),(R Z5008 u117 117)⟩,⟨⟨Z535,Z6248,Z535,Z535⟩,(R (R (R Z2054 u8 8) u39 39) u56 56),Z3868,(R Z5302 u114 114)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u126 Z2386 126),(R Z4632 u115 115),(R Z5430 u93 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2946 57),(R (R Z4863 u76 76) u115 115),(R (R (R Z5582 u93 93) u117 117) u124 124)⟩⟩,⟨⟨⟨Z287,(R Z5806 u114 114),Z287,Z287⟩,Z1712,Z3564,Z5035⟩,⟨⟨Z683,(R (R (R Z6757 u4 4) u11 11) u35 35),Z683,Z683⟩,(R u121 Z2121 121),(R (R (R u3 Z4025 3) u76 76) u114 114),(R (R Z5338 u93 93) u124 124)⟩,⟨(R u54 Z1086 54),Z2435,(R (R Z4747 u76 76) u117 117),(R Z5482 u114 114)⟩,⟨Z1375,(R u121 Z2963 121),(R (R (R Z4899 u76 76) u117 117) u124 124),(R Z5621 u117 117)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5856 u114 114) u115 115),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,Z1898,Z3620,(R Z5202 u114 114)⟩,⟨⟨(R u65 Z847 65),(R (R Z7043 u11 11) u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2187,Z4212,Z5365⟩,⟨(R u71 Z1172 71),(R u54 Z2567 54),(R Z4791 u76 76),(R Z5513 u93 93)⟩,⟨Z1458,(R u121 Z3057 121),Z4944,(R Z5652 u124 124)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z6002 u4 4) u35 35),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1971 u118 118),Z3763,Z5260⟩,⟨⟨(R (R Z969 u67 67) u115 115),(R (R Z7491 u19 19) u28 28),(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z4364 u124 124),(R Z5399 u117 117)⟩,⟨(R u120 Z1224 120),(R u62 (R u54 Z2792 54) 62),(R Z4830 u76 76),(R Z5550 u93 93)⟩,⟨Z1560,(R u126 Z3209 126),(R Z4972 u93 93),(R (R Z5697 u100 100) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16704 ok16704)
