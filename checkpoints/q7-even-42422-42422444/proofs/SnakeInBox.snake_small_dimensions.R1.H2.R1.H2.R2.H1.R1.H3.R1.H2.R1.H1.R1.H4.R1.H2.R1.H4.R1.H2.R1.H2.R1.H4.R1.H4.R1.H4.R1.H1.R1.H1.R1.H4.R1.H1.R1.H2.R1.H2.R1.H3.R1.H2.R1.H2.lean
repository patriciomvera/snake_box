import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s30733 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116558702215175) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1144040760733057126) (lf 11476983971) (lf 11476983971)) (node (lf 12248998395249496195084) (lf 1103490771497566246) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 202317723713616) (lf 118759605174308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 614411) (lf 126450682920971) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 136352327729238) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 6124985639985762959368) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521802424) (lf 1071978769453793374) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812111379) (lf 12886311068) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 8855473099850629562452) (lf 30239992635415) (lf 30239992635415)) (node (lf 9371954918371161129118) (lf 8191246156226359771144) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211553)) (node (node (lf 8043492070650799079562) (lf 1117021360918298730) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272032) (lf 1103478674856214536) (lf 106115624272032) (lf 106115624272032)) (node (lf 136905372803303) (lf 8191237155624174780436) (lf 136905372803303) (lf 136905372803303)) (lf 3408225))) (node (node (node (lf 1335431) (lf 12886310923) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1053942375476985910) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 1103503966308384816) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 972885282792177702) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 253969) (lf 1053958868151468043) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1080992566315188330) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 7305604282303086018568) (lf 16711950553) (lf 16711950553)) (node (lf 140204243271902) (lf 1044949476047454278) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14295408787) (lf 1035927980323160118) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 1080987063388209238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890961617) (lf 6272559594774731063308) (lf 123709890961617) (lf 123709890961617)) (lf 3244337)) (node (node (lf 6375612447) (lf 12886310988) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 134705744805900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307900137643) (lf 7305658333195195957270) (lf 130307900137643) (lf 130307900137643)) (lf 3391851))) (node (node (node (lf 4630618117) (lf 100061329932299) (lf 4630618117) (lf 4630618117)) (node (lf 15637815461) (lf 9371954895824997842998) (lf 15637815461) (lf 15637815461)) (node (lf 6510223377) (lf 134704671522884) (lf 6510223377) (lf 6510223377)) (node (lf 2023603) (lf 7674728336952530599984) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 139646433148939) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 131948912230476) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253867210) (lf 7674593206973476683784) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707)) (node (node (lf 14563860629) (lf 119857237147724) (lf 14563860629) (lf 14563860629)) (node (lf 12752142506) (lf 9150593986731289870426) (lf 12752142506) (lf 12752142506)) (node (lf 15772475619) (lf 7674539165976971395084) (lf 15772475619) (lf 15772475619)) (lf 3293511)) (node (node (lf 14966841503) (lf 131952938975308) (lf 14966841503) (lf 14966841503)) (node (lf 5839118407) (lf 134704671146006) (lf 5839118407) (lf 5839118407)) (node (lf 69826572574827) (lf 972891878788300822) (lf 69826572574827) (lf 69826572574827)) (lf 3506547))) (node (node (node (lf 73735) (lf 126456723202150) (lf 73735) (lf 73735)) (node (lf 10994736874783047434250) (lf 131954281152588) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107586579) (lf 16443572440) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 999906881764573252) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1080990361923141643) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 1117024657037197388) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364451415) (lf 127555697967112) (lf 69825364451415) (lf 69825364451415)) (lf 3326223)) (node (node (lf 828750302433935496) (lf 136349911810134) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 140200686117039) (lf 9372026976508780085344) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400238163494748198) (lf 7674521155976508391444) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424597)) (node (node (lf 123708011454621) (lf 136350985551958) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979623499) (lf 1103512761327796256) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735727) (lf 7305703374689027883040) (lf 140203907735727) (lf 140203907735727)) (lf 3473791)))) (node (node (node (node (lf 286731) (lf 123155772080135) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1117024660526923888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920055308) (lf 1103503965637296166) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192107241) (lf 828755801064947750) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1663115) (lf 136347495530507) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 1053962172457893978) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 7305577260705321746440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 8191291221909447508030) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 119858311430234) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 9371999948313946046548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 1044949471886704648) (lf 53332689952801) (lf 53332689952801)) (lf 3162407)) (node (node (lf 121506572230797) (lf 1144050655263965304) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 1103490769484300296) (lf 4765294659) (lf 4765294659)) (node (lf 136355549880550) (lf 8191246162823429537812) (lf 136355549880550) (lf 136355549880550)) (lf 3514795))) (node (node (node (lf 1597579) (lf 11543830614) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 9150539923744552026166) (lf 11879637157) (lf 11879637157)) (node (lf 13893198023) (lf 134703463465030) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 8191246172719034187814) (lf 974931) (lf 974931))) (node (node (lf 385031) (lf 1144030862041055243) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 1144050657679884408) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 7231844327605877866504) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148553160883421374) (lf 1044957172628963398) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14295408773) (lf 1144014371380248630) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 1080990361923141718) (lf 136902151184567) (lf 136902151184567)) (node (lf 1013431976714764496) (lf 7231790286609372577804) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473717)) (node (node (lf 4228112407) (lf 123158188621920) (lf 4228112407) (lf 4228112407)) (node (lf 5167947843) (lf 1103478675661520916) (lf 5167947843) (lf 5167947843)) (node (lf 129207851638955) (lf 936849887629803542) (lf 129207851638955) (lf 129207851638955)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1053942377691824182) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 8855491097756464660534) (lf 12416589961) (lf 12416589961)) (node (lf 131956429430990) (lf 1103492972668338246) (lf 131956429430990) (lf 131956429430990)) (node (lf 1108019663920054450) (lf 972886382974910512) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433759) (lf 1117012562409111563) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 1035947767908483148) (lf 16174686383) (lf 16174686383)) (node (lf 15101305051) (lf 7305676339897124077576) (lf 15101305051) (lf 15101305051)) (lf 3260681)) (node (node (lf 14563860617) (lf 131951865233484) (lf 14563860617) (lf 14563860617)) (node (lf 104465551409306) (lf 9150639022727563657306) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772442787) (lf 7453250294686092181516) (lf 15772442787) (lf 15772442787)) (lf 3490121)) (node (node (lf 1297089471455674384) (lf 981901278542774356) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1035941177349128326) (lf 1103478676064174106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833871) (lf 828753601236353050) (lf 61030076833871) (lf 61030076833871)) (lf 3424633))) (node (node (node (lf 1122439) (lf 131954281152523) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 981901279884951636) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 134706148212846) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 118760544862278) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1144040758250029158) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 1080980466318360660) (lf 3691405347) (lf 3691405347)) (node (lf 105785658228184424395685918) (lf 972881982243979272) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162391)) (node (node (lf 972878685320429704) (lf 1080983767806247002) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 17114325175) (lf 9150666050922397696102) (lf 17114325175) (lf 17114325175)) (node (lf 135805726957799) (lf 7231871355800711905300) (lf 135805726957799) (lf 135805726957799)) (lf 3408215)) (node (node (lf 123708011454609) (lf 1053962171115716698) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410416439491) (lf 1103486373316771876) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773485263) (lf 118759605141536) (lf 140203773485263) (lf 140203773485263)) (lf 9060319243)))) (node (node (node (node (lf 548899) (lf 126454307283046) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 954868686333313078) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 134705745051690) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 891813892429758502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95117487743109) (lf 116554004594699) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 1035951072483262560) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1044916486537379848) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 7674755369545411149892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 131952939335792) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 1008926169741606998) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401457250336) (lf 1071975467697684488) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309863)) (node (node (lf 990879889489084564) (lf 100067101556790) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 1103503963624030216) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 1044949472692011028) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 128654404042763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 1080963973643943990) (lf 12416589991) (lf 12416589991)) (node (lf 16040714439) (lf 134705074077790) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 936849888971980842) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 126452897726550) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1053958868151468108) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 1044923083607244808) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 1044957172897398858) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 119859653607514) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581241) (lf 1117021358502264918) (lf 1581241) (lf 1581241)) (node (lf 1013430876934635680) (lf 972858892767887372) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244351)) (node (node (lf 10805829783) (lf 136352328155256) (lf 10805829783) (lf 10805829783)) (node (lf 5704884293) (lf 1103490770289606676) (lf 5704884293) (lf 5704884293)) (node (lf 1062978719843958954) (lf 7305793441184017317910) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 116561118134283) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 9372026953419035902006) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1080987069898670224) (lf 134705745281094) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 936853188446388286) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 1035951068926492768) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 1144034160575987788) (lf 16174686381) (lf 16174686381)) (node (lf 15101304989) (lf 7305703361494888349704) (lf 15101304989) (lf 15101304989)) (lf 3244301)) (node (node (lf 14563942549) (lf 1008922875233304660) (lf 14563942549) (lf 14563942549)) (node (lf 1432179319744348190) (lf 9372063002007264231514) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 23891558436) (lf 936849886958714892) (lf 23891558436) (lf 23891558436)) (lf 3375437)) (node (node (lf 123705863954589) (lf 1080980470345105492) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436399685) (lf 1103473178908606496) (lf 5436399685) (lf 5436399685)) (node (lf 110621361578709332567638062) (lf 882806692369694746) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3539321))) (node (node (node (lf 1122313) (lf 139650862661643) (lf 1122313) (lf 1122313)) (node (lf 15771984035) (lf 1080980471687282772) (lf 15771984035) (lf 15771984035)) (node (lf 46734814781461) (lf 7231754255613330292744) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 936859785516154954) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456905) (lf 1117021359509012586) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 9150566961834990714964) (lf 1466531) (lf 1466531)) (node (lf 123710025195679) (lf 7674728314962298044424) (lf 123710025195679) (lf 123710025195679)) (lf 3293463)) (node (node (lf 10404368998033136959498) (lf 1053965468576858208) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551833759) (lf 9372063010803357253738) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108608413863) (lf 882806691967041556) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 6644080675) (lf 1035951071141085280) (lf 6644080675) (lf 6644080675)) (node (lf 1053962173398212746) (lf 134704671260708) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9372026984762366017742) (lf 7674728328156437577760) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 126452897726475)))) (node (node (node (node (lf 1204357) (lf 136349911965816) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1035933479626129462) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 1103490772168654896) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 999900283486847014) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 702640716170477700) (lf 1008922871206674443) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 1053968769527660646) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 7674521149379438624776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884026638398) (lf 999917877686157380) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1220629) (lf 100066027733046) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1117012562409111638) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (lf 3244331)) (node (node (lf 1302559) (lf 1053942379906416694) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1103466580496564236) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164155175485482) (lf 1044957169273520148) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 139649520484363) (lf 2483101701) (lf 2483101701)) (node (lf 15637880999) (lf 9150566945342316298294) (lf 15637880999) (lf 15637880999)) (node (lf 6510223437) (lf 134705745215550) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 1044957170749915178) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 128649974693899) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 119852807929932) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 1044925282630533128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 8781650092559614853200) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 136352328024184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819259563) (lf 1144050653250650198) (lf 12819259563) (lf 12819259563)) (node (lf 811075) (lf 6272586616372495335436) (lf 811075) (lf 811075)) (lf 3162439)) (node (node (lf 12819095707) (lf 119858310889548) (lf 12819095707) (lf 12819095707)) (node (lf 116561454579844) (lf 1103473178237517846) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177901) (lf 7674737329858134196246) (lf 16175177901) (lf 16175177901)) (lf 3506545))) (node (node (node (lf 13221666949) (lf 119859653066763) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432230536) (lf 119859653066828) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6107603027) (lf 1103512764146368586) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 891820490707484740) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 1117015860944044043) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 1117019159478976588) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701915) (lf 891813890416492552) (lf 69825498701915) (lf 69825498701915)) (lf 3211535)) (node (node (lf 12416458889) (lf 1144030864054665300) (lf 12416458889) (lf 12416458889)) (node (lf 12953575583) (lf 9371981940512506298464) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 8191264172823892541452) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 12953329821) (lf 123156845822038) (lf 12953329821) (lf 12953329821)) (node (lf 180325276237892) (lf 1103490771094913056) (lf 180325276237892) (lf 180325276237892)) (node (lf 132507192090831) (lf 7231871362397781671968) (lf 132507192090831) (lf 132507192090831)) (lf 3359103))) (node (node (node (lf 1138699) (lf 119852807847947) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 123158187999318) (lf 130304007577771) (lf 130304007577771)) (node (lf 186922681532436) (lf 972854494452875272) (lf 186922681532436) (lf 186922681532436)) (node (lf 136905775456473) (lf 1071971072872398928) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027202705) (lf 1144046255204073483) (lf 14027202705) (lf 14027202705)) (node (lf 3422855189) (lf 8855446078252865290324) (lf 3422855189) (lf 3422855189)) (node (lf 140202699612319) (lf 8781532959386884407304) (lf 140202699612319) (lf 140202699612319)) (lf 3244315)) (node (node (lf 120407060603027) (lf 1053968767111741542) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 1103464381204840456) (lf 106115691323553) (lf 106115691323553)) (node (lf 8781695141208057757862) (lf 7674701299961603538964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244383)) (node (node (lf 11208532131) (lf 1144037462198173792) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1103478676869480486) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762097385646) (lf 972886381901168672) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 11544002699))))) (node (node (node (node (node (lf 155653) (lf 116558702215179) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1080992564973011050) (lf 12013854883) (lf 12013854883)) (node (lf 12248998395249496195084) (lf 1103492970520854566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 202317723713584) (lf 972886382169604132) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1155211) (lf 128649974611979) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 139650862661718) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 828743704423596040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9187586568371679461560) (lf 1044942878440718398) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3422724115) (lf 11544002636) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 9371981933915436531796) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621381278) (lf 1044943974328483848) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244321)) (node (node (lf 88521223397525) (lf 1144042958682570858) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 134702523547656) (lf 106115624206496) (lf 106115624206496)) (node (lf 16175145191) (lf 1044942875622146068) (lf 16175145191) (lf 16175145191)) (lf 3440993))) (node (node (node (lf 1597575) (lf 11543347211) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 1080963973643862070) (lf 12282355879) (lf 12282355879)) (node (lf 14027448519) (lf 134705745100848) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367650955440) (lf 8191237165519779430438) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 385041) (lf 1117009263874179083) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 1117021363334217834) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007636) (lf 7674539163777948139528) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204243271870) (lf 999917877820375110) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 117108525670547) (lf 1053942378832674870) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1117015860944044118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890961569) (lf 6493920523659648335884) (lf 123709890961569) (lf 123709890961569)) (lf 3260721)) (node (node (lf 2080595991) (lf 116561118855252) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1103512759985618956) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 7305703369191469744150) (lf 131407411962059) (lf 131407411962059)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 1008906381149601846) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 8634112154473037873206) (lf 12416491657) (lf 12416491657)) (node (lf 101553901350691461298487312) (lf 1103503967650562116) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 972885283463266352) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 1008926169741606923) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 136347495612492) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867162) (lf 972868788104249352) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178761)) (node (node (lf 10805764233) (lf 123155772080204) (lf 10805764233) (lf 10805764233)) (node (lf 12752142490) (lf 9371954915616207143002) (lf 12752142490) (lf 12752142490)) (node (lf 15504007363) (lf 7453205258689818394636) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 1318945) (lf 136350985551948) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 1103503964563554326) (lf 6912925767) (lf 6912925767)) (node (lf 62129856929839) (lf 8781587010278994346006) (lf 62129856929839) (lf 62129856929839)) (lf 3252619))) (node (node (node (lf 188423) (lf 126456722931723) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 136352327729228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 134706148081774) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 127556503666756) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 1117019160485757030) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1144050653250650188) (lf 1466419) (lf 1466419)) (node (lf 69825364451407) (lf 1071957875511640072) (lf 69825364451407) (lf 69825364451407)) (lf 3195157)) (node (node (lf 972865490509791368) (lf 139648446742614) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 140200686117023) (lf 9372063005305799114848) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563297027211302) (lf 7674566191972782178324) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473749)) (node (node (lf 12953329809) (lf 139649520484438) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 1103473179177041956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485287) (lf 882806692772347936) (lf 140203773485287) (lf 140203773485287)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 123155772399712) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1144046258291196016) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 134705745018918) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 828759099599880230) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 136348770959436) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 1080983770222166106) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 7674512142180183867400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 8781587032269226901566) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 123156846313568) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 9150666041026793046100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556818512) (lf 8781587002582412951560) (lf 193520556818512) (lf 193520556818512)) (lf 3211559)) (node (node (lf 88521223348365) (lf 105565331488822) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 1103492968507588616) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 1044943975133790228) (lf 1925227) (lf 1925227)) (lf 3375461))) (node (node (node (lf 1335443) (lf 119858310889483) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 981884780365398070) (lf 12416508069) (lf 12416508069)) (node (lf 14966972619) (lf 134703731900490) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 972891879862042662) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 119852807929867) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 981901273039798348) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275530) (lf 7305631303900850290696) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 1071984267951456326) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 12886179916) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515703) (lf 1117019159478976598) (lf 1515703) (lf 1515703)) (node (lf 1013431976714764448) (lf 7305577262904345001996) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522869)) (node (node (lf 6375596055) (lf 126456723505254) (lf 6375596055) (lf 6375596055)) (node (lf 5704884293) (lf 134702523645972) (lf 5704884293) (lf 5704884293)) (node (lf 1071986469458690250) (lf 118759605059606) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1116992771199516683) (lf 10000343173) (lf 10000343173)) (node (lf 15637881009) (lf 9150639002936354357302) (lf 15637881009) (lf 15637881009)) (node (lf 123159329751184) (lf 1103496271203270726) (lf 123159329751184) (lf 123159329751184)) (node (lf 2040053) (lf 8191246178216592326704) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 1144034160575987723) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 1053962166686400588) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853205) (lf 7674611221371986198536) (lf 14832853205) (lf 14832853205)) (lf 3293449)) (node (node (lf 14564139159) (lf 136349911810124) (lf 14564139159) (lf 14564139159)) (node (lf 1564735) (lf 9371999951612480929882) (lf 1564735) (lf 1564735)) (node (lf 1053968771877191842) (lf 828759097855049740) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3162443)) (node (node (lf 158336117121040) (lf 1008922876307046484) (lf 158336117121040) (lf 158336117121040)) (node (lf 126457193447558) (lf 1103486372645683226) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324303) (lf 7453250302382673575962) (lf 69826438324303) (lf 69826438324303)) (lf 3449251))) (node (node (node (lf 1237127) (lf 136352327852152) (lf 1237127) (lf 1237127)) (node (lf 15772000427) (lf 1008922877649223764) (lf 15772000427) (lf 15772000427)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 999907981276201030) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1144040757645852683) (lf 11879456909) (lf 11879456909)) (node (lf 1499315) (lf 1117009263874195540) (lf 1499315) (lf 1499315)) (node (lf 105785658223678075989245982) (lf 1044939576281907208) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211543)) (node (node (lf 972878685320413320) (lf 1117012564825276506) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 17114325167) (lf 9372026979807314968678) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 7674593213570546450452) (lf 131407277777095) (lf 131407277777095)) (lf 3424599)) (node (node (lf 8265006124671624773776) (lf 1080983768879988826) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314768067) (lf 1103489671851704356) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485231) (lf 127555698163744) (lf 140203773485231) (lf 140203773485231)) (lf 116557292929035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126454307012619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 105565330784310) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 134702523875376) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 909828290939273254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95118293082253) (lf 981901273039798283) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 1053965470992777312) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907479) (lf 828744803935240200) (lf 65427317907479) (lf 65427317907479)) (node (lf 1720444884563640414) (lf 8191264203610218119236) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013756563) (lf 136350985846904) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1035947767908483158) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556703776) (lf 1044957168468213768) (lf 193520556703776) (lf 193520556703776)) (lf 3326247)) (node (node (lf 990879889489084556) (lf 981884785868357686) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 134705744773128) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 8781587009179482718228) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506533))) (node (node (node (lf 1089541) (lf 131952938975243) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 1116992771199778870) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 16443572408) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 118759605223466) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 126450683002891) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1080980466318344268) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287405265141786) (lf 828752500516749320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293443) (lf 999917878491463760) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 123158188490848) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 1144042956669141078) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 12819112095) (lf 139650863038590) (lf 12819112095) (lf 12819112095)) (node (lf 14228693186) (lf 134704671129620) (lf 14228693186) (lf 14228693186)) (node (lf 1071985919098699946) (lf 7674728322658879438870) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 116561118584916) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230564) (lf 9372062982216054931510) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 131956429430928) (lf 1103512763877933126) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147495) (lf 118760007991358) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 1053965465221333003) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1053965465221333068) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 7674638242969750470664) (lf 14832803997) (lf 14832803997)) (lf 3260685)) (node (node (lf 12416360585) (lf 1035944472997576788) (lf 12416360585) (lf 12416360585)) (node (lf 11732696719070564040734) (lf 8634112177562782056544) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 195719646969892) (lf 118759604977676) (lf 195719646969892) (lf 195719646969892)) (lf 3391821)) (node (node (lf 12953329823) (lf 1117009267364134996) (lf 12953329823) (lf 12953329823)) (node (lf 4765294601) (lf 1103478676466827296) (lf 4765294601) (lf 4765294601)) (node (lf 110621361578709332299202606) (lf 8191291202118238208026) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 116557292929100) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633859947400709554314) (lf 1117009268706312276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 186922681647172) (lf 7305541231908302716936) (lf 186922681647172) (lf 186922681647172)) (node (lf 25233924214) (lf 118761215950928) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940553) (lf 1117021358502264843) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 9371927890719907987540) (lf 1466515) (lf 1466515)) (node (lf 140202833862863) (lf 972885280778911752) (lf 140202833862863) (lf 140202833862863)) (lf 3326231)) (node (node (lf 10671595675) (lf 1080987066341130336) (lf 10671595675) (lf 10671595675)) (node (lf 9371810785588483047582) (lf 9372063014101892137072) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407143297191) (lf 891813891221798932) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 2886000675) (lf 1053965469650600032) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173196812426) (lf 1103503965503078436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9372026984762366017710) (lf 972885282389524512) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 136348502523915)))) (node (node (node (node (lf 1335429) (lf 139648446742535) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1053947878135644214) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 1103492971191943216) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 127555698212902) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 774698310208405636) (lf 1008922874092453972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 1080990367291932774) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 972859992011096072) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310388927) (lf 127557845942340) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704425491) (lf 954863187030343734) (lf 5704425491) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 1144034160575987798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 5903624713299868942348) (lf 123710025179345) (lf 123710025179345)) (lf 3309867)) (node (node (lf 2214846491) (lf 1080963977670688822) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245347) (lf 7305631311597431685142) (lf 131407546245347) (lf 131407546245347)) (lf 3424615))) (node (node (node (lf 4630585349) (lf 105565330522123) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 8486511180285328752694) (lf 15637733513) (lf 15637733513)) (node (lf 7583965261) (lf 1103490773510832196) (lf 7583965261) (lf 7583965261)) (node (lf 2007219) (lf 882806693846089776) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 136348502523990) (lf 1695889) (lf 1695889)) (node (lf 167129056133136) (lf 123151745466444) (lf 167129056133136) (lf 167129056133136)) (node (lf 122610245066907) (lf 828753600028393480) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 819742003734659206) (lf 139650862907518) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259547) (lf 8486511200076538052698) (lf 12819259547) (lf 12819259547)) (node (lf 811043) (lf 7231817308207136849932) (lf 811043) (lf 811043)) (lf 3211591)) (node (node (lf 14966579355) (lf 123156845822028) (lf 14966579355) (lf 14966579355)) (node (lf 116561454579844) (lf 1103478675795738646) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957302050988) (lf 972886381230080022) (lf 131957302050988) (lf 131957302050988)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 119859653468250) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432214152) (lf 123158187999308) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6107619411) (lf 134704671621200) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 909834889216999492) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731785) (lf 1117015862219309152) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 1144040757645852748) (lf 16174817457) (lf 16174817457)) (node (lf 53332690001999) (lf 936849886690279432) (lf 53332690001999) (lf 53332690001999)) (lf 3244303)) (node (node (lf 14563942537) (lf 123155772080214) (lf 14563942537) (lf 14563942537)) (node (lf 17114341567) (lf 9150639026026098540640) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 8781559983183671934988) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)) (node (node (lf 15100813469) (lf 126455380754518) (lf 15100813469) (lf 15100813469)) (node (lf 180324605132808) (lf 134704671227936) (lf 180324605132808) (lf 180324605132808)) (node (lf 132507192090799) (lf 7305658338692754096160) (lf 132507192090799) (lf 132507192090799)) (lf 3383707))) (node (node (node (lf 106507) (lf 119856096297036) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 126456722931798) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1044912088490803208) (lf 119311307530437) (lf 119311307530437)) (node (lf 136904835801273) (lf 122060287705182) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7674638256168252833928) (lf 1144050653250650123) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 303125) (lf 9150593983432754987092) (lf 303125) (lf 303125)) (node (lf 1144037465621479630) (lf 7453376393276635529224) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3277083)) (node (node (lf 14698127515) (lf 1080990364876013670) (lf 14698127515) (lf 14698127515)) (node (lf 106115288670369) (lf 1103469878763061256) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 7305793440084505690132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 11476967587) (lf 1053968768185483366) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 134702523793446) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372022478413690945710) (lf 1044943975939096608) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 12886179851))))) (node (node (node (node (node (lf 286725) (lf 10470088790) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1117021361992040554) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 1103496269055787046) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792661942320) (lf 8191246171619522560036) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1269899) (lf 131948912148491) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 1008926176184107098) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 7010429355525432049672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121530463204868280) (lf 1044943977952362558) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812127763) (lf 116559776546900) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 8855491114249139077204) (lf 65424633159703) (lf 65424633159703)) (node (lf 1144036915530023070) (lf 8781541966586139164680) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3277089)) (node (node (lf 88521223397517) (lf 1117024659453182064) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 1103486371437723656) (lf 106115221553312) (lf 106115221553312)) (node (lf 16712016103) (lf 7674737328758622568468) (lf 16712016103) (lf 16712016103)) (lf 3473761))) (node (node (node (lf 1204363) (lf 116559775956999) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 1116992771199696950) (lf 15503646887) (lf 15503646887)) (node (lf 14966989007) (lf 1103512762401538096) (lf 14966989007) (lf 14966989007)) (node (lf 1085497268139327664) (lf 7674737338654227218470) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 647185) (lf 1117009265149542484) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1144042961098489962) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 972862191034384392) (lf 1794139) (lf 1794139)) (node (lf 140204243140798) (lf 127557845958726) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10537312389) (lf 1080963976596946998) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 1144037459110920278) (lf 12953526455) (lf 12953526455)) (node (lf 123709890896033) (lf 828743704692031500) (lf 123709890896033) (lf 123709890896033)) (lf 3309873)) (node (node (lf 4228112411) (lf 12886310998) (lf 4228112411) (lf 4228112411)) (node (lf 5704818755) (lf 1103464382010146836) (lf 5704818755) (lf 5704818755)) (node (lf 131407411962027) (lf 882806692101259286) (lf 131407411962027) (lf 131407411962027)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 1035927978913873974) (lf 4630683653) (lf 4630683653)) (node (lf 15637880997) (lf 8855473083357955145782) (lf 15637880997) (lf 15637880997)) (node (lf 132506252353743) (lf 134705745264708) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 8191237171017337569328) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 1035947767908483083) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 139646433149004) (lf 132503030849709) (lf 132503030849709)) (node (lf 999920078253801626) (lf 1044926382142177288) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211529)) (node (node (lf 12416458903) (lf 126454307012684) (lf 12416458903) (lf 12416458903)) (node (lf 12752076954) (lf 9150621008329054142554) (lf 12752076954) (lf 12752076954)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (lf 3408201)) (node (node (lf 158331889238032) (lf 139649520484428) (lf 158331889238032) (lf 158331889238032)) (node (lf 98531217821735768159698950) (lf 134705744887830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 127557845565462) (lf 69826572574823) (lf 69826572574823)) (lf 3375481))) (node (node (node (lf 319495) (lf 128655746220039) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 139650862661708) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 134705745477726) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 1071964475802632260) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 1117019159478976523) (lf 5436219409) (lf 5436219409)) (node (lf 450611) (lf 981901273039814740) (lf 450611) (lf 450611)) (node (lf 105785658228184424664186910) (lf 7231979435594699227144) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3227925)) (node (node (lf 972878685320429716) (lf 1035947771532460122) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819292335) (lf 9150639029324633423974) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777123) (lf 7674584206371291693076) (lf 131407277777123) (lf 131407277777123)) (lf 3490133)) (node (node (lf 15100813457) (lf 1008926174841929818) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 1103478676735262756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 891813892027105312) (lf 131407411994831) (lf 131407411994831)) (lf 100064618266635)))) (node (node (node (node (lf 286739) (lf 123155772080139) (lf 286739) (lf 286739)) (node (lf 303109) (lf 1144050656337707128) (lf 303109) (lf 303109)) (node (lf 5436465227) (lf 1103512761730449446) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 855785095410728998) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1206973497100812292) (lf 139646433067019) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062946280693858444) (lf 1117012567241195610) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470487) (lf 972858892499451912) (lf 52232641470487) (lf 52232641470487)) (node (lf 16376496348) (lf 972886384317087812) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161191059) (lf 126455381196902) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 9372026969911710318676) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818464) (lf 999917873659625480) (lf 193520556818464) (lf 193520556818464)) (lf 3227943)) (node (node (lf 121506840682637) (lf 100067101474870) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1103496267042521096) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801099) (lf 972891878654083092) (lf 61030076801099) (lf 61030076801099)) (lf 3391845))) (node (node (node (lf 1597587) (lf 123156845821963) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 1008906378532274230) (lf 11208532105) (lf 11208532105)) (node (lf 16040714443) (lf 134704134553680) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 8781587019075087368230) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 123154362794070) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1008922871206674508) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 7674566185375712411656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 8191291228506517274698) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 116561118724180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 1144040757645852758) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976714698912) (lf 7453151215494289850380) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359031)) (node (node (lf 6375858207) (lf 128655746760810) (lf 6375858207) (lf 6375858207)) (node (lf 630853) (lf 1103486372243030036) (lf 630853) (lf 630853)) (node (lf 1071986469458690218) (lf 999900282413105174) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 1144014370239397942) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 9371999931821271629878) (lf 15637815433) (lf 15637815433)) (node (lf 131955422773392) (lf 134704671539270) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007253) (lf 972891880533131312) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 1035951068658057312) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 1080983764853276748) (lf 12953460909) (lf 12953460909)) (node (lf 14832853149) (lf 828759097586614280) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 10805747849) (lf 139648446742604) (lf 10805747849) (lf 10805747849)) (node (lf 69823216672815) (lf 9150666044325327929434) (lf 69823216672815) (lf 69823216672815)) (node (lf 6644342821) (lf 882806691430170636) (lf 6644342821) (lf 6644342821)) (lf 3195211)) (node (node (lf 10805829789) (lf 1035944474071318612) (lf 10805829789) (lf 10805829789)) (node (lf 126457663250566) (lf 1103492969715548186) (lf 126457663250566) (lf 126457663250566)) (node (lf 110621361578709332567834670) (lf 7674611231267590848538) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3473785))) (node (node (node (lf 1368199) (lf 136352327729163) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 1035944475413495892) (lf 11745452195) (lf 11745452195)) (node (lf 981901281160872082) (lf 5682227753418909384712) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783927) (lf 127556637884486) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940557) (lf 1080992560946429963) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1144030862041071700) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195727) (lf 7305793433487435923464) (lf 123710025195727) (lf 123710025195727)) (lf 3227927)) (node (node (lf 1269787) (lf 1144034162589548634) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 9372063008604333998182) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 7231916391796985692180) (lf 131407277777063) (lf 131407277777063)) (lf 3490135)) (node (node (lf 2617548835) (lf 1117012565899018330) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 1103490771363348516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452495) (lf 1071957877122252832) (lf 140203773452495) (lf 140203773452495)) (lf 9060401163)))) (node (node (node (node (lf 1106053) (lf 128653330300939) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 981890284097585206) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1103486374122078256) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856721) (lf 936849888703545382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95118293049477) (lf 1008922871206674439) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1117015865776078944) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 7231799291609604079624) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563640382) (lf 972891881875308612) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161240211) (lf 139649520730238) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1053962166686400598) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025212121) (lf 1071984263790706696) (lf 123710025212121) (lf 123710025212121)) (lf 3162411)) (node (node (lf 990878240020267148) (lf 1008906383632629814) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 1103512759717183496) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 999917874464931860) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539301))) (node (node (node (lf 872488965) (lf 136350985674872) (lf 872488965) (lf 872488965)) (node (lf 15637815463) (lf 1144014369366655030) (lf 15637815463) (lf 15637815463)) (node (lf 1712209) (lf 134706147819630) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 972886382572257322) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 126453166162006) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1117009263874179148) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350171) (lf 7231862342004387381256) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 127557846040656) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 126456723374182) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 1117024657037197398) (lf 16711688377) (lf 16711688377)) (node (lf 843875) (lf 1044916486805815308) (lf 843875) (lf 843875)) (lf 3350935)) (node (node (lf 14966595743) (lf 116559775957068) (lf 14966595743) (lf 14966595743)) (node (lf 116561454579844) (lf 1103469879702585366) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177963) (lf 972885281718435862) (lf 16175177963) (lf 16175177963)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 12885606411) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881714614408) (lf 116561118134348) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728595) (lf 1103503968053215306) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 999903583229689918) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 1080987064931844192) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 1080987063388209228) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 972874285662470152) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 14563844233) (lf 1053958871507091540) (lf 14563844233) (lf 14563844233)) (node (lf 12953575607) (lf 8855473106447699329120) (lf 12953575607) (lf 12953575607)) (node (lf 195719646969892) (lf 7453340366678639755276) (lf 195719646969892) (lf 195719646969892)) (lf 3440973)) (node (node (lf 15100813471) (lf 1144030865128407124) (lf 15100813471) (lf 15100813471)) (node (lf 5436399625) (lf 134702523744288) (lf 5436399625) (lf 5436399625)) (node (lf 132507192090855) (lf 7305649331493499338784) (lf 132507192090855) (lf 132507192090855)) (lf 3219847))) (node (node (node (lf 1122437) (lf 9060401228) (lf 1122437) (lf 1122437)) (node (lf 97318390292645) (lf 1144030866470584404) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681647124) (lf 7453115184498247565320) (lf 186922681647124) (lf 186922681647124)) (node (lf 25233924214) (lf 999913478834339920) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879587985) (lf 1144042956669141003) (lf 11879587985) (lf 11879587985)) (node (lf 417829) (lf 8486511196778003169364) (lf 417829) (lf 417829)) (node (lf 140202833862815) (lf 8191237149027105013768) (lf 140202833862815) (lf 140202833862815)) (lf 3162395)) (node (node (lf 120407194837147) (lf 1117015863360159840) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 1103458883646619656) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394310) (lf 936849887495585812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755)) (node (node (lf 3422871587) (lf 1080987067414872160) (lf 3422871587) (lf 3422871587)) (node (lf 8634058124478159274122) (lf 134705745002532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 8191237162221244547104) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 11544002567)))) (node (node (node (node (lf 1597573) (lf 139648446742539) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 1116998272918945846) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731143) (lf 1103496269726875696) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587536) (lf 1071957877524906022) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774704907479523466) (lf 1035944471588290644) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468971) (lf 1117019164310962278) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 1044917586049024008) (lf 15101272277) (lf 15101272277)) (node (lf 140204310257855) (lf 1044957172494745668) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1243039678052057092) (lf 100066027814966) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 1035951066443415638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179297) (lf 6051198665889813790732) (lf 123710025179297) (lf 123710025179297)) (lf 3178801)) (node (node (lf 2214846487) (lf 1116992774689718326) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 134704671064076) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245323) (lf 1044923084546768918) (lf 131407546245323) (lf 131407546245323)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 954863185621057590) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 8855446061760190873654) (lf 12416589989) (lf 12416589989)) (node (lf 62128917192781) (lf 1103492972534120516) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 936849889374634032) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 136347495612427) (lf 1302667) (lf 1302667)) (node (lf 1369155862660497424) (lf 126450683002956) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610245001371) (lf 7231871349203642138632) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 10805764245) (lf 116558702215244) (lf 10805764245) (lf 10805764245)) (node (lf 12819194011) (lf 8634085152666482901082) (lf 12819194011) (lf 12819194011)) (node (lf 7181492323) (lf 7305604284502109274124) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 12819095703) (lf 126455380754508) (lf 12819095703) (lf 12819095703)) (node (lf 14228693124) (lf 134702523662358) (lf 14228693124) (lf 14228693124)) (node (lf 1957999) (lf 8191246163922941165590) (lf 1957999) (lf 1957999)) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 123158187999243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 126456722931788) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 134705745363024) (lf 5839151171) (lf 5839151171)) (node (lf 8523800631) (lf 936856486981271620) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 1144037459110920203) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1080992560946430028) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701911) (lf 118759604944904) (lf 69825498701911) (lf 69825498701911)) (lf 3260687)) (node (node (lf 14564139169) (lf 126454307012694) (lf 14564139169) (lf 14564139169)) (node (lf 106115691372703) (lf 9371999954911015813216) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219142) (lf 8191291194421656813580) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375445)) (node (node (lf 106113677893777) (lf 128654404042838) (lf 106113677893777) (lf 106113677893777)) (node (lf 180325276237832) (lf 1103503965234642976) (lf 180325276237832) (lf 180325276237832)) (node (lf 140203907735783) (lf 828759099197227040) (lf 140203907735783) (lf 140203907735783)) (lf 3408255))) (node (node (node (lf 221195) (lf 123154362794060) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 128655746220118) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 5534689829625983565832) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521933528) (lf 15571026104) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1204243) (lf 1144050654123114616) (lf 1204243) (lf 1204243)) (node (lf 169328146415636) (lf 9371954912317672259668) (lf 169328146415636) (lf 169328146415636)) (node (lf 1008928926708908190) (lf 7674737322161552801800) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326235)) (node (node (lf 14698143899) (lf 1117019161895043174) (lf 14698143899) (lf 14698143899)) (node (lf 869299194036617376) (lf 1103472077786349576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266164902) (lf 7674728321559367811092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342687)) (node (node (lf 12013838499) (lf 1080990365949755494) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1103486373450989606) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 828753601907441700) (lf 1974385) (lf 1974385)) (lf 10469605383))))) (node (node (node (node (node (lf 155659) (lf 10469687307) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1144042959756312682) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 134704671277094) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723467824) (lf 972891879727824932) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1400971) (lf 136347495530503) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 1035947773948379226) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 7231790284410349322248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 972891881472655422) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 11544002646) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9150639019429028773972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 972891877848776712) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 121506840682651) (lf 1144046257217454192) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 16712081641) (lf 972886381095862292) (lf 16712081641) (lf 16712081641)) (lf 3490145))) (node (node (node (lf 1335435) (lf 116559775957003) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8855392018564662329398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 134703329247300) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 972886382303821862) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 1144030862041055239) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1117024661869101168) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905995) (lf 828750301493461000) (lf 52232909905995) (lf 52232909905995)) (node (lf 140203706269886) (lf 1071975471858434118) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14295474325) (lf 1116992773615976502) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 1053968763756265558) (lf 12953526455) (lf 12953526455)) (node (lf 123709622460577) (lf 7010429357724455305228) (lf 123709622460577) (lf 123709622460577)) (lf 3391797)) (node (node (lf 6375596059) (lf 119859653738586) (lf 6375596059) (lf 6375596059)) (node (lf 565315) (lf 1103473178103300116) (lf 565315) (lf 565315)) (node (lf 131407411765419) (lf 891813891356016662) (lf 131407411765419) (lf 131407411765419)) (lf 3506539))) (node (node (node (lf 4630814725) (lf 1053942377423388726) (lf 4630814725) (lf 4630814725)) (node (lf 15637717129) (lf 9150620988537844842550) (lf 15637717129) (lf 15637717129)) (node (lf 132506252353681) (lf 1103512763743715396) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 7674737344151785357360) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 1053962166686400523) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 1008926169741606988) (lf 12953460911) (lf 12953460911)) (node (lf 990912328639266970) (lf 7231889363602151653384) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227913)) (node (node (lf 14563942551) (lf 128653330301004) (lf 14563942551) (lf 14563942551)) (node (lf 11946770586) (lf 9371981937213971415130) (lf 11946770586) (lf 11946770586)) (node (lf 15772442819) (lf 828755799320117260) (lf 15772442819) (lf 15772442819)) (lf 3457353)) (node (node (lf 1297089471455674384) (lf 116559775973460) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 113263053914246) (lf 1103473178505953306) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826438324327) (lf 6272613645666841002010) (lf 69826438324327) (lf 69826438324327)) (lf 3408249))) (node (node (node (lf 581639) (lf 128655746220043) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 116561118150740) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 1103512765488545886) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 936857586492899398) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1117019160754192486) (lf 9731940489) (lf 9731940489)) (node (lf 417827) (lf 1053958868151484500) (lf 417827) (lf 417827)) (node (lf 105785658228184424664121374) (lf 7305766411889671651336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277077)) (node (node (lf 972878684649324680) (lf 1053962170041974874) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819292319) (lf 9371999958209550696550) (lf 12819292319) (lf 12819292319)) (node (lf 128108608643271) (lf 828753600833699860) (lf 128108608643271) (lf 128108608643271)) (lf 3359063)) (node (node (lf 15101075617) (lf 1035947772606201946) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 134702523777060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 936849888300892192) (lf 131407411994799) (lf 131407411994799)) (lf 12886007819)))) (node (node (node (node (lf 548883) (lf 123155772432480) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 105565330702390) (lf 11611185315) (lf 11611185315)) (node (lf 5436465223) (lf 1103503965905731626) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 882806693175001126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887797105876965343236) (lf 116557292945492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 1144034165005467738) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 8191020976244990836744) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 1044943978355015748) (lf 2089087) (lf 2089087))) (node (node (lf 10403111059) (lf 128654404452458) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 9372062998708729348180) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457250336) (lf 127557845450760) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260711)) (node (node (lf 720662262378037388) (lf 954863188104085558) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 134704671031304) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 8191291198819703324692) (lf 61030076604459) (lf 61030076604459)) (lf 3424613))) (node (node (node (lf 1597603) (lf 126455380754443) (lf 1597603) (lf 1597603)) (node (lf 15637733541) (lf 1053942375477067830) (lf 15637733541) (lf 15637733541)) (node (lf 14966972615) (lf 16443441336) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 1044957170481479718) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 123151745466379) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1035944469373550668) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 972865489569316872) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227907) (lf 1044949476315889738) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 12886179926) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1080992560946430038) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976446263456) (lf 7674512144379207122956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522871)) (node (node (lf 10805829787) (lf 131954281644144) (lf 10805829787) (lf 10805829787)) (node (lf 696389) (lf 1103489670777962516) (lf 696389) (lf 696389)) (node (lf 1071986469458493610) (lf 127555698081814) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 12885524491) (lf 13221568645) (lf 13221568645)) (node (lf 15637880969) (lf 9150666024534118629430) (lf 15637880969) (lf 15637880969)) (node (lf 1080987069898670224) (lf 1103503967784779846) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 127557845778480) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 1035951066443415563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 1117012562409111628) (lf 11879686289) (lf 11879686289)) (node (lf 15101305045) (lf 7231916385199915925512) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 12416458901) (lf 116558702231636) (lf 12416458901) (lf 12416458901)) (node (lf 69823216672799) (lf 9372026973210245202010) (lf 69823216672799) (lf 69823216672799)) (node (lf 23891558468) (lf 909828289194442764) (lf 23891558468) (lf 23891558468)) (lf 3342667)) (node (node (lf 106113677910173) (lf 1053958872580833364) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 1103472079396962336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 8191120065332397817882) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506553))) (node (node (node (lf 1630343) (lf 136352327884920) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 1053958873923010644) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 828739306377019400) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1071965575314260038) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 1117021358502264839) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 8634058127770183745620) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862875) (lf 7453367386077380771848) (lf 140202833862875) (lf 140202833862875)) (lf 3277079)) (node (node (lf 1270031589404983306) (lf 1035951070067343456) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200551833775) (lf 9150666053121420951658) (lf 140200551833775) (lf 140200551833775)) (node (lf 135805324288199) (lf 7674638249566820237332) (lf 135805324288199) (lf 135805324288199)) (lf 3359067)) (node (node (lf 2885984291) (lf 1144034163663290458) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576127045770) (lf 1103496268921569316) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773452463) (lf 7305793446681575456800) (lf 140203773452463) (lf 140203773452463)) (lf 123154362793995)))) (node (node (node (node (lf 1138821) (lf 136349911810059) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 1008911881861857334) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 1103489672657010736) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856689) (lf 118759605190694) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6346382602072256233604) (lf 1008922873824018516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1144037463540351072) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 7305586267904576503816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563509310) (lf 1044949475913236548) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7748434236364146507923) (lf 105565331357750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1080983764853276758) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025212113) (lf 5534689831825006821388) (lf 123710025212113) (lf 123710025212113)) (lf 3195179)) (node (node (lf 990879889489035404) (lf 1035927981396901942) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 1103463281961631756) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 127557845549076) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359079))) (node (node (node (lf 1409359877) (lf 136350985551883) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 8634058111277509328950) (lf 12416508041) (lf 12416508041)) (node (lf 6510223439) (lf 1103489673596534846) (lf 6510223439) (lf 6510223439)) (node (lf 2007267) (lf 8191291210914331230250) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 128649974693895) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1144030862041055308) (lf 16040583343) (lf 16040583343)) (node (lf 121510733373595) (lf 972867688592605192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326211) (lf 1071975472529522768) (lf 3326211) (lf 3326211))) (node (node (lf 10256777044239291965446) (lf 128655746629738) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2039993) (lf 1144046255204073558) (lf 2039993) (lf 2039993)) (node (lf 876643) (lf 8781316788803793485836) (lf 876643) (lf 876643)) (lf 3547567)) (node (node (lf 10671579287) (lf 11543429196) (lf 10671579287) (lf 10671579287)) (node (lf 13222035588) (lf 1103472078725873686) (lf 13222035588) (lf 13222035588)) (node (lf 15906726061) (lf 1044942875756363798) (lf 15906726061) (lf 15906726061)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 12886040662) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279761125512) (lf 12885606476) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5839167571) (lf 134705745313866) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 127556101013566) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 1117015860944044108) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690034775) (lf 882806691161735176) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 14564139157) (lf 1080980469271363668) (lf 14564139157) (lf 14564139157)) (node (lf 12953575599) (lf 9150621011627589025888) (lf 12953575599) (lf 12953575599)) (node (lf 23891312676) (lf 7674755338759085572108) (lf 23891312676) (lf 23891312676)) (lf 3457357)) (node (node (lf 10805813393) (lf 119858310889558) (lf 10805813393) (lf 10805813393)) (node (lf 5436383241) (lf 1103489671583268896) (lf 5436383241) (lf 5436383241)) (node (lf 140203907735787) (lf 828753601639006240) (lf 140203907735787) (lf 140203907735787)) (lf 3416479))) (node (node (node (lf 1187977) (lf 5771984907) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 119859653066838) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 7674476113383164837896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3080313) (lf 127557308973136) (lf 3080313) (lf 3080313))) (node (node (lf 14027071633) (lf 1117024657037197323) (lf 14027071633) (lf 14027071633)) (node (lf 417813) (lf 8634085149367948017748) (lf 417813) (lf 417813)) (node (lf 140202699612367) (lf 1044942874816839688) (lf 140202699612367) (lf 140202699612367)) (lf 3195163)) (node (node (lf 10537361555) (lf 1144037461124431968) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389089) (lf 1103463281693196296) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266394278) (lf 118759605043220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 6644097059) (lf 1117015864433901664) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921925) (lf 1103512761596231716) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762365821102) (lf 1044942876427452448) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 11544002571)))) (node (node (node (node (lf 1204359) (lf 100067101294603) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1144019870683217974) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 134704671359024) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919587504) (lf 7674728331454972461094) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 774704907278172292) (lf 1035944469373550603) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243495) (lf 1144040762075234406) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 7231817306008113594376) (lf 16711885013) (lf 16711885013)) (node (lf 140203773386943) (lf 972891882009526342) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537312403) (lf 1008906382558887990) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 1053965465221333078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 6124985642184786214924) (lf 123710025113761) (lf 123710025113761)) (lf 3211569)) (node (node (lf 4228128799) (lf 1144014372453990454) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1103503963892465676) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245291) (lf 828753600967917590) (lf 131407546245291) (lf 131407546245291)) (lf 3359083))) (node (node (node (lf 2483134469) (lf 100064618528822) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 9150593966940080570422) (lf 11879620745) (lf 11879620745)) (node (lf 7584096337) (lf 1103496271069052996) (lf 7584096337) (lf 7584096337)) (node (lf 2023635) (lf 118759605272624) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 139647037456470) (lf 1433739) (lf 1433739)) (node (lf 1369155862660497424) (lf 128649974693964) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 120410684874907) (lf 7305658325498614562824) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 10134659209) (lf 10469687372) (lf 10134659209) (lf 10134659209)) (node (lf 12013887643) (lf 8855446081551400173658) (lf 12013887643) (lf 12013887643)) (node (lf 7181459491) (lf 7453178237092054122508) (lf 7181459491) (lf 7181459491)) (lf 3260743)) (node (node (lf 14966579351) (lf 128654404042828) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1103489670912180246) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 1044943975268007958) (lf 62129856929895) (lf 62129856929895)) (lf 3424627))) (node (node (node (lf 1105927) (lf 126456722931719) (lf 1105927) (lf 1105927)) (node (lf 1342097980609806346) (lf 128655746220108) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107586627) (lf 134705074339934) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 118760410644548) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 1053968763756265483) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 1117021358502264908) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701903) (lf 999900281473581064) (lf 69825498701903) (lf 69825498701903)) (lf 3293455)) (node (node (lf 14564139145) (lf 131951865233494) (lf 14564139145) (lf 14564139145)) (node (lf 140200686117047) (lf 9150666047623862812768) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219110) (lf 7231799298206673846292) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391829)) (node (node (lf 123705863938193) (lf 131952938975318) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 134705744969760) (lf 1663051) (lf 1663051)) (node (lf 140203907735759) (lf 7231916398394055458848) (lf 140203907735759) (lf 140203907735759)) (lf 3441023))) (node (node (node (lf 352267) (lf 123151745384459) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 131954281152598) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 5903624711100845686792) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933496) (lf 130856380727406) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1543675923) (lf 100067102130230) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8634112170965712289876) (lf 1499191) (lf 1499191)) (node (lf 1144037465621479582) (lf 972886380290555912) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178785)) (node (node (lf 14698111123) (lf 1144040759659315302) (lf 14698111123) (lf 14698111123)) (node (lf 106115624272048) (lf 1103473177297993736) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 972885281584218132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457)) (node (node (lf 15235063971) (lf 1117019162968784998) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 1103489671985922086) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 936849888569327652) (lf 62129856716849) (lf 62129856716849)) (lf 10469605387))))))
set_option maxRecDepth 524288 in
private def p30733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ade3dd863280271adc00946b18d62004a357c6af00251ab635680128d571aac0094fa981b601847d44f4980ca3d227b1c10500c63d8a792c4d31e493fe60cd8ff89f8f108c7e34f0d810e3c32341c64b0d053b5e0378ed69db703cc76d4ee581ee3b921f6c08907d9027e041809e8137020c04d43ef81120fba1f9c08907e5089e036822684e7021c139467d8c9619f2242c64d090904ee035813a813b020c04e448b8c9a122a243c64d090d120e326848289131934244467f8c9619fa340c64b0d013b260428ec8830302140c043cb80de0f2a1e6c06f07993c663338f189de70e5c7794ec580da3b127d4cfa900e53fe603e810102dd3fde2a380309f0f03747c34ff58b6a18927f9c0e90133020c04c471f852a038415d47158e2a098a38bc71f0e2d3fc62938450879f01bc1e74fef8dda1cc27f6c51d1fd706d42814fe98b6e0a227f3c5d70d4d3f9607b844c8e671dec3994fe38c7e1a927f0c4dd13ad1d3e39a874e9e971b3437ac7d30de91c467a5821e8d67004c35987109fbf03fc0994fdd810a06ec7e94fdb805a00641dc43bb805e0eea7ecc5830c3d3f5e15885fa8dbb10bc2bf421b80ca086a058c6dd01613f5607c8423019d3f4e07c8fd1884a033a7e7c2c7019d3f3616480ce8dcf1ea43734fcb80fe3e2a39dc6f70e753f26195831c9f8f01b42b883cc9f6f0e347db4fc596962cf426e8b149ecf3d9c0584f4985323d227e1c73b0e9b1f543a643f181120fc216bc2d7019d3da60588f6902690fd604483f49f8301b415380ce9f7f0c0c7ac4fbd86063e2a370c6e101613eee34883529f73018409a4fb78b1e0f9a36bc6d701613ed616d83829f673d2c10d47bd8fae1ef43194faf80c23eba7d8c6c70e413ebe01c80729f5b036c1498f589ee301847a14f5980c23dc43bd8711043200340028f589ee3018436586f11ee13d9e7b3821c9f571bb437c4f5f802602c47af86ac8e371dec38d47438e6a1d0a7bdcf7b01611b6636c80b09f533e340e24fa78d8e1b427d2c45b09ae12b212fc07f04bd3e8e3ad87350da93e8632884d90e5d3e7e0ec81908d731ae43ad46b38ef61aca35ec6bd0ec93e763ee87718fae1dc23e4c7cb0f911b7e36f80b09f371db43c487e28ebf1f5c3af4efb8b06189238ac7151df60aea7ccc32506fd3e5e0f083829f2b196c26e86968f6b03a43da47d98fb61f6479c4f93884e033a04bc0e7012d3e463e987149f1f07cc2ad821e8e1b1f0c3864f8d8e061b1e3e186c69f0f01947c34f8b80c602c47b481389f131c5c38f82bc9f0f00dc03946cf8faa1b3a7a2cf4505793dd6766878a9ea318cc7a8878a84c301fc03281f31eea09843858f858faa1c5a7b3cf670e193e0e0f083849f0301947ba4f7f83363df6058808f1ef71b5c3e986cc812f020c02480968097012402581949ef328047bbc5c113f91ae605886b90dc11b6e36d80b08e7b1f0c39e4f7583e6086a7b9c38d09220f127b8c073000604ca7b7c08d05761b3c38fc7d50e3d3db60448f6b8842033a392c72501611bb63e186ec9ed31bb47b3c7c30db51c9636e8ef702651ad635a87248f6b020c0c587b48dd31f4c3744f6580c600e406d8f4380e602c47a186c28df71ea437d4f559dfa0aea384cf550e113d8e0d181329ec31f4c38446f78faa1bda39cc7d30e713d7e3ea86d89ebb1bfc0e34f5b81c207140588f430dfd1bbe37787a90e1d3d6609980731eaf1ba47aac7d30d853d4e38086e38faa1b8a7a8c7db0f753d3e35a87109e9b1f743d0c7d70f413d2e38880b10d6a1b7a7a4c1f304313d1e15d8f4581621c747a1c7d30dad1ed602880968d771aec3da4ecf8ca23b3a7a0c5dd0d451cbe21f8f088d7f1afc3974f3f88ea3cf63b286750d7b1af43e746c18d821f6279dc6530ce13ce632886969e6f1f1c393c7d70e4d1b0636087c50ce93cd632f83c3092d3cce06685029e6319a432583290d013cbe32585870cfd3c663258f189e5b194433a4f2b8ec211d2794c65d0d2d1cb63ed872c9e4f142c3af87d70f013c960eb8f23824e0642790c45b09591efe3df86328ec31f2c3b04f1f8cca1a8a78ec4f31e1d3c6e3ae876f8fb61dba78cc5810cf93c5e0f085309e2b18cc3b987cb0f7d3c4e24b875d0ecf1f6c3b34f1186860d1417882728a97152c3244f0f85be0b2c067454b805600b42a54f0d855a09ca785c6930c021f643ed87ae9e1319c4783c50b08a71f243e587828893112405d84529e0b115c23941fd83fa07ec1a34f0386860d1c04381fb055e09ca780c35b06853b7e1cb8ede9dff0224214839707e93bf63848efb8fa61c7277cc42f037e13f21e3c06f078d3bde3d486ee9deb0304063803083ff07f40ff86489de701bc21483c69de3187431282ab1ddf10cc0674eed836a13f2341c6670d053bae20684429dd3136428746858c961a12773c64b0cca1a02772c51f1dc710942284ee1855617e276fc08908520fb276ec5170d193b6604483911db113fe21183c980de0e3c1e444fb89fe032c27d4edb8846114276cc42107d93b5e21183c69dab19cc2a88ed38f8e1e363eb878c9da30f842584115821a04540c84ecf8ce61a543e28ecd8fb61f62765c63f0c720cbc25086809d9304540c04ec78cae19d2233c46508ce00c2762c201055a089a761c4d71d83116c2554ebf88723aea75ec43b087e2b5a75dc3c307b1) (ReplayFast.packedGroup 6 0x437e26685090386167c475865102f6064c02886750232167c47586510fe201e4040807f0f8e1f143af87a11d9a11d434b84550c5a0d2c263834302160bc401883eb0b2e237a86ad0d50a19437616d8384a1ab167c47584dd116542a63e38674a14f118c26050998c7e13022cfc59f0eea1e9484c90a7215242f2853c59f0eea1e9485350998b3e1dd43ab9099119e020403d84cf1102432e869889e85af0b1416b50c78c6a1a322cfc07d0102432c22a859f20f712c4462459f8b3e426446790c7219618fc35085d70bbe43143f88079010201ec03f846920f60fbc262507b8c7e1a842ef85e10d4a12fc0dc80cf088e0cf4296907b1a91432e03e808121aa227c84188c51026167c84c88cf218e43143f88079098605d486d86a10c6a432a86dc5e10bbe033c86890d9888e14b286bc5e1019d435632690caa1a3077c0e880cea197167c84c88cf218a42be857868ca193049c24250c780fa020426a84ef118a22cc22d84b28b3f238484c88cf218a020403d807f218e2314277888121921314260863f0d4a1a842de859f11be16543d387592195167e0dc82b72132233c3f88079010201ec03f85e9019e42a42cf8d4901da41ec29650c99102432444f9099119e13bc86890d50d42167485450d5810201ec327866511ca19d43e3874b21a70ec420350d1810201fc46f90d10b7a10b42ca85f50f460adc3e486a50c9e199433a88e4a1a31a84327866511ca19d4867c7c70f42428a864c8e12192193c33288e50ce61f1c3a58881219b020403d90cb88761012864d099119e13bc23184c10c9a1a9435082b7085a17d42ce868ca18f01f404084b108b622ca862c07d0102132426790c3918a420c44f50c18c6e16aa85fc26b0b59426684c87a70eb242de040807b216e220284cd099217b428c46f50b982ae064284cd0b9213242a6854868d0c7620bc85dc26b068142e603e808100f6204c26984cd113e231444090830eea1d5c85bc439080942d63ab8774a1670b543105099a13242c647090af8b7220ba856c1fb04e5426684c90a6a157020403d9096a1530d6c43150a7a146237c852c5b7105d428e040807f21094266040807b0f4e1d6484c50a18b2e427e338909d8f921e8a84dc2cd06fd42664409097887a101284ac69d0685424e7d2908da11a1dca848c17b1025423e0e18380a11b1f2433a508b86b61a8a844c425088e033a843c08100fe16d446f90858a6e165a841c4590961420603287410e7a3d3c83fc6db0012086a83ec08108321b5a83dc08301d2033a83cc055013141de0da80f71fa141d62a085aa8e670a541a8c6df0e660d42839c4d1032d41c61e98e42a0df012404c506d8556184c835c4270be941a604284f309de033c00f8180a0cf12ec7645065833e3ea2831c1a9060604ca7c4c1ef1f114186290868ca0bf184c2284ff78a923fda82ec4a509f9416e2ac83cca0b3014404c50578c9a1a3282ac4d30d19414e15482e087370e6c1cc8648a0a3063404c504f860603fc7a486ef026541360c6868ca0970a0404d50498f1e411e3b984aaa08b177c350470983da3ebc3848218a087104436b5041871e3b5a81fc06b037a033a81ec5b52077175c2d746198c321a3281cc0d3006a01ca81bc0cd089505be082816ea06b0dcc1758346a06716e4145503186b2033a817c2a903823f4a816c1c11ddd40ae2fc85f7205315042d850278bb2033a812c1070275408e01683c6a043071c04786cf0e01407e1ca83b8a02310cc8084eef856e3bba80ec42f0799406e37286d0a03315042bd50178b6a16c27c6cf8d038d40561c79013885e0f1a808c69f1ffd403e1fe808e8d6304d477b86b0a0174024805500d8846112a805c0e90899402630a868ca00f0e3c1e35005805e0eda801c64b0d19400624881389ebb1b5c7ae4fff856e17e27fec3a502393eae09a8fab02e13f7e0f98fde9ff707fc1094ff388620f227efcf9104c53f5621183ce9f130a447c482629f731a7c15b83729f6f1db43194f659eca1b327d9c0051f5b1b1c0394f8f871e0eda7c2c0ed01353dfe1c783b88e2b01fc0f787149eaf3d5c0394395872a0e4c3244f7d80a60a0c04d4f738f0e142a7b7c4d303251f6e06b803f0fb53d9e07b844a9ecb1bd40b7418b80a2062c7f943218e163e14131431b86361904190471585221c523edc07b1edd1f5e03d8f7c8fab01947d947d380ca3d9a3e5c0d51efd1f0e0ce8f64857f0a5415f47c181023eda3dfc0671f1d1eee20b8f728f6f06747ef47ad80de3f523d5c19d1f711ea60ce8fac84c30a64130407380c201ca0b7c07d02dd0866032821882e301f40b8408d80f602321f2c08107c90f1603383c4843f019410f421d80ca087209cc063027104d60318134826f018c09b413380c604ca1f1c08107c5023e03d808e8f3710f41ff426380fe098a1f3c08107cd1e3e3e587be8f131f2c3cd476b8f961daa3a9c7cb0f1d1d2e3eb87528d5f1f0c35746e58f861b9236bc7d30dad1aae3e986aa8e6f1f4c3a5472b8e6e1caa3c3c7890f0d1dde3c487768edb1e243b647658f121d923acc7890eb11d263c487488f4b1edc3d2479d8f6e1e723abc7b70ead1d1e3db87468f231edc3c846b78fb61ada3cfc7db0f3d1e5e3ed87968e6b1cd43d6477d8e6a1df23adc7350eb51dee3bd87aa8e0b1ea438246ad8faa1ab2319c7c10c65)) (q (ReplayFast.packedGroup 6 0x1e342a751b18bba46be33586a0a35b11941db51ab8cd20cb4340462f8c5e0bf28d4c3af234f14dc2a751a589a214b279bc66d06be1a92394c3ad0a9d18ae31587910aa2189c31786731e6e0bf2315c7290f9a0bf43158672a34713648d1862d0c5216447a68692a347136487d9194a3430ebc83d44718c5a11c42aa519f866619fa8cec68b2337064c0c880510135466629a854f07fe465e3ac8792a32b13642555193893a2e62814c089010e40a28c8c37f0572180a737ce6519c60f4c737518f9976383c8c6c3d31c211ece3a987b2a317046417e5189893e1a028c3c083010a07640c74f418cd63d028c2c4cd0325460e21d8600a303022404284cd098945fe333867ea2fb0e347af517b8c1e11428bcc1e7070945de7668694a07716d481d5175876245ce31991718eca11ca8b7c5bd0d2945b62ea861ea2bf13248af516b8f221ca28b4c083010e0b548a8515d810602148ae5167883245962e991638ef61b7a8b0c5370aa1457e044808509de13128aec4d103c2064a8adc3e1095545660448085099645528abc3e10b2d455623184c6a2a71a2c0c945658aca19228a8c5b90511453e3c8854ea0770224043903a8fa3195c18486bf8cea1afc3e8514d89b212b28a5c1d907014526041808509a2451e0ed8192a28b1e3c3ef4605857218128a1c0550135450610282070c9144fe3248207068d44f603f82910dbd3f0e20a838d078a3f0c1f346ab80ca07b4355513b88320e342ad83c4a27304147b451378102105c36b5135853e06b436d513381d609dc04d51318cb21a52897c1b3019d44b607a912b836a033a894ce5f07ae39ca893c4310799449630d842308991f663ec87c4a24714dc76a51218aae3b4c339511f8a6e155288ed10d019e02141a34e91875a0f84748511b8c06446635d87cca22f3e74256511581ee03a46974f898bfe163c7c45113806a0fe404751118ae6089a0b7c1a302dd443e7d686d09f4f3e9c046510d810e0abc067510b81fe041468c5109813616e42274f6980c63da2883c5430cde1922882c0bb01721a7c2fb471785220aec38b825e84c70a440f78262a20706dc087813aa16f10a485b51018b2643fe1a590fd84ba0d0287dc7770fc61dd43d285c10b22189c34950f9867640d22e5c35505d60d02271c4e30b961a4a874c44d0a5923ae4758384a19b012404d508f8696423a857c1e7099e43a2475d02f0a61239629a855091c3115c23a48b388ae22ca46fc4dd1f2a233e28688c58f0e1f8a459cf9508ea1d843ef489f859a0e12431c3330d0920be267868c9027133c24144038806204a2cfc5c10d29100e431882f118a100c472859f0942233a2cfc59f11d6100c472807d0102136486f87730ee21d843b587810a16127c44f88b308b23c1432d83d1092d20be20188e50c961334417868c91030abc1b9482fa15e23842cf88eb010201fc41785b711be22042ca87a70eb2433287bc4ed07dd43d62318482a15f133485750e789362e62857c40311ca192c85750c38b6a1a3285bc397079d218e2cf88eb00fa020403d90e7119e218c861889f0996220485b88c490c7439c417886308062394325868d0b72220422488e1075a10ec74a50e7a1ce20ba874c5310a560e148178380a1cf439c20188e50c96020403d868d0b7216dc44088e111be10061d68400a1cf133c861889ea18b153c3a987a2880310ec200486390c6220486284810746100c472864b010201ec20387510f3e428c46f90e3105d432e02c83b6a18b22041d1808100f6431444f43b3876600741de44018802439c851486390c6227c040807b11020eac862d0cb080d430e87488cf218a1dcc44087610756430a874c08100f6220421c83ab0802432e3aa876121873c1445948638b3e23ac03e808100f62e644628863099e220446790b78872437c3ba87570809218e242863f08062394340840311ca0cd4431508789b214325ccc4cb08c61212201c4030f8e43a2201c7a10806421c3b8807d010242dc46790c50d1a18e43268b99218542de3a590b688071dc43a58403218a42dc467507b8ebe1e345e5c54f0c5a11ca201c8e10e962f2c040807b1102432c3b8874b010201ec83d8489074610ec20144b389c212ca879c463091143c60bd8194a16316f4349509f8e961e02848c2db0c3d3cfe873859497972f2c4094f2b876211da5e5cf3f1796231484888cf02321344346864d1e56227a5e5cbcb1e7f427c8584bcb9e7e424446784c90d1a2e6626487f100f201f403d8863102620bc878817b1796130c5cc835906ae13b404980cea14b09ac1a3509f8b3e23ac328808100fe429446f909f0b293cfe08c859f11d6194422a84631e7e227a2cac5c10b2943c61a584c902f60d0c877c63b0d1943b60f08380a1234244040807b21d21f1c3a58405110143ae26690bca1d3167c79688eaa1cf1e7c3a850e18ebe137486ac7810a1542f60bd84c2a123435444f859f11d619443f8807900fa020433887c70f8a1dc43d08ecd20f642442578697118a0d2c40984cb024604ac0bd84c706860bc401883eb2179424686a889f0ee241ec2cf88eb09aa136446284cb2122130a86fc4d9095d41ee03e808108aa118c83d50d5823243543c0875f21c211e286ac1191e56231486a90df102543963e786749e5701f4040908308b23cac3b950e38b6e1a32870c3b11101) (ReplayFast.packedGroup 6 0x36546c08c7d8046005424e83b483eb07dc0fa86b691e319c435b87c48e2301a4641871118fe0574646471180d2323c03581c302c61c4428d849d191647cc8fb471180d601a463e819d00da32046478b770afa031c061806f00be20443f788ad0a0613f446b84a30786123c24a83c108c6132c46684890cd620f464580e30ce21f1c3c688f10c9215fc171869f0f7a32140fb829f06061c42478c3a30a66153a2bec0c7016a01a428386e70afa23c42258c8a91e3141c06380b50afa112c4784d658e921f3a478c6e700d2341c03486e711c7055c66d457d9ae635940ab857c8f9701f43e5457d8dce3eac2be48b18e9a1c2a41ac29f1f7d17261258e4c8afb15f46b986e7018e02d403685c91162114471582451c0e00e40f6824b1c9a037414980730e120cc419586c311d23d8410d45c98b9215f4408858311c60f0c45d45c99ae635942be8d790dce204406380b500de3a7c228917b0c363a9c7248fab11c6091470185c9029e37e22e4c03900de01b471387f301ba0a840358dbb0f8601cc2e486c311e23f7c41a826b1c6935e637380c7016a01bc74f8d6b8b0611422becd731aca055c06380b50dce112c75a45798afa18f42bc4d658dce031c05a806f1aca112c6c24d658dce008c00a83d3107a0edc6be4d63848a35926b0c06d1ad60a4c06e81ed00d63584061815d1ac606743d48faf1f7e0bfc3618d791ec23ee410d855b1b253eae78386769c97008c00a864d07722eba714c0351e8535ce37380c7016a35cc2258d749ae735cc0a886e7018e02d47144d7380d601a46b981689c53112c7394d739022128c23f8d729c0b398c1e98e6c9ae701bc373883d23cd339e804861904b11b9e408806f00d247ec3738cd923ea39a46738d731a0b11fc2514ce78dce01bc8fd806919b239a40358da70882204401b80ff19ce1b14371811d08de128a673c06900de336401b80728dcf47ec037806b0dce3eac6de46e79a0a1b9c80d91f68dcf204422091fb08ba339c251846f01fe3eac036806f1c5200dc08e86e70d923ebc7c38e05047a392a7d5c45d102247ec6828ce70946031c06184fd08c6132c80d84888d7b19dc35e8f049a0b11740ab91fb19cf01bc1eb901b1d1933268d986768ba31944349445d887e10e48fd806900de34043f4806d197e01ac64b84370882031c061805f004633fc0ab815d191232ac07f819d199213f428184a50d1e3eac39286d90dc20c04181874d0e6a339c34f8d050ba2174c2c5853d1e6a11741f183ef19f53eae036806f00d232fc150829f1a0a1a7c6734cc980d201bc0358c97033a03fc0368cbf018e030c7b482a105320a7c6828cc919ce1a7c28084a5067a3eac650520d8b12092c1228559199e32d4905c1ed23b9482640884a2a3d719ac8f551fb87a20f5440880c7018601a480d8cf319ae33d48fd84fd08c6132c0ab8488a40f031c011889ca3f701a41e883d5094633ca8b2c38d07c544e60d191389c5f01b40348cc300be344471782a122c947e6265868ca037008c00a83b6999b023c80d811c913b16d41f7486185420a4c671861119992046408889d10c219ec24f806f00d2008c00a91f923f633628fcc069004600541ea83d123f148168fa8cd8a4070cb48f74861866e2182900c6650cfd47fe29a854ea3fb0b541c251fb877247d28fcc3b919ad47de03791f707aa0f5c6bd51f780de01a464483d1190d47d61ea83d71cb147ce011801507713ade33483290cfd218640880690cfe21848fa83d51a253a1e03780691a1a0f54751489d866e2272408c337102138be03780691a22156c67f48e9818601bc0358dc11d3e0c0c2ad8e871f723ada430c0c70186218245fc0691a192046408889c9163031c05a84511d65227606380c31cf61a04430c6650a05211610f86ef027120fe05a844a907b02d4063844a9023204433d883f018e030c03685031c32204441f883d0186031c281867b00de39d48bd8e6b0ab63a0241ec8110cf620fc06380c3093e140c06380b50046005473a84510b0222741dc83af1cc1204619b849f23de45fc408883d1089204641f917f0186031c28191f51022218433083c311612046061883f018e140c8fa867f0c9e199c47488b107860e040ec88109163030c063850300da22fc45688b10a161dfc76686930ab638ba474c34b11d20f0c45f91f3115923a647491f3119947d60378e6aa3e7193c8f8c6971ee73dcc3f151ef8cd219fa8f6c4cd02f606428f5c06f00da17742be51e986b60e0a8f1c4cd0d194786036806b06d20bac191483f893e0cdc8f1483d908620fc8f0883ca3c7031c05a8023002a478c22883b900d2336c03791e79cce47961e98e5ca3c719947974fb7a342435279ac65f1f6e3cd28f0c4571e6a142c3b3877ea2f7031c05a917aa3bf031c01184b707d9477614987d4a01f0bac1a14f4b81b2069c254900f1e96473a8edc1ed23b30a8410d51d789a6120a8eacef5079d474e21883cea3a302ec05c869f0bf5473e0808170a39b19b435151cb895205c27ddc1ad05463eea8e4c1a3020a04e28e3c39f0c91471605a80b30722016401851c38532087a8e0c2a704ee08041394111822204ea7d5c1a3020a3eaa8dfc55b0b1e09822e7c7350b9d458e8b185cea37b10b42d1839f07dd46ee86891a4a3731e943ba51b7864a0e028dac06b00d2079c0b151b38f8e))) (q (q (ReplayFast.packedGroup 6 0x2e0c66c8cd7083633841e8838919b6148464988611af231ba430c0c7016a01a402f807b01aa1b84430844c992701a40378cd900d6324c248841b018e03143a1877d078a13a42ac855b0d1e35f46714829907e406c2e4851700de01a46af8d831052340c0e18d8789aa320c2964d859af231ca414c5c9107e357c80d8d830a2e13540e1852d105235e606380b51af211326c1c52102ae322a64cc06b00d232541e88c98991701a48fb8c8a9abf01a40ab8b76911f4464300487580d219ec24d8cf7111e0eac43a48298a2e172480d883f00d220a41228d5e905301a44148d5f82ae3242414cc8d0922092c0e184d51abe0a344144d7d8c1e17e26afc0c7016a1a1c3458c810a59323606380b500d601a45bc8c9507a2326464e852119012ec641f901b0b9201bc0368069197e32f41e88cc1198a1484034806d16fe320a41fcc8d0b9201bc6be8d5f107e14845d88c290d192ec6290806f02ae2ec4346483f818e20fc6afcd5f07ae32342e4806f1cce055c6c24d8186061ea26bfcf8d00e535f66af83d7191a35f46b6806f1b0a35ac6c54d7d9abe0f5c80d80c7016a01bc8f38d631c0935ee36180729adb055c2e44d698a4e20f26afcc8d203617240378e5902ae35ea657c24b1c81323628b85c920360f4c1ea8c8d195e055c6b44caf80d6357c2488cae9ad332341ea83d32036145c06380b500de01b403591e71b4a383c22687ed0c3638ea657c41b018e02d4036806b00be392c6be8d5f1ad220f422681ab0a42186c6bc8d6d1a5201ec0014c8d87a6406c2e4806f1c0a055c6c146b98d72110a63ec1ed0431225e2e2855c8de735941ec46158de61df427445c98c2a008c00f80150b92134426783b5025a225a46ac6550ce9172641e85c8912f01bc0348c8d1b0e0f4c6bf45c98c2a145c0378023002a36247c085c9112e3a7c1eb88d51d19172626a8c7d029e15f4036806b195e0f547158dc10fda172263ec14f0a5d185628b84d51b0218546c48f8118fa225c294814f195d31f66c48d9700de3a9463e84d500d63a7c7248dbb08220a4c1228e030a52053c6fc85090fde1f0a6cbc06d00d60f547158dc10fda393230ac0c7016a01ac6cb861507a639147278c811b89393e28b8d811b2e18541e98ea71f7e1fb47274fbf8c2a365c1e98e4519053a9e036901b1c4118560378c4d0d1a37c430a8ea48fdb106c02f81ab09221fb4001c0dd05261b5c7b486c3000601ca6cbc06919ba20f428b8ea709aa053c2954d819b02365c1258d769f0301bc7538d8707aa3632753c069191936060348d811c4f389c66e4ea3a036335a713c06f1cd20f4c80d8e5e9b1301bc6c48e690e230f54739457d8afa1c426c0cd810a2d364e1e98e9a9b0313540a7852b107a202a657c06b00d232bc6838c9b0a121244456489780de01a467f480b8572092c388857d1b251c460348d0e8afb0f5475a45178e22202c44b8d810afa0f541e985171c4d238e72f824b1d35145e4718e990a2e3a52713cd810afa225c7134e3583e61f52713c3d31c8a38d47134e4599f2310271ac3d3018e02d480d8c811d35389e1e983d5004600541db8e948afb225c6c0857d00de008c00a8e9f07ae0edc7464d9985323e022becd81112e01bc4058d990a3e37e406d857d20363a3401d807300d601bc6dd851f1bf2067406d8f8c9be302d4063844c9b3301bc7514d9380de3a941258e489b2306a47df4d81912e01bc0348d8119fe01a401180151a0e0f441db8cf28fb31f647964d8980d233726c0c80b112e22fc05a80c7089a145c0348b8f2012343a6bcc0151f0a35ce2dc868c9adf178c3514cf98046005432683b891c7008c00a88d589020ed244bc80b00d2225c46a851b0a42344c0348b9119052356388880b112e235403488e307a2055c24e91f319ad33be20780691ade331c03f920d0c12481c67c91bf19dd35be0628069004235bc13985b50b4248340408cee9adf16e413f920d00f631c2471c89700d2238c3884873875e0eb44394c8f8cda478246ac069112e01bc6478710912f202c388889711a935ae06380b51ac71854226489787a60f5c1d180c7016a01bc44b851b0a423aa46278c80912f01bc44b48d590161c4403788d50a36055c24e91f323ea3972682cdef07aa37c246ac06f11aa055c73548d587aa2354290849d1a0935861258e449a0b031c05a91f31d3a310c64048d582ae39d2466ce5d0a363982405c57d11aa202c6b088cc9017202c40887111a0a1c4446a880b1ade358c06380b500d235cc66b83d11ad6336a6b9c80b02ae1c426b7cd6300d2055c6704d63902201bc6b181571a0a38126b1c023002a358c23f83b89ac70f5406380b500de160c228889782ae479a405c80b112d35861e188ac912f15f403488971ac247cc1d78cf29ac315f440888d711aa0f4c44b8c850ced23562be806f2036202c44b9209075e3a3243ec8d5087621f2647c15719b1202e2be8711024e202a63ec06f00da389a388c06f004600543888c7d1b0a0edc8fb4c858f8e1d7c23c4c7d80de1c445d88d89018e02d463e883d0a2e320263ec06f1b151c4606380b50e220f5463e8d971b22366463fc51b089531f638883d518fa20f46c783d51aea36346b18331049635846b74c7d8e220f4c1ea8c7f190a35f463e8d8c990b01ac034851b0a3e058a641c0c7016a3206804844c98ff) (ReplayFast.packedGroup 6 0x6ac74391f317321412062c16f00d2004c4028d0707a233cc09881f5015613a407f840f06f6031406180b50fca0dcc0ed86fb0d1e14a48348cd51f7232940d1845c82df01a400988051a0e0f44679813103ea02ac27480ff081e0dec0368cc3018a030c05a82ff060633a41b9868f0a523ee40b79069194a01f437d81a308ba335237dc013100a02ac125857c88bb01a468880e50bfe38ba0b7c1db026302ac00988050afa235c27480ff00d2341c207837b018e030c05a805f03d6202c638813101623da437d8491117e05bc776817b194904c603480ab100a341c42181ab0262117445648438156004c402857d00d2341c27480ff081e0dec63880c3016a07ac40588d700be1c940d5845d0656210a46bc06d00d2330c14988d698e301a407288d784963352405c07b00fa31e40c28ca486f701b40348cc300be0dec1bb8cd519d20a4c072830303521c9419387e4900b004c06380b5089601a428f8d0d0922076c40240ab80d202ac6398cdb00260f4475140ab8026031c05a83d50156036c46b8e7d1cee202c6f548d78156036c06e80d300260f541e98c711c7a38ec6a588d71bb931c606380b518e2186c2264c7180de004c1ea901b23cd02ae274803700e6004c1ea80c7016a02ac73e8e77101631c2055d01b015531ce63880c7016a202c0348e2698e313a408c806b00d20582466d0610895040e0d58491026902ae36186e900260f541e984e900d6397c72e8da501fe02ac29388cd1bc612443d540ab80260f4c1ea8e5d0d961ad406380b500de01a4228917b0bfa186c7378e3b052e0af2009c0c7016a01bc00980ab020631c480d91f51016399a638c4e900d6040c034811902cd040e80d810290fb1b14371c6e30046005443e83b497632e641da48d799f2031c05a801520a2402a3e8c29301ba3642081c0ab002601bc0818ea51ad21aaa081c0ab002601bc3e8815d02051f4606380b51ac620f4292806f0fa21a32405c52708951f460ae8c4c8d573a3c1eb8ea082073a341eb8e9e815701bc0558de5020637841258dfa8c1311bc1da43a5835220d2081c4e900de02ac6f2801300de01ac6cd80ff00da376c7c386c30d8a1b8c01b811d08de47cc6f783ab074a37ec1228dd50fd21aaa055c4e9002600dc037806d00d618244058bb1015606740cf8da71b4236e46d183d70a2a3e1c6d88dbb1b7e1b0c362867b1ec21b8c8f9846f023a003408182190fa2127446b4bb1802613a406d803700de01b40358c711cce38946dc8e4701fe3e1c3628d7f0dc6141c08e846f17623a7a638c01309d2036c01b85151afd21f6237811c9017004c06d84e9006e01bc035880b0a2a31c443e8da698e3202c28a801309d2036c01b887d18e11456283851498e301bc035824b1b7d202e304801309d201bc733806b00de36e40ce80ff01b600dc40580731afe1b1428386e3023a11bc5d8c337094521f60ce8d7e90eb125c3b690e4907f067406d8d7e8c1318240ce806b00de06846de84e900d2046441e851b02c5182606380b50896004c27480db006e1b9c30447f38a4235e2373cfad0e0518262838013060b036c0e3401380de01a4274806b1712336464b80ff002633fc1828cab033a04d437687030c121b9c67e85210fe603546c247f38a0e01a4037806b192e1fbe0ce81c68dcf141c034806f00d6325c0ce80ff026a1bb438180e3038d1826034806f00d6325c2748cd900260c14655819d01fe04d43768703107a33f407181c70a2b1424373449381aa023a182c06f00d2057467f401380d201bc0098cfe860300f408e41f78dca1be20fac023002a133c1da401380d201bc0fa8cfd0026336427480c7018602d4011801f002a1274250815d03ee145426484d11a0206041da83ed013232846768cfb18e601147a541f780d201bc0098cab03ea14b426a91f319da13a4022806900de07d467e80e300d6325c0ce80130a0e03fc0368cbf00be071c38186e50dda04743db8457074a0c0418284970ed21db43de87cf03ee19dc3f986ae83eb004c034806f09d20464011801503ea12741da887319d90f6e01e80d5199907d60fa806900d6058a0fac06900de149c67f4013907a01a40378cd9066e01a40378cfd09d233640358c9719fe057465586090a121044246849301c603fc0368cbf11ae0f6c02286710f8a07d443e87ef00be17f41d683a708861d6c009460980de01a467f84e90232031c0618d0110221b9c27e84a311ae118c265865509120e8c1edc6711aca0f6a274c0c7016a13a4225883f203601bc034860919b2335c1e88cda8c13406c41f860890c301bc0348ca9195a0f44655482980de01a46818cf707a23422304cd6d191517261e88cc08a2f333c1e88cd289d320fc80d85c90a2e01bc035806900be2ec4414886109d233b46558c971912149c0d58cfd031610446398d03008203641fe824b19a20a4c3eb44e99b06357c035806909d2321c64a8ca903561244293868d19e2062c43a8cf718e2036467744e980d213a42938cb11b06357c6c344e987120f4420d8d831abe141c06380c500d2017c6458c99195a34240d584910d1a062c63b824b19a6324c3a1877d078a13a42ac855b0d1e342c30485f8992701ec14980d70dc12186414883f20361724037806919b2335c65383d10a4e336a414cbb10a0e20fc80d85c90a2e01bc03481a11052)) (q (ReplayFast.packedGroup 6 0x1fc20080c309aa238c0da87b5095e231c20287510eae3b343c28bcb106205ec140882d087a143c0e1819304fe024c04a8dcb1b9a10ac884428189aa1a2c27781e111ea22e40c9865b05021a5c1a58f96880b100404088e310461a2c03d84048f6b1004411868b010201ec3ba8757080b42ac202882d086a23a429881e1179506d606185b711c61354200868b00fa02045e581b50ea23b343b784af105605ec56d882708c6131c2d085cb068a207c1a5835b1e5220e228ac43d0a1506d62db8823010201ec20381b50762209a0dac08100f6208c2028435080e0e8c20090ab105a16dc345807d00fe235c298848b102606d43da84630a2a34fc2d08d388187030c47148e98802208c46b8bb11141238e47185b71041238e20088668c0b020445c8ec3118d030e200882311d220b485587550ea21f243b08ecd0ede31cc0618c7518ee18141ad88e30d4931de345817b098613143238f0106860d1c1a585a111723e5447a4c758d1601f404085b711420ec484188c702f6130c22a84728187100441190ab0eae31cc3ac87b90f0a1d443b7843d0d1601f404080c3117e18142db88f521be231a302c07d010220e486f882a8187030c3024c7388022f2a638c641068118161ad86a7070616f43024c6d85720e0a5e5c8150b6e1fda474c68b11d2079c29548e98802235c56d88e89763020403d843b075610143aa87611e0a22e256dc823010201ec1d884070eaa1d4c3b08bca91d322842db882691af1004411808100f6126c47485b708760eb420287550f921d4c2a7862711ad23a6040807b11e610ec20286770f921d52416c8d30b6e20b2471c64f0cca235e33988368803208c040807b080123360f091a4917f05ec2f848bb8c823c02456c2cd1f2d21fe175831c90e70cdc342482390e616dc411487d8a26181c0e182b9070921ce411888321461e8c3d287c90fc21ffc42782cd10e619dc444487386660e141bf887703c20d2c4398f9510fd21ce1ad888c90d7126c3404861a11a3b0a421d0a30f4e1d641d68406907b199c8cf482986be4732408c03720c9202e812816a900b10b415885a70be91fce21981c10d3e14023f8c1f323851fb602b812c8fd70ec488f47e9899e1212355c3d50d551f9e1a382751e051f961d68ada8a2f00d428b47ab80d2039c777471b8dde04da37dc1ed053e0862371c0e720dd17ce48183b1120917c623184c28b93151401841318ca204c22bec56b23a508061008f0c8a2f034c7d380728a2b060c76444e989a235ca0fcc1f9044d11762f880cd0be5031e1358286816b194c29a91b30ce500562ad91d8802702d400a801300d6031c1e9901b1b69031e0358069193502d600a80b5002620f422e40b5802a004c274851507a6145c290806b018e02d4346901b1ac636da28bc06b19f22efa28ac0150026406c64644e98026005422ed01b00d632641e983d51b6504ce22c847282631b0434940c5807a4082055c51b20b9005680d801480bf12f40c04015818a005405584e90026031c05a813100be112c0ae813308ba03fc28d849d10e606740368069197a333c67a829301c2124420d8f6888bb01a45bd8cb11ad6031c05a88cc86f7141c2254311833a03847b4416f8c9a192c25141338266031c05a806908961fa424e87f30fd60eac5c3413380fa020403d806916ea31b463a91df190631ea02fc013018a04cc03481310a2e0a4c00a80ab02ba2184070819d09d203fc02f831106f605bc0e2437b80d201fc03e87e71996328c19e83828623004c062813300d204c428b80150156057443084e901fe0f4428a829301c20674034805f03921c0c0b786ed00fe01f48318cc7193e0cf467241f584be1c6c89e416f8e061bfc37686d7078204d2098c0c50156004c2748131049620a2099c06d00d2172465e413180d2092c6f886131a2a01b4037857900d203fc036805f047a331467b8cb90ab60e2402281ed0fe21acc8ed40c5802a02ac0ae801309d20f4c0628131203637dc099824b1bbd04ce036901b1bb203fc06380b51f0e1b0c374810318fe37d2098c0c500260f4c27480150156017c0998131107a00dc07f851b01b6406c7ab81031ac23a72099c0c500260f4c2748037002a03fc036883d0a3604cc081901b1c4504ce06d8f56818b004c2748037002a02ac0ae80c501b604cc03983d507a601b40b78e1e8267036c1e983d5006e017c098813300e632bc0b7c03701fe21f2099c3d507a6406c74b4131833a036c07f8f8705261b0c36386e91ec21eac1e183c120fd03161e9806f2036341200ac4e901fe02ac009811900da03141ea8015026215f471591b50496393406e8f8705261b0c3748f61048a381c38481ed05fe086c08188e91d6504c6274811900d601a40b1901b002a147c062801307a601b47108e9911c61fb48384015802602ac00a8133092204c2099c01501562044198886a802b031c05a844b0029030e0e18512802b004c06283d507a63a542748119018e030c0118015026612447598bb109f904ce27480c500260f5408c806b00d222b433b81630f9e070c3c3851282630cdc45d40c589d20464035806902c602ac00984e900d220142be8d0707a2103c67988d702de31c409881a9018a33a2098c0ff00be04cc39286eb00021b8a062c0ab018a0c448f080690026201468383d119e613a408c80c70186) (ReplayFast.packedGroup 6 0x33a764c665192633b435083ef237a0e74261833b0c913a9e12e908490570d6c63844bf804616e4743890f004616e4743882b097e245223cc4790f2512fe01185b90d0e481c3458dbf120212fc47f865d05ca14dc8d4878b0d6e115c4834471876211c2415c5b907be14dc41583b1121a245486283e89d470b6c311431d85d6172c1aa86690652080418e482b8b72240a25fc66f011234542e584bf105645046dc80309d1f13743494e878d16053c3c24e6f8cd20ca418e4e4f82fa0db47f184c29c9b1e5c3e24e4b8a6a194c76a4e4985ca198435b4e478a7a171c6604e4585b60dfa720c20110fd38be2c0867e9c570ac41a04e2785ba3f326f8c6690b0e0cb433f4c9f8cca1a82011c0231be2327c48084cd19b220b2712c407232e1552711c4351c0b16f43104df19be2143c011890f004637c42878e231b6e244c48a85f32006240425b85cb1c0a0d1c1a288ff0fba19141a5865d0d2a16f42e38cfb1219388e28789150be638863288e1fa15238163c691a68a1f13342874df9873a471a411c2db19950fa629e85c70b2108163aa81b58ea6153a0a7c823105606d41008089105a05ec0c980cd01960fa477a84c3032a3c44102863f027a053c0ec831f06e537c6011825d07be36cc4878db3210a1e8c3a985f3234d37ae21680ce9b4319bc43f4c83884210b42c3861c904700ac0168822907b014c04c4023811236cc41e8df11bd6400c25b8345068e0bac6d08c8319da0fbc01182d7019e0a2407685870c49320e6f88c8306e5368605b80cb07de007404c8da09bd737ac6d98df9193e24b26fccdeb1b6620f4641892c9bef08942bf4df585a20a1a6f5cdb31bd6327c49b8db31bd6327c6e291b1127224d448b853d0ca60b9433a87c70f7a115c4974deb9b6620f46418dea9be302e406682c507de0a2400e809899070b5466582870512014c04c80b901da320a6f5cdb3126e36cc49c8db3127637ac4954def850e0a24312821101da02626f5c5371bcb0ec42a78ed31e5911e63b284789bc31fac168820b050d3766264868c999710846654dbf88d605fc261483d9b6620f44aa825d1b660f7c29b90850f4624f449fc7530e5120f66df8c9f05aa24fc41e85871bb1377e21c8c78927f36fc64f82d504ba36cc1ef893f128e0ec44c089831bb7194433a87c70ebe11e4238c2fb0cea1f1c3c6875f08e211ca49fd0850f461e9c3a987591bb614dc4a5894d0ca2377c48c82e50f1e115c49f4ddf86aa3e6264fc35b193e1a9425b88ba9bbb10841f74ddb87621fac203820b01160a3241ec58110793766312861f08423f5a6eac3b1016937161b48dc18cda1a926dfcdb3125a09746d983df126e24ac84283b10f461e9c3a987590fd6101c105808b1b0533ee2c08cfa9b7b0b443124dbb87623c126dcc2eb220d36de1cb842907dd36d632383429b671334657c17b195d36c60c0903498e331c43524da79e2a33c26d1c341037206026d0c2d10511320e64190b29b3710842944d9789c212aa6c9c0cb06e5114e28684530ce13646192831a9b131e8c3a991a69b0f1dc486a4d8585ca0bf26bfc4591afd360e168828c839b07340674d7f8cea1f1c3af877108ea420c08c816d032935f631386709af303dc0c94d6d8eee1f8c3494d6b8eca1e4a6b4c66b0afd358e8468cf09ac32c14652cca50fbd357e0db810f0301352e3188474992b0d6c64a4d1586aa403a688c42d0bed34363e386769a170d2c0b683429a0b1e84680c7b10c0133f621f8600960b19642e2869295ff2bfc5824cfb8cce15d257fc5c515fd33e62e085c7160133d65498aa314de2a946778a8899e311648ca4cef88b24654328908c99db19948224ce588b233948414ce988b24654672cf1b08e53366863904499ab138458e4cd3a0f61f1a668c369201d333e1238624999b44a466e477f8ede1dfa665c42d0c41331e4058168998b0b4c1464cc38b7e2c0a660c3c30ab9166629e85c70b3132fe2e081308b2f1e3c3d18596997b0ebc7824cb9859a0a32657c4c30c721a32656c5c11d9d1b063608f94995716542e08ca98f4a1f8434a4ca58f923cb2651c1e70a5932862e29130993f431c3524c9b8f8e3cb264cc6511da9325e1588622992b1a9c352866b1009324e33286a4991b06bc0f54c8b83860d2c1c14c89856217da643c013019d320e77d85fa98f7016c1db40c581aa031244bc659112d31e61d6919898ef019489a4c758352413a355c4350d551eae04187aa818f16dc063430182020c02639c03f011d2f2e6c98ea4976317048d141a7834e472a56dc0f9224923d601e808c8967116c25942bf81c20afa3e0c4150f811efe14e87be8f77019c3dd47b5899a1ed245fc4cb117d017e0dd805e892700f424948ed866a4622474c2b52221238e0e08fb891af03b482547b780c61eda419c1bb20cd027e2dc85b5036a027c05d809d01361e1400e83f2813f16e42da81b507e20fbc3c2801d013d06d6202882b0135030e06181b50b6a16dc419484380a6084a41cc3f107de118c1c88488905b0fc41f7839d217920ae00d801d104709cc06683ee903f1a2c35086a70c7e0cf4261462d8c5a12c23dac17b09891e16345850f82f6130c3238346880b02e405d8273005e0fba0dac0c30369100621982818562033a0dac1b51046020403d8842836b23b42dc88308187208c345807d0102)))) (q (q (q (ReplayFast.packedGroup 6 0x3940fa500b89c21a4a6cbc45b1b2d208e33482eb068208044114fe3893e320a7efc58522fd1a0e2c286829f7f070c0c84fb982da33427d6c2eb06d20d02720c5cb06aa39027d0c3c3112d3bfe1c883f299f7125c64ac76b0ee520ae64a882a99db194432b8a4c921f280c7d08a0685ef08047e44023903e0fc417b8405103e008c7dc890e9907049c245481f8046101432684cb0d1a16e445f890e880b008c202881f099e126c29484211e960fbc23183911025207e7d6840507e20fcc00e839d005e10b464185b9042603341cf8eff19f63e341138ced1f4e0f7c40f89a91356378426c89a69f5b008c202849f1f7d208e197887e880b10141f98391073a008c66c840507e210b421088231f0e3eb2411c4050046208c7dcc3f3073a0e4466c48239046244a7d6c8231271379627084d916453756100834090c30d1c1a182af04e5208e20280231046218266cc4d3024e122252ec78d0e51208e1f883f307220e7452e868b10452976244848302ae054486e4861880a008c1f88a5d1f5a411432783df10c2134c66c85b90cea1f1c3b889a9134e3b0c4d2486187be24cc4988861125d297620283f3073e0e741f8842d0196033477f80230c9a0f7c29b8fb90ca2379485485370c9a1e84842825d1baa1e343948a5c9f733ee432786570c920bac50f4fb98cea1f1c3c68fb89faf10e42854fad899e3eb2751c6450681101620280230996193434685b9117e244a3c4c7890ab9101675180230c9a132c34685b9117e10143288fcd1205101623184cb098605f4326868d080a16e445f89149f9b0eb470f4fbf8996118c2418b990722432a202c35b08093a8e7518023117e24027dcc72914c93eb6210849d0a513d5e070920a9d47008c685c64d0b7247e24cbc4cb08c6016c2ccc0570911027e6858f388047027c0118997139d008e2cc80231d463d5a7d3c58706660b6c1294ea387e210b421085871d450fa62e383e91e9a44c27c6c64b05d619a432445999eae166404f80231dfe0fc41f980cd084210b4017839f1f0e09cc7c68f8713a53e36210842d0b963e1c4c78657084210b47c383df1f1a35fc320834702da42a43b889c909623e6622d89c69f1b3e1c4ea8de513993e1e2dc90b29eaf008c04f83f105ee268a783c37306813c0e7838f2c86930bac1a44de587d21e8c3e48f3a9bc30fa47a68d6288e30b948ba409f813e1664238802319da0fc22ccc02306b616643534ddf875e369e8d491710f2511c6011809f07e20fcc066802f132e09cc2384cf589a206041a34cf188b233be22b8b1888e34114327864107be11c24cbc02305ee0fc22ccc42d07e111c61a3816d08e21f1c33889c313da12fe1d88ce488e31dc484189a685ef16e4678409f80460bdc34585b9013e0fc4210852d019a0fcc0178273005a032c0f381db097d027e17b85b900460fc41f9839f085a3bfc1ef809f19f611c44df89f31bbe27ea238c02305ee0fcc1cf83f1085a3bfc04f8cfb0b720334017827307be11c429b8cef063a378467a84590b32265c4f882e50cba369a67ac9e51bbe279a677c9a70b3226aa238c5b908e1326e0ec819688e30fcc1cf83f1085a3bfc67d83df103d027e01182f70b720f7c67783df00460bdc2dc809f07e210b41f9802f019a09cc3458cf501961a1c64d85cb1e0619447ab84591bca14dc4dd899507620b9435b84710eba11da7abc651137232161d8867508e2321264dc02f04e60e7c1ce8eff193637566dc8373068219046bfc5830ae933d61ef83f1019a0fcc01782731366172c4f78a0d122a267c32b8d7e85ef008c7ab82f719ea008c6ea8f4b1f0e23344874f879e963c6c49b4cf585ee008c67a83df19df281c4f489f319de281267ac02305ee0fc4210842d21660f7c67a4f81875e11ca17bc2f700463d5e64183f09bc326e42cc89bc903f27e45008ddf1389166622c853d0b8e19641f485990f461f743c78de10d290bde011881f1e96375417b4f4b88420fc217bcf4b05ee26c4466891285ef0bdc4d388cd12113d2e48a91a503c226ca78dc1db234937560118dd485ef11643288f2d0f8e1d7c23a82f71e1b14dc3de4dd587e233c61688cca99370f7c64d8a8d19e22a5264dc3df1e1a2a1432889f11936166629e84590ee21e843de90831baa1662786ccef134d33c667884d90eee1f8c54e8d638b8e1964349481f8046207c6b14f0393da116474385370eea1ddc3d2908504ba172c4ce82e50cba18ca77dc2e511e13bbe33a87c70f1a46a2769c3b120f536861128da09bcb116429b865119e213643b987750eee1e3c3d287e305c6421487f8f389ac7358c01183df1366269c4d48cef1361358e0118d6305aa332c1f84d638046358c7774de186960b8c1a04d6387be358c54a8a8d19e21dcc3ba87530f4a421412e8de114c5358e6b18a8508b23b4c52d4d638ca2358c29b8de514b13bbe01183df151e299422c8ed3876211cc3b187910eae1e943f58407210a082c045825d0515375612e8dd49d9309cc1a04e8793da33c44fb4dd582da36c61718346903f208c1f844bf830236c41a2402380461a2c25f881f1c9e1e14202835b1259207e01185b91d0e12fc2dc8904897f008c25f868b1c9e10141ad86871d9237523c2c68b0f0a20b4216881e9bab16e44d891b10b7226846ea89aa880b481c2dc80890d4e31c421685e1080a) (ReplayFast.packedGroup 6 0x14dc46f864705d6267493489ed08b249243b98e8707c2270a46fc13d140a283446f89ed08b213647df816d229a1dcc3ba87770f4a1f8c85589ff249226741aa83270cde207a924c2e50cba1e3a7dfcd15068626741a582e50cba451479448df827a05ec26683430696283492489e102323efc46f52818662437293fc8e10c8e49a293ec13d13a5488e2e092231e9b3d342c9527b88aa43aa6eac5df1ba949e64d689a7131614dc22c8efaa4ef17748d8861f205e1872938c7370d9936266c4926aa4db03942ff82971e89238690888e09df7195c77d525984ba16f42c95255a4aa14dc5025255a27a2674925c8ed0ee5238692589a322e226944d6865511c20bec891524b82f633444d19171134a26b44c589a10caa115c29b8470a2ef115c92a5171827a26c2470c6750f8e1d7c470847508b229da884ca5514da0eb405a508d8b761a32717c6671c5d411e92c911e9bab178478789bfa11a033a3d7d0b507fd0c768bb87ae827b04f418e89f290ff0d2c78a481f85d6375443f431d903e04f44df910913f227944ec831d0a6e138422d89bb132a0f8447690469e2b196c22d84e1222e1a5a6c3c02b22e128de649926109f928be3328337032a064c0a88680903f13340bd864b137e4404346881f0b7526fe09e89a8903f05ec934864706860d6432584cd0d1a207c92587b49333134c93648ed85ca198c3c746998e921e4a09ec13d063a361c51b8f1509b21a6419a81d907020d2c51787dd0ebe26fc4ee89990cb6116c17287bd0a6a27ec33388ed139e0ec40994699863a3c540ec92330d31233e46786969e2b281c29b89e3138a267c22d83e119fb0b943318f151d851a6619a81d907020d2c26c8537063a1a644ef899b24e2196c22d82e522891a662e08cfd0d3149d61998fdea4e73dd48b0526d91da18fc9364a2f9f2a3ca451752719f2a3ca45184a379b0e49c409e89e9146e27ac0ec9232946f27bc7f085c1146e33f63f086bb19f928de9118a36a4e304f46c3864b02f61334934868d0c8e0d1c1a183592496053a937d26b1e9a1a6209ecd87027a26cc26c89a1134a26b41f08ec30ee21e047eb413d827a269a51bca37162a28ac2e0882306961a6251bc65b1f2a1a4c1a585c1104628da58bc4d909ba2c5a7f0c4d91fc149b6093849f090941fe26c907e995332a4935c5370b253dde2e38f76827b361c266817b24d218fc3238861068e006c10091fb029e40d4281888101760cbc04d831f027a064a89fd13f10c1053e266817b029e1312934c4cd02f643ac26390352351499e1d78132a4cb1ecc3034fb7887e3eda931c3af08b2369a930cf1f0866324a64ac4d71f4a325424c525b885613f28aad1b90b213f8e23b8d6b234d361e6c3910102f644226c3d25b1b0e3f8a84fc4d302f645527f1c9a309a6269c4d08463117e05ec21c83ad098e13541ef909e9b0f268c7f18f25134226940b684391b0d497e1f083fea4bb0cdc900525b935a0ebc4d284571b4d3a9e1f083b1026633943b1816d0f4a3a9c1a352598ede1e2a92bcd6b0aad49561d88da6a4a710ec1ff52518cbe115c8b9524f9f0a41dc0c9524da352131a925c503017607648ce5249941a22cc4f052478caa424a922c0cb0895490e2de84d5193d48fe06682b1247d49060b9843309f948fe27e86a6a47b032c227523b88560fc291cc5c120cd43868708f04a46f13641d58439246b3c9c0995233866643723dcc7870f7148c68fd922f80aa0652916c3370cfd48ae44080b703664672440c34711020d0a85cc15d217148a61b48822a44f1e5c3d75225854a0d02911c5c10cba1a4a880c35b220148861b98f10a43f10ac1f7521d8232064290dc0b9233948663e6879d0abd485e26a850aa42b077416c8382a42707bc357871904bd36c612e8db0a4230d6c907c3312295483622c83e1075610e423983ff24131d5c3b14f3d9e7a04ca8fbc32723ed47ee0c8819501d2026a8fbc35522950eee00d83baa3e7172c100866d20e1479e0278254a29b11648a651e189b23c2a183c2e50cae0c1a8efcf951e5228ca81ac0bd2069207e8d4881ea3b344d41a0426d8042082413680cea3970f1c2bc51c7810a009c43051c38856432a792c4d3024e3c948a18194a21319941ad90d51e3e10cc27e80bd2211361e7d284d71b0d46fe1f891b5885610b464f51b38a7a16fc2c9477f8a161dfc25751a98856140a8d1c3e12151138e1f084e2a33f21840c881950036077404d5199836606428bfc343068a021c89a517b810a021c1a2517182ee218289ec9ed1f4a278289ac2f105e600c2894c08501060652892c1d7032e039c0b142f786d219b417b8340a237195c32a8a12a2030d141a180870c82440245dc8bb21a944461ad8380a21306ec81a510186b63c441a290e585621a8a191c2eb06d219b46ea83229ea704747a981c6a1ab0d6c35250cb87220fba863c5c10ba143161f08bb09fc7134c7f150bd89ae361c76150b39ee61a4a855c53d0b8e4404898509f87fe427c28550a988723ab2846c1dd0705326e0938c9aa0ff137453b507186aa0c9c43f506f82da3b42834c4e10ba1419e88d8f2ca0a31714300504f8af615dc825c431078d40d606481c11e21223e21f888f1e59138e22d84e121f612aa0fac5c10cba3cb476787c70f9a1f141a6834f0f421aec76685950b22180c30084e30a7e)) (q (ReplayFast.packedGroup 6 0x43aa4c9c5bf198121fe2c3867c905b3e8c22148238f1a3402319d263134d11ce4c98823105a27cc43f863316622b7c5b88b4908ae0ec427084730eba1dbc256816d13c518ce09e81e109a214dc6ea86331d4e27b2319cacf1586243c270865b0c6646dc5124dd596a23a9c5714a15a17214c243fc13d1326208c41681e109a205ec43f49f39326208c4168aeb160e2ad429b89e302da05ec578890f07c23b443b987750f4a421412e85cb11da28a24f1c13d03c2134443fc861068e467c0c9801b22663e144f18384905b274c0a789f31519053e0bd882d110204f4268817b10c2006c8fd8343068e0abc100802f0042471c0a781db09da493c29883ef0282055c263863f063d20b609e84d1019613c441687b4904704f426890030b76208c0f0923290473b2c0b6817b104627a45378a0714fa116427084ad0ee61d8409983b114bd208e765817b142a208c5338ea714ad208e765816d08b63e342708dd51e7221fc4114f3988b63ce27c6c9d51d4e271250ac9d70a6e04f426890030b7627bc5348df108ae196c52c847114293b2e09e84d120060d0c43083472456081c7658f8ca06b05cc81a463391da0b943b98633095a1d940b6921d08e941c632d865d14653e7e32d84e108b6445c3494f9b817614127ccc36d02e60d0a657d089195d3ce652a8a6f1422299c76885372495375625687730ec2499a65fc36b0bc21a8a657c14b0a61264e09e91c709a2264c0f0910106b60e0c0b98341054a09cc00d80212266065c64586350d1a16ec3068f0f09e61a9a645c35b06820e0c152838121aa3f4c4f1c1570a61264e4f1899293e7281475389c293c726b44d18ea71341264e3c28a8d0f0a48a44f489931392275c4dc853705ca198c22b9174932b4344298499188b23e62487c45908b62baa470c36b21ca0d023c2c13d09a213bc3da8785195d20e62698484893346e4768413d893204f44f942f786b6440435181731ba904f609e853709320bdc17589950cae19d43e3878d0e5226ea0fac5371df632fc25381f4827b04f44fb849985ee126441c899105d6238467689ad13d2281c26c86751e72243a470c2f70932264432088e113592646323817b24d244044d64839893204f450246c19e1e0e1224cc83905ee0bac32082e30c8e126436088e1191614dc4f1865109b232fc7cd899108b626343c783e10ee63b0a7cdc4d90ca23bec33a845b1e72277a4f1c9e308b649f2645cc8b13dd3d3694289d49ac707649404499893220e429b82f705d645044d3449985ee49fc323817b24d243ac27b84cd098e049c24c49e58b2246e425748df8b8210fc785483991be134c29b82f705d60b8c323813d22e21b044ce89e113da198c22d878f0ee620e489e48e186b6440486a92410d4520e60b681271f3d1b060bd910124d11266269883885ef0bdc4f988e10a6e0bdc24c86c1229a358c2e591f304ba0804838864f0cde27644f289f913e213842e38f4d0d25358e29b89d913ca26544eec45b1df5238617b813d13ed17262a185c889330bdc4f989dd11be0bdc47089cb0ca219d44f2849913b1238647082f713f1277647086c124d2115446f82f702f634541a3825d06860d2c26685371df6477c520471982f60d0a360c2f71351126622c809f89c2027a183cf9b09310bde3608d6305ee0c1c26c865113ba116c38c430785ee1b046b189ad140e424c4ee42f78d82358c18382f6992b4a044e843078a6e136465f830703b248fc22d8efb192a46de1aa91b6a47f4a044ef4c95a502266a38cc09f0ce90c1e26c89a508b6027c796420d8a6e1644842825d053a0d041a5830703e6097c38c870d0d5e366410688e485ef325426986c11ac6049c17b81d9032205b4908924713c50bde29b914105ee26ca8a0c9a508b63bec4c5409f8f8e1f143b88ecd013e12b2849c65521263c0279cc7c50f9e3b343c38f390a1a0d2c0e18fb4a12705b48494fe182da491a4f3c29501ca3d1a360c6c11ac649548a68c8b13cd39061928e409c8b0c947224c8b93d219447f089d7197e27ac33a82db0f8a1f3c76687871f2a322c28649e7a4aa45344f78d630d8249548a68f0106b647cc0b983411f7e48fc13989e904ba134c326853713263bec33a84550f8e45043d0866b24d6279c2df80b513d60e8c16d848903060e0a92ac6c11ac6325492a92890b960804838866f13d23f8494189e6a51327a429b89c91326275c943c4571df54a0e2e38130a4ab358c64a817b06860d1c1a5925513ba32966528f94a4ab133412e834b02f6477e79687c70f8a1e8476690851e720f7c26a84c48d83477c4d38d6302f60d0c1a586510d8226928efcc95229a269a6b1d283094a04f48b891df23e6172c68a820102da41c43378a0d09b2358c3bb913c9ac71f8c5028d6313fd477e941813d250e495426c83430696477c3ef8a05133a278429b845b24914a1e8b89283027a4a1c92ac16d13c2129422d9254a50f3c04506528391be04f44f6914d82f60d0c3268463117e49a434e913e9f7f195432b8a2a9b2319447774c9591be23847df914d25064a1c68a816d0b9608041aa89ef08b2364483889e3025e193c64a5287940e14dc942c9ef08b249f2941c8e1229a281c470926908aa377a93ecefb133d453647089d49f7f23844d94e8786e60adc159857891bf04f44fb813d24fa23848b88a0d140a) (ReplayFast.packedGroup 6 0x4676332917f89421a02510c0590769212627a852c908f03dc7c943779436288486a8a211092211c2798377143607a41b1437786ee286a521c26506890dde27784f309ea2884424884703d207841bb80cf0d460ac44708345022606023f4c49d0fd128863328a4b0cd6290c32786730f8e1e3429a87291441435e2ef90d686c70d8c35186a5070245d61bf9171855644b21b1c36306c2033a8a6c4ef0a593ca626c8f28998b024c66251418192032c2fb513f810a02242634bcb9796343a08bc63f0c82045a164c2c90bb6188a827c66f044a413a89ec0e7013544e60c7910302c144a637b86c4a24b0784839511788b211da87fc66f0af543de2698127225136466f28d9116814396018817722fd43367da8500a1730cf40c7509383662202846c5db0b5941c62ea85aca08f0214043834680bb049402e503583820d0a4f7c17913dd40c628184c4a0370a9415585ac9f6b02dc92241f5963207d45984f8d961e3e345b14fa381fe04d27cdc2d505193e365b88ae3241a2d427a6c0b71f353cf62489138991713346454f399ca63c9673d86911cfd322e2358179191633be90f84c69917133464584c307de05e477a4af1921e33bc5784f1982ea130a765c6251e32187a176c66f0c920bb47654f1d80aa3e122fdc0b9017617ea78cc42708953b2e17780309d4f10942254dd5993a1244681400380ca000a6c8c4dd1631361e2668175098d33b654684d9152933062689002995f19448384c9589a612140ae8196839b075c0e64c8f832605440ca4c8b899a130233dc67b1cb927a621c89e89907024c0c949ef88d6130a4f4c3ab1d29278e049828893bb0d5c81849af82e60d124cac5b710ff1344346486181260b4c14444ad88d20fba191c5c11e150bde4d7859e840f0d2c2cf414f827a13440a7864d040e1a342dd8995027a45740f084d10a6214ac22284470c3240d41c18357190d081e0a7813d09a20bdc103864705d60c8c242848302560edc1c8863310fd0c8e10382eb0c8e0bdc0a7864d027a1344346887f027a05ec8ac88bf13e640d428e921b2441081e1918995029e04f410384ad03b621824e7d23b080926560a7849d02790c8e17b814f040e0c8c256887f8cee1f1c3c689ad0a6e1ca44dc89b713ba2632360c5370e5111f6881819085ef053c09e84d105ee11f432390c88c6705ec263447d936204f423e82f70c66053c36087e90c7e21fa360c13d095a21846f886c090c304f4268852b0a6240d422285048c6718cc4d8481f8c7e120a256c13d08c605ec430802f09591b060e8818311011ae62ff86b88c6704f426885bb2005182e8238ed0895b134445f90f7098d11f60a7864d027a134434682f7040e11f431986470c820bc42428cbf0d4609cc30584ad068918ce09e84d10c9a1a3423e86330c7e4322319c341238e04f42688cbf0d4a1a8c13984f30c1600844ca447d827a134423e864706763c94241447d86da0dac09e84d10c9a471c319847d090a1b040c1852b0a62406c84446c186da0dac09e84d110c244fc010869d08be14a223ec633027a13441b4836d1b0e04ec23e81db02c6449486681968cfb076c2984633827a134464144ad830614c2239c38f0795117e222844722390bde0a7813d093626c2165c5370b21081e0a7813d0c9a37520fac3e11585053e0a782f70596053c17b820708be07d42398ced139e27a41d78f3c88bf04f4268881f0c8e18ec360868c85ef053c8fb81f508e60bdc4e78ced0ce246843e342f788e607d44e7814f220205b40bd82f70c82435426a89e908b212b43b987c90ced0bde09e81e106b60e0c880817322ba13441a082a504e6006c01085bb22661a3483986351915081e09e81e109a2081c31d8641041b3b2c34641f58a6e04f40a781e108e613440fa86470c761904175868d041a3b2c36082f71b223d3217bc1e10bfa3252106c13d09a207d431d908c83eb14dc09e814f03c211cc40f81f5040e0b2c7a686511dde194429b89c9104a209c4c78efb08be118433a82db0f8e1f141c1878d0f423b34396834b041a129c34b42cb827a07841aa8fb4840f04f48ae81e106b619f41a083830c6a0b2c17b802104e507d60a7881f027a0784239820723ee07d4931863283eb14dc4e489d1104a263c0fa8f4c84db07848db4207827a053c8ae81e108e63e641ad83410706097410082a504e619dc10381fb0f8e1e8493585bd0d4e13cc16c826c903f05ec4f1467d827a45740f084d11f320d6c1a083830596186413988cd00423c72319c9eb13de32b491c834b18d9053e4d1814f05d611cc93c813d09a218ec346864713e633020a7c9ad0cfa268c0a786328f0b0aa41b9467d8cfa11cc4d183230f0a49e2191cf99027a471c26883230cda0da46478dc5197e207c0ed8cae942b0da47a049afa1fe49aa33ec67d134618cc4d6467d88e605ec3c28343069626bc4d68cad136511ce09e84d108e6191c171863b0c820bac33e8ea70d1a26c40f08ecb13a61b04502853713da11641d79173141a19744ce46c189a205ec263920722ba0784268817b21d613c4276919d0d82111c50a4ecb86b60e0c30686a29d4f11cc31d813d1bab1344846467d827a134480185bb03b61284320863b0cfa40242984d01875e45ca660c2eb0c8e04f4268817b21d6131c2788089244202e40ed919c95bf128478c49f389de))) (q (q (ReplayFast.packedGroup 6 0x76486e9153070a0b341ad813d205740ac2d7530d817e02f40438085260e0dcc1a2530b88b639228bec41522f94c2628184c9098d0d26043808506d20d22983c2eb208d4c16082873aa607146c771473b8f761cec0d3522d8cce48b2980c32b04a54bfe2dc9002a5fb116c1f088ed0f46164297dc6551c3d4be613580c7051603ac04c52f783423ea297ac3b1234d4bce31b86350c96162411a857ea5d72e4c9758c5ca5a30f541eb92d0a5e30f545f652ef8c9608942c452ed8afe1622968d2d118a14bae1ea8c50a5d30f5462652e7897a3bb2972c0df01ba3072971c78d0aad4b8620491970aad4b7e0bd8d14937f0b4c4df52dd8b7a42fa96dc0ed25b3108422652d785f6392a96ac1e10a554b4e13585ca9ea33d442a74207840e25da968cc4500b649ca967c24d07094b36150829318494b2e0f692c98526086a963c6cf09254b1632692c38766309a960c423257f03b422652bd848a2e0a95dc3b3170d4ae6283844ea56f14d4724508d8c6e1a1c84652b58c76411a959c64d076549862239260a4e719347bf526183ca14c24f2c3e113c945d6939859e9caf15042d64daf9c3636bc1818e569e3f0d6c9308c9322ea3c7a958c333213545d68ba9110a55f024c14650558c9a415225cc39d09720fd274bc35b06fd19ee74b867b1d294ab61338346a00b006c80252ab81ba3eba954c43b0c0d45c62199170a4cb49942ab4ddb8756376a81ac1bb20691f6e14a87da804300bc0138021003647627d8cfb11f5d47e632691f8a54f327c8178f1ea54b13642e843078cb60c1c34b52a3893a122a7a9c0ff033a3d4a950c4c909a2060289ec04922793c4e78284571e25456e22d915a822717042c9405f8b6e09ac1a283410c8a044c02f85b0a0af10cc82b50718a8241c294fc109021a130a94ec4d3091141d62ea9074a5370a7c10e5299833e038c370529788ba17d421986a4a52b108c1e65019864a089412948638b0e218a2fbc5f7203217e282bc2b70bed1c8e38287228c33109430c4ff9899e415a046c03501191b9e38086f71ff1072e37381caa52712940c04fb19f620aea30cc619252303e42264327816e032c2264163899e12740b5852b02c6121419381bf0221432e21090caa51b00649464d3980fe01f469c528f8dee1c0238bc1ef0e2d4a3601683b69e8f01fc1488f46a51716dc660400b8016004600887d4a513107c209850a8617018c032830aa50b16e41435221899213bc2614d9b89da366c26051f78bba15d28a2c05b04250e7e32184c3098e0e7c90f4a5da28a1a5a4b8c4cd200524ce21583ec901f1714407456388760eb41a7c6010f66153a103c9330ac647dc4b8820712ea0d3c52e8972869f0ccc16d8587069e48ca52ec94312de488415c85c50a6a180c52e87b0a4430ccc1bf880986961e2665087890fc10d3e342815b04b5081e4b8896f1266158c91089730b8a20344048207064a3b3c79d891f069e0d349474207a442081c4b949718ac648844998563066225cc93a8975040f194479687c51d9a242c16685b706fe081c4b851f79266082c8fb896f24ea25d43289121075a250a8fbd1f712e648862dc890aa3ef14d432c85c511ca4a0c3c6834b1daa1ec44ba8603066647da1a8c1ad08220d42665cccb0bb216aa4f3c411035a279a7d3c6f30ce11e262e285350f221e7435d854f112e0f44300456392661e243e687c50f3a1aec766928524ea0ccc4b786590a6a48842b189730b8a4a246504563a4ea25bc16d85871f4e187c10a85bd0ac60f0c4ad52218f121f1c93a896f0f1a4882942d28512154a26301834b23ed4a16499928512e625d43c487c51d9a1f3435d87c70f1a0b34945928d25114a3e3e28ecd0f9a1aec30085d12502180a946c5c124194a2e3288933101a2024105855122c214cc4b8826b217e172c2de891f0c02174434a8603035a0d3494052858f121f1c3c692850b0625bc29a872912854a260638970a50b0b6c4ba86510f121f14766861f0b7a1a541a5919185b60cc41bf47898f12242a407c8e525061e341a587b123211e2616687890416203c7968974901f203c0099275066625bc1bf8385069606cc94189730b0e189430f82b7108d4a0e6508f7511c91e2616682871e5a25d493a833312de0dfc32c85350696256c941858712e632842e283c30f121f7a941c33324ea3adc7628252a50303942088f46a41b14dc3c887a5241a1542682cd050b2148263cd92091e0949fe137826502793dae0d7808501ee3daa7e8c0f300d207047e8527d8202066c0b850018356400293cc0f324d3146c75352558b4e3222927c5d70c3d492e2eb85ac8be3132c2f85245893e3b9a920ce170606394a91fc541217d36d60bd8db4a12b190431f817b212a43aa915c3df0b55432626990c8a4530f4c74b52218416239288cc603223219ca90ece112437124470c520da4d6082c12e8286a40f16e416a861ea3f7026414651f785720dfa8f9d0bf04d63a8a85fc5b7217d1ace0f686b30df541c62da90708c67133431947ab83821eaa639c0d718e523d606a88f493df13344f750f5899643d28bfc669065e45fa8b3c08122cd1c9603187248e67067c39951df833a3e8a387c70f0d9201cc002821a85a70b4c16180cea29b13248a651c786b60e0c169910086ef0ddc50d51b9878639a28cfd2771e810dde19883772221) (ReplayFast.packedGroup 6 0x1eb60028f428ef74cac68b932d1a3e34940ff8d2b083a068c034807d00c61b7c7a7855b047a476c68e46f983fe34ac20e932b1a2e068c034807d265a347c2ad87d285334cac68b807d034603f4034872483ff1be40ff8d1f0ae234d20ffd32b1a2e00b40ff81ab202634ca0ffc02d004a4cac68b82990606349c03486f90ab21f9c5cb82ff001a34947a28d2306ea1eb469780df06e6018c0878d21067a346403e87d50dbe07b43bd8d1d03fe0f1a7a2cf450862408a7a2c06926ba1f9c37c8559021e34849958d1705320c0c6938fc11e8a01f499c4fc19a6e00b42ff8ed71a5d2e5e15482af1a4634849ae810e8fcf00b420583c68e7f4cac68b801f004a003481780f91a4e3f041818d1e8dfb0cf469046f9805a0f2a14cd023085e34cc9958d17081606ac2118d2f01be03f403484291a5a020439242758df21c340f98219860608620ded35d0ab6482c39f41a7803e009400680d101be033c2138d2e802300441e24069851e069c69b802b00d206f4113856d1a6906f603493551a460a5413a41a780d20a5c9ab40a7834e34b2034c0a3051e03f40168019003e0094015800d1a3e0a8414f8293053234dc6938d231a42029c067806918d644d419e8d19037a09cc3f382d71a3a44142fa8d330dfa11ac1fa8d2d1f5e44a40d346fd972e159469a41bd9a3e0a64690829f1a4e0cf405382a11a6e00340de8d3307cf1a7c984846b0a0906f668f82991a420a8469b85a71a5a162c14f8d27067a346405780fd005a12a40d386fd0e9e0f9c1c6904b1a55029e68f82a11a6e10b469684311a560e342198d33003e0a6469082931a460a7c69380af0152029c07e802d0032009489a833d1a3212a40d386f90dfa1d3c1f3858b0fce34740f686af007206f298ec6a1061f18f42d54145835a05141878d26a3930a84248855b2391442e209841d083234bc6958d2d01121eb27c9c2ab1f253bf67a787f0801b06f40068d2f221634ac06585cd87ae3bf206fc0df01c61732885c00d1ec734bc37dc3d5037b4cfc635400d837a348c006932918d506f60068c6b266e4cb415c81bd04a60034635815f1a6106f6006932718d500369968d1f00ca066469a800d1a4e06cc0dc81c11a36346469980db00fa06f469586fb1a4a092c8208d231a520a4c01d8f428df7107c20b8d371ec634b20dec00d1a4e06e468c807d0366346c06d81c11a6606f468b910b1a6a4cb468f81990836124408180031dee348c3648faf26c5003669a86fb00193d8e1cb857c8df71bec68b81b11a36036c0db8d1900fa06fc6998d350332032c05b8f630392141c228932d1a3e0a7c03281990bfa183c15f8d37263a1c727b1c6fb1a2e06c468d80db036e346403e81bf1a664cb468f829f00ca066437f87050dae1c3c20d855926be34aa37dd32d1a3e0c0c14f8d350df63d8c68d80db1b021c249b053638482347237dc6f11e9e4cb468f83031a6a066441a86fb01ba4d8668e82411a454d7e20b90b71a594d7607080dd0b9b173468d4f63836206bc7b18d1684eb09d4693535b8472347a9acc4cf0911416e82d8d2a843f087c6355357a6aa348a996d32d1a693d8e7b18d18a6ab08c469253538e823dc277ed0071a5121160de813a8e8300e43a04237881a0e2c1f2421f846e3492006cd230013092c69240078352018c18180070db63e2c386800d043d001e003800910890af62ff80e5051e0acc1578d1f1a42366477e82bca393087c37791c8a6a30f54697534f86ea238a12fc29104bd4c260e0869f0b4e4c2428247419a4a08ac68e473fa66e347209ac73f0e823bdc7a78135001a086a034c06901e2033a9a6c19f052a1b5a9a5c40f081a104c6958d2d1a6e4ccc85b5349884e1a7c28d8502a68f0e6c76b53459c6a44529a1c13b1a2d4cf620d933d1a654d060068218a65309246924e3587aa173663584b982b634c225bc2b1085a169c40283ef07e200bc25b8d7304e50c5e21584b884eb0c3469241ff86721a3c05d82af04ea1f9c170858b0bd217f42e68d36821f01fc71a406b80b62e5c0cc81a1033e06740cd8d331a4e345c68c84250a3601ac042810f0a0613f4881869d09760c5c0ff93289af708743e98f61000235ea99fcd3102be349299ec415081e34b469780891fa14cee03f807d1a424ce619e8d189e8b0a4c0328f44a66f090c69253359de634aa999c56b1a694cc67798d2ca65f08ac692532d84723492995cd25029634c28dec41d237a34da0a2d32b028a346a995c19b22063462994c39500614c9e1278d24a64b156c1c4841d078915a607285ff057915962b48564a647024c0cb4d07819e435c82284250c4133ce6838cf307aa3a52683c3d107a6341a990c1f904b53c662668f18853701fc14d531f89e64112974d2e918b54c7620f86d6877b015432683bca63701640965155a2aa0a2a939c05524e54c661a381b9068107560ea852e817b140405e80ce9ecb40d42814105820a3d9267bc3d507a233da774c8c51dd14c5e00b80270426455498750178112021c80b51f78c8618fc8fb5315887a144a7b7c083010a3dba819c083010e40ca8aac017004e455238bc0e50e2d45561688212a0630f848aa84aa817b030405e8089010a40c214dc29b0e494c4e168861ea05316dc81453118c8219142ba530f8106021c8a850dd866245ec06080bf0112020c043808522ba)) (q (ReplayFast.packedGroup 6 0x3da206fc1ff1c6a34aa050c1a71a59002e0ff8d2b0346347c2ad80a71a66001c09a81792656345c034801f004a002c0ce8d1b097241dc9a88c6a800f05e40d18d1f03fe34ac9958d1700d206f4050821f1a6e156c0038d2705520abc6918d21057a366469787130e8644ec9928d2d1db234a2050c0cd02f2068c68f80a71a6607fc695932b1a2e03f405080df26ba34bc691873f05560a9409c8d371a421bc42ad8efc843f05e40d18d1f2656345c03480fd056e0ac46938d2103520c0c7e541bd82f2068c68f80a71a66004468c932b1a2e01a407e84bd1a5a02040de821f1a6e0adc69381a91f79087e0de80111a32029c69984bd1a5a12940bc81a31a3e07fc695932b1a2e01a42ad80071f86349c2c782af1a4106f60668179014e34cc9958d1701fa028406f935d1a5e348c39f82ab054a04e469b8d210dd61d3410f41798346347c0538d3303fe34ac0068d3102f2037c9ae81351a5e348c066851b0e7e0aac15284fd1a6e34842ad87f11162087a0bcc1ff1a564cac68b8d31014e34cc0088d19003e00940de819d0352346c69384b918d605e483b935082f3147405c80cd1fda3bb41b08179191906f60de8d2703fe34ac1e181a31a3e004468c8069021e1bf20dec1ff1a564cac68b81a31a3e0c0c0de8d3701560f0c03481a30fa6347a0dec1bd0346347c0ff8d2b00d2156c3e981ff1a56068c68f855b0b7a029c69980111a3200b400f8025001a01fc04084031a4234b421584bd07ea033c7a685a91ad106f60d18d1f014e34cc0088d1903fe34ac016800d019a06f403f80811a4234b415884bd07ea34dc28285a90ab635a420141bd8346347c9958d1700c601a436d870d037a34dc1588f491a4106f60ff8d2b00d2156c10e41a3814e34cc0d182ad1a420ad469b807f00d20a9c691935d2656345c03182b31a4e06a4370874f043e1b5c37f80cd001a06f468d81a909fa141c0e4421f802234640ff8d2b094a12f43e08d2c837b068c1568d2100fe01a41538d2326ba4cac68b80630566349c0d486e10e9e0ad469b80cd014e34cc0088d1903fe34ac698851d037a3bb469684a50f81068e10f81ff1a560f540d1427587aa34aa0dec42b25cd069e25e83ec8347029c6998135002234649958d1700d200b400f8025001a34bc83b84251a36033c0ce80f318d634c428d84fd097a34b40408f71007600e46948c7b1a3904d600f8025001a034406f80cf084a34ba053c0a7022f4cb468f40a7814e346c08b8d2303fe34ac0d38d370ab64cac68b80691a4a04d406d81a2826b06ac248800a814f069c69b81171a4607fc695932b1a2e03f405382a91a4e0c0c7dd8fef2001029e0ff8d2b034e34dc2ad932b1a2e06ac24880111a3201a400f80a701be34bc7b58d2d026a1eea0d3c1171a464cac68b81ab03fe34ac248806901fa0aac0d38f690157004468c802d0155068e1248c6a82ff156c0054117a6ba029e9958d17035607fc695849100223464034802d0016156c69b80a7015701fc0408d211a5a10b42d3817f07e9029e9958d1700d206ac0ff8d2b092203f47b4400ba102002c1e2401183fe34ac9958d1700c601a403e81a3265a347c1f38d23014e4d742ac80ab1a66124420d86e10e860042055c2751a4e00941f3801f0532029c0558d37265a4cac0b6811703fe34ac01680190d3e06f420a840f1a5a34bc8de857b0c1e495436f41bd815634dc13a8d270d3e00941f38d23037a007c006935d0532033c9958d17034601f4031806901fa1b6437b8171094a3d3213ac3e71a464cb468f932b1a2e0c0c13a43e7815634dc9968d1f2656345c0d1807d03fe34ac03480fd003e009400682ab034e0a6406780f91a5e103c6928f3d0e4a34cc17f8303269e349a14cc0ab1a6e07fc14c8d2a814f02ac69b81ff1a56029c14cc4271ec5029e0b6802d0032007c01286df03fe34ac9958d17001a05b40558d371a4606f414c932d1a3e0c0c69383e71a661244012801f019e4d740d1806900fa018c37c86e10efa1b6437b80fd005a029c34784eb094a12a469685a707e9029e2fd85a7014d0f9e012801f019e00b400c91d1226a0f9c1a346f9a656345c9968d1f05320c0c6938d23037a02ac69b816d03fe34ac0168019003e0094006840b083610540678d331a5a47442d386dfa26a0d1a14ccd23037a4cb468f81ff1a564cac68b801f004a003413a8d270532102c207933d019e445463587a91a350a6669182751a4e4d740558d372656345c0d1807d03fe34ac03480fd003e00940068f8b092234cc6988433205a404434f91d1269216d47f680fb264e189213ac1bd26ba4cb468f829903fe34ac9958d17003e0094006840b081e033c69780f3222a31ac6c08d1a837b4d740558d37265a347c9958d17034607fc695806901fa00b400680cd056e0ac46938d21060609d414c8171083610542528d331a5a0fd42f5850481574cb468f932b1a2e068c0ff8d2b00d2156c20e81bd0156348c9ae86f906062e5c69340ab837a03340ff8d2b265a347c9958d17034603f400682a50552348469381f3060647243df86f91a6634c438580df0dee34bc0558170837b07fc695932d1a3e156c9958d1701fa007c012800d037a034406f80cf1a5e10942108d330e7634b20dec1ff1a5610749968d1f2656345c0d1807d00c601a436f8f4f0ef6348c0de801518d6) (q (ReplayFast.packedGroup 6 0x1ba439c807b00c206ac20d810309223d0c0078137042e0f1206bc0d71ea91cce2e08823234d1c7e15885f8863b0c7430047138b8a045a387c5271ecd1c2e12887098566089a24cc3e10932164237ed13d02c11bbe1ad86ef21a91bee0f186f88c4f14cc313916f0b591be616c83848c1b070434f860d032610cc0bd85048c1b133426887f289bf18343464437886e137c78146f18cd613cc2f686a08ddf0e041bf91710d45010601a803f008232d2375c39b078d1b8602c901e8dbf161490146cb9eea469a35ac5c124d51ace33586a48c5f10841f645fb832601440c845db80ae014c0ca45d3810245f22e6c06105263d0a2d4c5b7200515f6084818089d70e6c1e544b9893e2d8a257c983129a133c4bb8439099625b41f090bd12c511f621f8439159910a66c88b6287cf13c478c43618b02467a1a7c1c11e810c862db826b05150c6621e8600857b1e34393862f0aa10ad62dc82111b050ab62eb86a2854f119482742998baa48fa13ac5b905aa189212fc5db204d087e1d8854e8437087410d86550cae28ac32783690d45086e10d821d8ca2195458d421b8436195458a85bd0caa195c313821d14560bac33b87c70f4243f42c9421d8caa195c1b48a2a8437195432985e31625080e50489f7087a270a036c08900da0ad46f541ff811210ac89541f389ae2cda0decb1309ba2cea0d3cb3f162e2d3a0d1c1bb24b505fe16a837e82f333cc1eb8cfe828b3adc737823506fd04e62dc844c826b0f8487d84ae822f14d41a7410f87c21ebc8ad40cfa63e498406740ab885e02aa07ac2eb0159027e22d809e81bf026c0c740af88fa0582056d0eb0c6640d48d440ab8382140a053c5b704d616c2035c2b7225d01a607080a6801b03fc18186b280170c0c3db86ef25350026155861305c1001e0719042800b11742fc842d0b61000608b8d2500020a4c691824b1a6900060038001000a4d2c88a400580024cfc005800701f600146968009266900169958d17267e106420b8004801701a400080ad2656345c00380d101724cfc635800d01f2442c6978d370822002c6998d1f1a4a4d3c41a8d2680d30004056932b1a2e001c068933f18d60bfc0348f591a3d01a60048d2b001634bc7e38d34801700246958411082634cc69b8573203900269958d17000e4cfc207841d083634bc88a80059a6e002c6994001801200040028d1f2676001c068933f26a631aa002c00126760014004c0072656345c0ce8d1b222a06ac699933f18d60f5c6948e35202a34aa002c0091a464cac68b800701a202ec99f8c6b00c21b6c7a180030e1a001410d83c320b50026000933b2656345c00380f51a36067407c8d2f01a202ec99f8c6b00c23d0c01d80088003001c068933f18d601849958d171a4e06a400086d70d8602ec0358d290156347c18187d300d215641ea83c91a5502ae99f8c6b0e824cac68b8d2703524cfc6358061000e03440008f4280d74cfc635803b000e034499f807318d500060408d2d1a4e001c0008d1b268a4cd2000d33f18d600048324069800e034499f8c6b00c234bc88a80f91a361ccc69140099a52401c13a4007800e34ac0348009085e02ac6994009801234bc0038d2b267e17346354069801234bc99f8c6b00d20f5c6944069800e34ac1c780071a560f1c0038d2b085234b404083cb0ab201aa004c069000e34ac06f80af1a5a34dc0038d2b084600340378135021e4434690858f265a347c0f9800905260c846cc4135815e34b4040806b000e34ac06fc559252901ae0358009265a347c149933f18d64d7403080de821f349c211800d035a067c6998d1b203a3b9428f8f410a0502be003933480d7001c695806b1a6e1064998406b800e34ac9999126800f001c056932b015d001e003800d00d60bfc9a181351a62067468d815d1a4901ae9968d1f0df634bc087933f18d60024149821d0e261cd409a935d00d234dc1e98d291a621c2468e806b1a36051c68b81ab1a6610947728fed0bfa1a3c2e94135a65a347c37d8d2f021e0024149933f18d64d74003800d015e04ec17f8d7a821f156c08740af8df634bc057810f80d234da057c0af0ab200249968d1f1a2e1bec697829326ba003420e817f0026043c2488d311a4234cc28d84251dc6140c8868f40815f00249968d1f05264cfc635935d00c202bc69b855b083a100c06fc7ad0fa902be37d80691a5d02ae69281450356345a004c0091a45029e14b86da814b080c18c822681433d843618fae80d3349469a935b1a6a00246918d2500d2346c9ae860f00ca0a4c127824518d634740f68faf0d861b2c7c88f610d6a086c38f85591a4e404412f8d331a42007c4028d2c80d334c407b860f084e3fc2012c38f0af900260048d34803f068489b401181f23e4a005c0130022003400582ab1fa500460038027002e00a40448d2d1a6a1054695856b23a9002e68d8c6b1a46002c68f8c6b014a02bc9978fb11a39002e00580a5015a02bc0068d811a4e004428390890392404438285590e1d004634f840b0a05002e15a82b71a3e36046934007805a07fc69580111a32001c205841b082a02846994007802234649958d1700d203f400f8025001a029c6998179000e002c69b80ab0866033c06f8d2f222a3f7468d83111a45037e00380a71a66002c69b80ab026a05e49958d1700d203f406f8d1b033a) (ReplayFast.packedGroup 6 0x1c6c10c4401810e100245bc0dd00c20a5c20e8f4290eb28ec1e18a2c8f0702dc91e459187ee16423b6c35b06811da679d909d23651d9e0d081ab1b391d1608f818e8e5f13bc8d74723a26a2202379c03701b601ca00ace7f1c0239cc73480151c2d1ba6345867c88f31cd4374421f876211e410f45d18a6a1ca22c6c66d09de1a92257c45b09ae3cd224bc65909b21a5a23ec5351a0110de2c1916c867f10f430343018b0633fa15dc42d07d904b6016801d0259087602d8f7e8437083c108803083eb038415d8723039104a67669130824329b42e38a6e80df0bc4037409d88b6138424b406f9de60f1c05d80c10796412c24f849d0c8a191c1df806f0242086c09481f50b5634842db85b30d16027419f8489191e0bac1d1821d13ee278422d84b909ae125c3b587830a1610e44a5421d843a276418086570ca228d2180cad113bd087632a845b043a19c43e28767092e13844fc421d88b6195426b8ad1092e1dac3c18fd7129107d610d849d093e01bc1e380c1024204a40fa821d08b6195421b82e30c8e0efc18084af09120e8c29b8f508603116c32a84e1092e1da43b687710f7a1f8c2e8858d1d81087621b821d164a194470f83ad1575087632383bf06021944257848907462b1421c821c86030f1c21780cd01820f2c8258ed71de6191c037830109b212bc24483a31c3d0c0618091a315890c0639791a3158204c42c18300886f0f2c2ac847d163e2ccc45b88b90ca21364397843688fb0efc32a845b08fa2d74270887488fb116c32a84d710e907d61e58559078e102c1df81f511e62cc44778b5b16e2116c26b865b092e1da43b6876b0ee21f8c3c18fa51f2a34d4843850b05460694071843f22c507d677983c7085e348c76b83bf03ea11f47798ed7078e10bc0fa86f30c8e196c25784890746043c57146f389ae116c17183bf0de507d669181f5164512e6657866314a507d60fa8b3915863644854447d885212e456b865b08f91bce24b8f0d0ed111f622d8cfb22b508761ec87450e8e1e343e68b14821f135c21c810e843704a41e38ef3085e348c1e5849f093a0efc10e8b111682086c23e8d21167e35ec6b58fa688fb348c59e8d7b25f50c0632286410aee188c758858f1c7209cc8e082b52269087677983c7085e348c037849d093e3b5c82580c1024208741e586f30602348423e80cb019a348c690849d163102768a18cd901392c661798b191f0e04f40c08d3906961f6258ccf2d0f9e1e1c7eb8a5888fb348c0668b4908fa2b3c21c8ead0b1e38dc1398f87151911f675c8439159d0c0677983c7085e348c05d904b1dae0c0423e8b49169a10fc2e08eb888fb3bcc1e3842f08f92b4621f8fa688fb348c23e8f028603348c322864708de16ac2db85b30d1611f42448d8f06720cfc8a18e891ba635740d283008de72c6c5a88b430caa1bcc3978b4e8de7191c6908b4b095e12241d192fa843b01bc1e380c102423bcc2178d230796412c24f849d0c820efc58c86a91b02360c6c08647043a1bcc568843916851bce3798d7b1ad11bce26e84391571087610e86f31e5a1f343a38d7d07b11bce25784890ce20e8c3794d838c8a191c2d58d210d16069c24482eb074635ac7df8fa69b0336445a84d6b887e10ec5634b1980de0f1c060812120963bcc3228b19067216ca58ccef3078e10bc691849f093a191c0948d6b091212bc58c8d7d9af613741d68ab89af70eb45634d6b87462c667e28d691ad62c6c7108b1882530f1c21783cb209646ba090c121025200c26b5c4dd25f62d426b4c42916224bec59e4d39a2f63c422b4c19b0ad11d0e07b8742895f134c2574d378b0e4c4a10cc29f043134d632d8e8e82c7079c0b14d338992366a665c5b51995322e0158c8a99ff33fc7a04d31882a459211bc3f7046d1f4e26787d2972f18dc5cb413781f204da697c58710e5002607c80089a5b1a7c82b4d2b85aa4a12694c42d24a9349e2da924a9a4b16e47cd4d238996429a690c5b520e9347e03d8d389a3b03b483c4d1b89a2436a68cc41324d9345e24e90ae991700646454c95824e325267fd1eb24ed33d62648cf499e713e472744058b161012646c4230e1d0a062d585b108620a02390d32104b10c068e781f70601068e25e81a28ad303540e342a18dda1c349a09062802b07b400a870d0e420a8464685691c7d334e02a8cb587220eda646c3d519ba093473e4393809e1b8c1db83b30726432263dc1b9221905e667981791d1931ae9028e66972f18f432284ea96df04ac09185c896773f5c3c087830f1a1f2458acd7d0e512c4e66986768d331a6475f47418a6a1d02515c4dd23e125de2dc905491d7161c92e48b189a63c8a25dc6470c7e435425d8f00906b0b640ee8384904713dc82247f1a34234322e7c5bd086a42ca21bcf2d0f9e1e1c3ec813105463c0c21b850d0b9e4a623f3c33723391f4e24d84848f8345fc09d473f8e7e32f23dfc4cf093645fc088c111204a12123ddc4d111d643b23dbc49d21911ebe2688f168f5b0cc484d47a98cde08941758fc88efb1714767477b89a24b523a7c4a110e51d0e213806a8e830ec46dd873f9ad6153a39dc49d0a55157629a855c82f305e474f4739887e3aea39ac73516d2171c5b747358b8217145b246e996da2dcc2df8b70842f01ec03080d31c5104de213905e801f034c01a80730d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1467583d31d0517b6323883d24410d8e2f683629e930db41b58f489d930db481a86b28e8b07643a24375858e0dd4764509d86b63f3a110c093059e03ea104c221041142662e08d34815f0cc40ec80ae82eb02dc0ba416983b244e437d809a820f05a40838844966f2cdc22d8b4e8413099c1044ea18cd63a82848c35b0d654226782895ea103079c0b55077859a26ba083c16b020e05a24fcc4a913f10ad604a82b4a0eb006c10791fa99ab008c26241bd837a136466a506385b6096c12c81f905660dfa818c1c107013f067e0828681d303a414446fd86621bf241ec4ef06761a9237ec4d3024e07640cb86fd03211ba60ed86e91e3a41ca1b8c5b926320a1c144863b09d220f21b7c1e10279033e1b7866d099e0dc424e80ce8bc3014c02b8196861b096c186825486df0dbc2f091cc9a970b347c14c978cea1f1c3af87271a960bf2152c1e722f20e042958f3d0a6109ce13982a5192d3f0641e828884eb481c13a874302fd391605d80cb03d514f629e903086e319b41b88fc0839f0d547224175839e13340ba919aa0bf073c1c0505b89821a24324505786ca0d9c643504f8d0e1892825c5030376131a822cc8725424362821c65109b23c2281ec05b23cd40be01184c0a02715dc2bc85432025265e2318996a05b070464350279e6e10cc414502383ca01aa800c1e720013a862648ea0a0030d541c04ffb886626fa652c34b19493fde2f785ed190d265e32689971ff5233e1aa83251b411be60e1834b119d07a60f486f896632cc47394deb866237aa1a8c601052a03941a84d1786621eea4d7c33122f1179e1988d168bcb48fc2f285e713ba26bc6434d7b9af622fa7f8c5d521213fbe96d90728f7707848ae87bb0ef53f9e2f285e7190d39fe17581bb06850ab62eb85b5055a3f9c320863d1cfe0d0a6e9c9770c9a134c6e94fed8bae18727eec66506661bba7e9c35b0f593f3e94b86a29f971e2c3cf926a9f93119c2424fc78d160a3258ccb190d410b0616082cf190d3bb624e81ea85a705cc16941dd83ba073c776840102f60d12588c66d16213f1616691e89aa33a942d94d4f9aa2353c1fc83f71a99353e72d83fd1a9d35466a88e7107f639727e0c4f50d493efe6438f4526453ef609384d303b612740cb85311e3a33ea7ddc6651632327a153c643054d3e9e7d38f45190e03b48394fb1837246627d7c3331e3d3e6e16c8f9a9f5b0d6c19890ec896f13bc25b4d39827a2402009c0131a712d6e0098b5a8803004c200436380260d8a59ec01316791bbe00986ee9633004c58c421b8026086a391c0130e450a0600982809e3f004c78f4b6f80262dba3a1c0130e8531ee0098c7a8f77004c3dd4e278026389a0ffc01303fd3e9e00991ba8b93004c2e4436180260d82067c013019d097e009825e9edb004c7b6401180260042035c01300d5341e0098d06937f004c4df42ed80260bb205ec01301793e6e0098fce9f27004c9534f7580264762169c01305a5211e00988469ed7004c86b4f63802643920e6c0130399277600989dc88bf004c22f4f59802644d27a7c01322593d36009910c9e93004c88e4d178026345a16bc01305ad3d1600990d09a37004c68d4f43802640b279ec013205d3cd60098fd29e1f004c7874ef180263bc2018c0130061119e00984669e23175c1358f109e47175c85f826b0c8a18f481e834703461a823ccc7a10f313c5e12086209e2324cc3504f0d82f63342781cea5217d12b62779221095a1312780c5d71fce1a8431f863d09860cf46934efda1323a3a760c5d709de3a3c2d18fe70c7e349c19e92209d7f004c46680111f053aee3d983188cfb128433e4eb787be348269bc5b91a6d24ce81e89331a4d1d8e00985b50bae187445d903b263a16ac817863d055904ce1f083b108b204cc3b1875d0f4a1dbc1659243095534367698d0c9adf19ac6b74eb18c9a430a751c26b1d46029a6dacdb50c653ab632386329af735ec5cc45a3899213bc321863d0982168c7474ea580263fda750c01309de457c58c8e8e9d3f178c91f4e8f89de1a82744c1eb198d39fe0d185aa9267151c4994e6f812622e245dc5b5249d12de86a86350c7e0d6c35986a718e222ec26484b709811ee63dc83189c9f13bc295474582ee1d12599c0130a1e43ac1338b329c73178c8d749938a7a264a71bc1e7070138d635d92810c0138a67348e170ab639fa6f5c1d9070937566538cdf0a12336a6e9d0c3027936762db85ac9b370ebc39fc5350e7d366626590f29b1f12941f64d838ca616fc88c4d7d8ec614d48a74d7b8a3a47b26b5d2411b5535a629a921891e3115c4784d5d899e14a269fc5bf0c01320e0ee8c829a73191c5998271068d342602c922e9a0316dc87790a48ddf0d6c8bd86ee8df70cc437d46ab8d5634249148ea099ef08bc97646ab8d5633dc68146fda2061bf267dc4d3091516462c8860099eb104c20f84191d59323e74d8ea507a23ad25aec07b010234fa14dc0ff05352d6e233848896870ec48904b3d8c922cce235846900612cc673f85ff1c7d2c7e3518504853706a414d4b198d4a14ac3a18528962b0cbc334918896230da47d692590d452b46053842d217d2b1685f82bb014d2aee1d692529477111c3104a2d8b12096a4fcd27d22521bca4eccdd51a2523be28d8448917309ac7f4471b99ea14b210cc1a90606) (ReplayFast.packedGroup 6 0x194479687cd0f8a1aec766880112921ffc3fe80c713ce3a72400c7cf0f0e1f3435d87c71da6255c401880106311bee19886fb039e0b6c2f985b91a4a09d483a86e31c05410e68689589f4314d47d0501985b6160c80c45e7a08641dc2f35043a0ee17ca758c35b1add17ce48285f3162526b62678eb08a8b132c4d642098a8a0822150c30305413c3619b90f282d30cc40b44371810a41120eec43303b90d8e335836285e302dc1b8400d80860032104c2f104113afe8ae8ebe9457196c51542a1853e0a8207acf0d01e92d9e8d391ff16cd3f5e1e98c409e0f09ac02f8c709b4719dc3e687cf0d761e1c18c4cc58b6e031c1908cc50106025416989dd15a219147528177214901461358f07225a014400c801d1b322b143228da3214909e682a835504f2172a417c64d105d0b4e1358ea3068a47cc21682d29f8716dc13590bf26323f9c0024e23a54a388c82145918b8216424eac33908bd20be2db882e87b317447eb8439075a1b0426c84dd07fe3f0c1ec49c5938a34344ea4163893a058a847c3b10aad058e09387bb229e058a35cc2970d71421e8479086a29f44f40a99124a27700ac0c0506ba27a063a02ec09500b940ce350906b234938ae8c192530b7a48aa3d7c369239a38ac7e7477b8f5e40cc3bd5139864a0d5484d4c9b89a6326a89bc1e109a2466a819c0f9206536060aa8d80a26b0f5466e5131a27a02ba3fcc11f03210ab61ad82ac8bcf1fe42f3512f849a26ba0fac29503e944b67838055064106c60dd8c8682d705ac0b381b1027535e60498d7881f703ec28d8bcaa2570eac7894fcb884e1094353427984f23e5a788cfcb22c1349e1358d271e2144a65318aa307c22a322f4c5eb0bd2321a16bc5b905ad44762df83e11a09446e1f08e2499e316e405c82c5055e3f0251dc9b9190a27223f4c4670fd11ee63dc931485bb0b7451d447799e211da88cc1cd227108b6116831a98f30f8463c49e98766128c22489e88e370d0422f871aa22b18bc30e460b8762182a693c63d1a4d44362d685af0a8e0fb278cc4f91e31014678380510641442e12f85aca20f0f2c5e551058e2e180a87ec0cd044d414e21192909d2b03e4829922505c127a64f490db1d2943ee89392950c3943ce24f90d89b270ec44a54111836204422cdc5491d4a166c0438e0699f305ec266846907d6131a661c0cd1b252bfe6618cf915fd398e2a18e630ae90e8631f863d074143462b585888b4b02e405d85f88b37117475285a50b3602fc8684d81a27a056c0cb4cc3961a330c58441bd837a3602878c3b31cbd43be2518bcaa1cb0ecc3554e89879a02ec0658e889d7b3af412d50db875a0ebc55a4f179e2e187286cc5870d09435e2248c6a9d0311e474050bd89f642f2868c5471c0e3bd42fc4d9189f63642863d24d098542f62148e7a9b23069c73d41bd837a2d1c26b8b2c9b0306f45ac44299b2210a46c084d71671144621f8510955b0eb41d78aaca167096c2b882508c3314c430c852aa06710942264eb5a0c2112274dc3af21c1343e74d8eb507ae343a7adc4d3076535461938d509d7b15b41284e6d88921c422d0c5a1068d09d613a91fc9cab395465d4e638c7e0e826a8c44d084e3db40608d5093d33af45708b0b13d22d7a388ce690e22337272ace1107aa3852002c0050b59393e7038ee1000a151c77a4e078b5a16bc0448ea49c07160c3854cb7996e381c1ea8e029c9b0ecc6354275a2d209d2007c00f1cf536b672a8dad06063862723c107070100d62dd9060800300dc01a80008e171c2c1bf4ce19cee33841eb8e6299df170418e4c6b98d639348f28cda81af07b406b92c896c3338473b83d51cd907ce2e085bf1659069e0f981a6964333bc72f44ad899212b258bc65b1c8d069e5908b6109c2069a0f9cb1703e6069a726d1f507a2335a677ccdd07a639a2549c3af24ae32f250dce4d0ce516361b4858c941f19b474749ad88c633bc1c884c690cb441c2e482ec8c53296c1d88a6a89b7136c50d84db141e446c7e644db89b618a44d646078992393a26dc62909b624da1cfc4cd02f60e7a18cc43d06324c5428a860725120a5c0d08f5a89b718a452f8a7d09b62a4c32b8cad190a29ba26dc62920662a8443388650cae19c43e687cf0d761e1c52f9315087a145418c81a10c0e136c14b8f5aa14f082c2a850338c52297c31489771a1a29ba77dc08701060a2a754c5b9010e020c8aa828885af40cc16b92af190d387e85182cb210a0a7490947239ec61c8c0184cad824e32b267dc3e1080d18a631486571d5219c22bec347263215f2656c1db09a2065c04a87b7093a46b467d46298cae32b433887c70f1a18a48534cef88c633bc2f84cad8cae14dc70f83a319b2115477d472382ee3ec439149e78b8248e465690c713ce1802857c43f137542a652a83e114d1429e3608a549cff024c6434c8b86ce39fa599d181166512e632a84b8813b196c04e408d81a602322f6c6410bd919f6268867c96bb133487845d3805a322a194c07d16b9035e14980d6828b0ca40a2400d80ca00322e6c0670ba5072e06e85cc834b036c0e54105834a04127bac0e12699001e0d080069e0f16dc97c4eefa2f63dd24c9c65f13253aa63e3878d0d8224aa314ceef0c52377a74ec947190a2552742c5b91ff13a0e1d68ab09a274c647834ceb9d3a3aa41e98d12907b)) (q (ReplayFast.packedGroup 6 0x20920fcc04d00ae19340fc81fb040209bc94e812b1b721934176426f8b06013415380568403013402b82250b0607e42bb8583009a015c11281f921fe134c3268f8f09be40f20fdc04d00ae08942c181f90aee177498b9019261907e632290470c86134c5b78489074614cc66440578026136a026c5b50a82405c2c18cff1a42175483884d30c9a09ac43f8ef30aea4c4431f90c919b202b46c08cd31db232545b0400983f600242688213003a016c026805700a617845ae81df03a207e410090ad04e6033415885272396441a0fcc0870b6a430c0fc825f2181002609e800903f6084c8a28827108600740268b5d04de134c0fc8d210946441a137c1fb027a210c4138b5d0426013400e8009228a49fc04385e10bb606bc13782c90baa474c35542c983f6084c0268623047a4514670426fa28a16d43178f67108e16ac21186430b3243ba0fcc5b50b4e4452004c21300ae014c4da82c91be2084c0298057009a007409e826f16ba18bc69081f90b6a161c6b1833704b23cbc004830e859337c42c3821300a6015c02681fb010e09cc2da8ff505923c5c11e85d92231084e0fd821285a70d6c1698f06938b429432280a6836b14dc76881b50ee51ece1d691830f66155a4e0c331113d26f609389b583b641ca4c8c1272545263e2b5912692531bac9a389288c27184c7c949839bf237724a6d09306850fb66fc83ec929302e481b4947883e107473549438cd21a024a0c24d048e0a3249ed01d224e1a822fcc5f9087210ec4fa45f9a15e27022a5c4270bf10bbe177854a92771334863493788ba13ec2148e808dbb10cc36e4929885e14b2074c0e91f8124961e1912a9247407485b83cb07321302490c4fb1b29231601d8fa88a17137428588c51609166610991450b31247e80d8e4e90fb1ec443e491d85d60b442dc88b921764294135809306ce086c885454785d642ec44790a506ca086c7e182cf1cdd086e2a381771d4a086c04a8320828b0bac1aa81449237134c0958d0925390d761ae905e92330ebc47f46cb8b821b2c34a491788b6412234cc3ad0d32174207ac46301e9245621d9264921710fc515490385d642ea3d7c2eb111e1eba47fc6590786137478948f188724382466cae307622c3a447c2eb06d242ea432c49f0d0520be21f8712904f015c109482585d6219240dce070b6210b4035402184ce0082400c3af075a29523fcc63b10fd1dee01f80d520411bee0bb83468d7f05dc3fc467186b63e6447090d51ff61a8a2d0c0e501ba336a169c2d3117114e67eb8c4c863321844ee414f859a37aa009c0131fa6053a185c5e923e5053e00985390cee1f3435d811b029e26344e0865705ca3eb437e89bb136a0c2c4de853511e226da0a7c5390026046c37e86770f8e3b4c3e787870f9a1aec3e2811b13a2263c4128827029e0c644e5414f9da60d6c25b814f1ade27244e68991256d15160bd84630a8a33620b1c20b0696189c2a8401380260b346f5811a8027046c00986fd1389004e08d86fd0b420d2c3ec84d502c6046c0ec90dd027a004c328867109b228ea009c17b099a43ac2fd80128ce3272c64289ba869b0d347b145a1a41e046a0b1d07702c6053c08d41638236058c4d782d902364574163913702e6321c0bb85390ef613441d9833121da0cf46c080af024a3544466842f18d514ee6bd817b19f2427c0958f590b4114e66b1811a88a70d2c941441184d635cc846863b1a250d361388eee86170d6c848866b09aa1a8c22985bd038631b430142bd8b7a48fa094c8e502521e2a08dc6711256046c338805104161bec7258945120625244a1881b247e3a7c2de888f1299046e338892b0ce2206c37d86711002246432b82e500a2082c35f830b0a823b5433985390a761f1c3e687ff1206252415e92e30d7620bc85f8e9f008a24f42de894d02363b3c09890670c021ab40d6834d0822039436c46fb8df619c440dc9190cae01441058ed50a6e251a37dc6fb100319c4028820b1c9625123fed00522891fde2c182748ce31fdc028820b0ce2136c49d8e4b126a3a7c480467180a2082c3fb86710ffa2004028820b1252247c725892111fe19ac1ad8e9f1e821a8c49189250b7a3aec8b047fd80a2082c3fe88018cae1bbc33947fd8416247432a87fd2246248a3fec82f11fd19c6028820b0ce21ff432b86731daa1f1c29b8ed312a919c6028820b1002245c32b867090031ff432b8e4b100219cc3e38ed31d62254a400cb4312b11ff648d83b10aae1e4c3b28dbb12391fde028820b1e5a1bbe3e3878d0d7b0eb42ab45f387be4652028c0510be624aa028c5f3125e17cc48083ad25f61af449b8051125919c6642892c886f16d421b45f38be6179e2f38fd306620d6c3778e972222464432782b90386244433887cd0f9e1aec3c386030b7a1a9c26a850d12151fd62e085628be7179c3fa85f3040e261c4a6881b103a368a2f9c7f50be6253448a8051039e34ac6858983125209744b685370cae0f8485047f58be6179c79687cd0f8a1aec766820712821fd440089490ffe1ff44f38051128d1fd679687cf0f0e1f3435d89110fea1fdc18c89029283179c1038f2d0f8a3b342f982db1a4a240c2dc8d0b1c462502692c5e7040e200679687cf0f0e1f343a387c70e961e341ec46fb8b6a160c7f845f38bce1bec2f982cd040e2004821894c9003) (ReplayFast.packedGroup 6 0x149c6eb86e70ad10c5e00380871e86386402c8d670e86109c6eb8c7b01c206846e484a9038e4a3c93e43059b3e03fc0814263892208de1318e1682d30ecc70a8e0f1c2e0c140b481991c1e141c70a80591ace3bcc7098081081a0fdc0ad8dd70292038c0628d9f1a8a018c37184d10fde3d7442487010e0e1d343ad82370886162c2e185fd22823872182ce171c1e385418283d702b632ea182ce171c1e38546eb81691de6098c7078e151c260fdc206808101c6141c02c8d67000e018c0ce80c51a8a020c3f78f5d0e021c1c147874d0eb6321c11b84430862170c70e40599c2e15941828e0f08fe0162182c0f102aa32ec1ca8d450a0e0c5c70a85270a36375c70c81a1060a1c0c3639038872b001c1ca90588acb15943068e0e8acb05548c68cba897b235c83043fd9de639521cac3951086383a1face1d052e382a1cace17074603c4268800717f6055465d83d71c2a463c70d8423190103c670b8155197603c4707839507ae38521cac0f11c2e0554003900d231d03c607883b280b301647bf40f19c2e11fc70780f11c2a0c5e0aa816987ae32ea078c00701e2403470b8155231d03c62408bfb0892039e8048e1a811b383419c8e08800f385c70d8007131e001c05d8e1d011a401c707408d82d238640468e15082603441eb8cbb01e2039c0778e0b1a8a375c2ff83fd0d8a14244164169811a3854209800701a240547798e0f1c260f5c04083f71976056c07880e70292375c7058d451b3e1b1414b8063033a3dea003c08d1c2a034472a8e1101e2039c0778067081e0f447058d451bae383c70d807b0da61b3c0038e1d052e1b6401fc19d04c5001e0788e0b00ce023470a840f01de375c0738d4500f61b4c3668f751c1a1b543ad8737009e03441ca81691c32001c709838d1a620f94252858b0fe634b428385fd1dd5001e0788e0b01de375c0738d4500f63dd47068bfb072200fc70480070c5d098e0a48d9e82d303c470580e71a8a013c0468e1501de375c36983950daa1d6c20780d10a12068422185fd02d100fe2d38339062e15948e84007807e3e4403d808d1c2a02ec14882630f96001c2c58dc91c3212f41fa4395811a0e5470a46d3809e1b141cac3f907291b16639862f848e37f20b4c04f02d20e5665a8e1282d3013c0738d4500f603bc6eb80f11c16023470a840f00ce034405d80b917f60fe41c682471bfa00fc63986cd0fae1cdc7ba829107ca3834704858b191217d419c869b0aca0e540b4460d88fe0eca046c0f3197603b46a290390d8a1b3c0798cbb01da02346a245a5867a38222cbc17b1a010c2e7a68401163d0c0e13285f4800b2a744be8d6300090b0e1328288800b00144be405f8b6e09ac8f98ea300be20ac21685a5037f3b847e0400583b21b4c4ff800505860e0a002c6d316d227fc00280cb02e60d0c30683450c822d5c3c1826b087e17d435189ff0da605cc1a2826b0c5e3b143068b570686191c5238b6d08f238b474583031b8606fc8758eb909b22d12002c6d313fe0c2c2cb8b650b6e42ec13586450009165e18587350b2e2db43698b6916ae2ec45a2871902f6191c49d45978da622b44ff430b8e6a1b4c3178a4705ca27fc47389bf01760c2c5b28fcf0c82193c84a876d168a2cac12e845b0a6e165a39ac6d313fe0f7c7518db516ca2d141f08ad88da70d6c1ab89ff11ce1b4c2db826b000a19141a3821b12f91b4e5b4835b16da18bc523865d06960b945b287350a6e167c3ee87a10f7a0b2c22a8ad907be0f844be863316891aae2cf87e10d7632a48ba910519dd18be192822906aa18bc3368d15039e38dc49b817b12f918be89c82291c8118367cb81e109a217ec0c980eb115a026a2fbc65b0b82402a227ced925b2112480283b3251a471487343b981b63d721dac6610cb2294a0eacd5d076614a434584d103aa01441da8d0f00a2091466643b5847e333a0eacd2f0a5213441da86111aba0ecc64784311032075471343b58a521344345852f0c4a161c0f3893886c713747b98d3485b305944218d1c858f1b4c47a4233884a40b20b4c47b077104fe3298d691e75037e16d82c705b20cc40ec844f0d5605a403a824d046618bc1da80df0866209430683630bee3e6c876863f1b0e13ea06fc2db05b20cc42278169049a18bc16680df191e44f464d83b281bf05a416d82d90662113c03a824d0c5e0b3435580df03b2360434584d1070204f419e85ae81bf076409f884702aa037a423c1d902ca210c64743b583b200a47b79187076a055464741698c5e483c1aa833105b60b640ec844f18d6483c0e082cd02d20584421c1270765113e22790ed1dc5113e79e915d089d18be86e862e8c1b1eac30648279e86020c3064825a022452a317c1d9066210bc31741698276409400c81688d5707641988089085618be8188f9a8bb3129427d413f827e41aa2ccc2290279113e060844e84530c941aa838103b20c941aa822906fd0c6e56c8ae1160a2b8a114c32506aa1664114824106360e040a38e7c8b3301449698145122504ae09584668aeb0cf40c944df83823d32196c5bd1d9d0c3e22d84e120910bb619b92448253171c09442758666161c13a42c9865a3682158c33710c90a9e76e90cc8003000403942738ab610748ee426f80ce020420a86da84030a4c63e41f99d924502026c04d00ae19bc0fc41fba60e))) (q (q (ReplayFast.packedGroup 6 0x385c2938ce7089100fe0ad8392807b32ec01bc15b1c2d007e21a80091bae0f9470b400980b2359c01f81a1001238540718509038e1c0c376801f1c2200dc182401f801200f46a2801f1c1e01547c740378012036472a401f801200fc70a850901c6023c7098417034202041fb83d719760f4470b8e1b1c2205241268d9f1c16018c35c898f1c39002670b8009006e383c01f81a1011e384c02c8d67008a01246a280d507f6124c06286d10d9a135c376801f23be068a024ce17001200dc01f81a1011e384c02c8d67011a384404b826f0dda028c8c74045808a023c70980371c1e0e2c02c8d67007e105c0548d45011a3844024874d07560f8a046c00717f60232054c38b07f6124c93883e2811b3b5c00e842300e2403443f809880e304e47c240498012023c709803f082e06840408067012e1b62022c0591ace00dc7078045007e023c70980491b92040425480710239012670b80371c1e00fc0d0808f1c2601646b38bfb011a141c0628d450152036c0708cbb1c16012425e40a9811a385c0548d9f0292039a062c3fb0189039e2838009011e384c01f84170342020465d8061077102a6046850700b2359c01b8e0f008a3d4a046c08d0891028e0a482630819025e06d80e107f102367da8e17006e023404b80a3231e386c21183cd0b02128a051c0a30dc63512051ce17001200dc707808f1c2600fc20b81a1010201646b380d507f60e5c0b840979c1e023c70980591ace001c6cc8181003203f404c81f0811b023400480591ace00dc7078045011e384c01f84170342020465d80db1ee1023670b808f1c2602346a2814902c902365fd818901cd01c60fb927c8013385c0388cbb0012001c0468e111dae007414784230052321c0478e1317f6052404b8dc902ca06e46a28e0d052a0a8c7058e1d097a04da04bc071197600fc00481491b3e028c0478e1300b2359c254927d0dea1bfc1ca8442811b098c01f407180e200dc5fd918f1c36108c1e6856b0ade387437582a3053a0232004c0370012367c04b918f051e001c2118ed7079a00a481f8e1b1c1a15ac1518e1c812f08dc004c0a9011e384c01b8e0f071601646b38045007e068404080ff23be1ac40db8cbb058e35140f78e0b052207d4704810504a609ec004809683df012411f8dfd03de0e620fac08f1c26001c14a8291052e38347048e1d062e109c95c41b79dee1b241bd41058c36183c1fa4037806e367c02c8d67007e04148ef86ed0e0606dc05187ef0a0e001c1638d451e3a112422582d1084e0fd20dbc03f006e367c08280591ace03fc0478e13082e06840e1808117f63da418880d501b6382c6a28cbb00923c7416c88d705a23ad2082c491020900de0478e13007e105c0d0808100b2359c06c8cbb006e036c0fa8dc9036e3dc40428007051e321c2138e1d05460a742d28e0c83eb32ec02c8d67011e384c4fc803e83e335141fd83da82e34b1c36c403f9c2e38640478e13010201646b381711c22019c20a838d05ce385401e8e5501c6351401f8e1b049a091c0a48e0b1bfa367c02180ff03ea38343d58e1d052e17fc39283111ebe198c1e1848f05d207c452e916683eb023c709808103ea10fc15f8f750e390b9e1738e18873344cc70442e7800e49a20b8c1c3000e01640b89015085e0f1c1cc82e726b205a2173d01d1fbe0b9a1fed04b09f50b9e21783c707320074003805902e240542518d99253a3be404c81610ad235120b8c42f18fd023e779808f1a8a0b9c6eb803d02e2385a1cbc063034701846cf81491975023e04782e71bae385c0038bfb084205c41cb8edf25b6068c80642e79c2e0b9c0ad852087f332ec705824d1c35023e1738e0f1c2a0f4404742e799a63514173803c87cb056c72a42e79c2e3bcc2b241a3913a3762082d0411c2100f628b80591ace00f407f823681b3052470b403d807a385a047cef31c2100f670a80d900b2359c01e808f19760414709910f222504161fe808f88f60e8c70a80d900b2359c027815b1bae05246cf85691c22103c1738e130722023c01e86091ea5023e0448e1501b2141c2848e190856068c6e4843900c601646b3803d000e023c3e58105051e40b470642e7881e018c06c803d00f60fe41c6808f07b61b4436686ed0d5e1cdc8ef82e707ca123c24a853f22e515a623d815b1bae05246cf819d1c2a01646b390151c323bcc2848e1307f2031223dce15071f01646b38e0f07ae32ec70d824705f637f2037c38f094611ec03786488a2f145c65d4565884205c43878dd68a4332ec70783d71c2a385c210870e82cb367c163819d00b2359c0e181651c1e0fec0628507088505966cf80592082059470892792435110e003900d1d4e4872163c0591ace477c77b82c6881b477c6cf41719c2210840038bfb02e2110c65d9279089a112c70c840d1a8a012404d84e90dc5110e06d837b0d921c14210800708960e56283851b038e068470c437b80b21bcc6b34171838601646b38dc90202066c1ca837b0e021bdc0b88443231d0dee0e183951976036c6e4819b0842001c1bd81c6872b37242108059000e112c29083951a8a01240c880988887129476c41c581c20712081c0ff09221854081440d8a0e10346eb85271c2d103603d841b00ce01646b38007034203547ae81c7051e1c0c7b686ed036e367c2488fa2872b01646b385071c2e) (ReplayFast.packedGroup 6 0x391a0f3c1e70d0a3cc41c2824d1c8d041e13186831dce09bc083897e84df1a142c3826f051e098c340864f0d06041c4bd896f128a10f426e83231e1628ac4bc85bd069647cc486428f8d06098c083895c84c71a142c3828f04c61a0408c86850c7e1a0c773829110721f4c24284870d1611242398711048e1b8c65c890685232bb457487890696426c4e3428f84de218c1318ee7051e046434186810c7e121c23991b8851f00f413d81f10d322ada13dc6991565079612681e484c7098c6cd8ee7020e258a131c26304df0464342912f2101098e1318863020e256c4af83af105d098e1318863020e24644b942639dce041c0f88206820f1a1479880d103b24b3c083423d848a08f43114237948a0f0c518420f8b72161c6de4209a5fe008c266923a818b05ec06241f7875a245206cc52301b107d6156813c83e310fc28541ef89a6118c84f90eb02f60e4490f8d01246107160cf81c483cb0cd48bc41dd875623c2085c10b0fd9039e32980e683ab134c4c841b98b6a3fb20d1c20f041105d601c8f70820b07840ee41038a82166a07ec33509421eea068c335229501b60c488b880d71aec3ab87910e520eb42998e2a806f19943d74035858a0b0a00fc5c520cd000627780011c7212dc082806d003e12dc49c401f803e0004335915f0de200dc8f6401f899213bc94f80010e5e17bc71c86b31d421bc48d8915f02a212748a6801f098a13040dc833d0c72321c00880ed02f61fb41428034803f00047508151229a13bc71c866b003e18e43238982803f00042778e391d4227cc0ea4001800201ac25086068003132467981f100d645348af80fd03e201ac8a684c90c0e248c0d1919303de13bc34784a5003e18fc336869b0982488496d91030b1207dc0af850721d20ecc068883d19d606b40008d8b1bf6204468140018836139c3bc86c7000232440818c9c803f07d48af81f100d6453400881ef003e079464380ed117205d20fcc32b186507d60f884ef22be346c0d1806b229a13240fa86a50c7e3fbc26041f782c203cc87441f583e213bc8af81a300d645340f782b71f4d07c627781a3232601ac3538a0f1d1e18fc910833d0372440c26484c1216e19048a68507094a36fc1b5871b1eda4b6c06880f3193e1a3c2c483b319d61d9c0f887790d8e1bb400089d9196232748ef8c9083e3139c27283c1083e3aaa0f7c4ef099210842138efc8347068c0f885eb00d6453426484ef1e02181c0aa915f0b1a33cc00884a103dd07c626484ef096e068c78085a30bda01ac303914d02aa327c5078e8f0d4e18fc910833d1b3a0dac74a81ef8b12055c39041e5803e17d474741a383461324277929f00d645340f78e8f084e079425641efa29a181c27784c90c7e13040eac1d51bb9079603584ef0d4a007c74781b906e217d20eac49d0259068e84a806b0c0e45340aa84c909de4a7c00f8e8f084e068c260922107ce0dc481990b707d6167443f90031ff2162451081c7972606de62883d31889068e0bd863900d645347478427003e13bc26484c5034640cc2ce887e83473b04256406d899213bc8af84a11f7501ae2778dc500d601b40d181b700d501b676084ef099201b474741b7a2be177c81141a380d63b0427784c90d4a01b631f902e80d712dc8af84ef099201ac64986a50d4e18fc2de84c124420f7c88181af03ca17a403681a3036e10d426d8005038e16246d741c789b60ddc52785351a0906de8658527192642dc0ac85891795068e2778c93096e1a9c352863f244206bc8af85e909b61324260806d22060f7c2de85290b12068c0ae8dae834700141bb8a4f1466264c3cc82ca80d707940354175896e2402035d15f09de13240d1817500d5068e0d9836b099213bc747863f098242dc64f84b722be321c7b690951a663bb40d141758e8605d421885290fce068e0ad858921c905d627b842d1a4505c62f48f0282d317147d092270c01059612e85ca827f08a400941399e4e36ea09bc4390812465c2e8411d930225ac1f0894a820b371426d4101899e1cea07ec4471ed5039e32c865f16710366292851903aa188206ac5b902f613346b98cd1212a18ec16888231b661c647a488e31af21882069c17b0b821ad4165825d07be031675683468153170435540a38aea0a2204bcfe7247d01c60c985fb01da01c2047c17b02ea24ea046c26506ae0d12037c8d50f8e01663af8cbc8093194c50d855e808b0254144403d808a272c5358275059a0ccc93a8e970079011657d8045002629aa022ca6b15f6272c96981cf15ee0bfc44a889915f2011457e8f2d247217043e681311d9e1aec1a840459396226c414835f204e19b44a882eb11c242740fc89be807f13342cb403d95ea2bf444a889915f217144e5803d15f63b3c6b08f2d20ce04fc0d687cd052638d201ecaf50b8a19649588333059a0d2c407820b0d56031c57b40379e8a007e2778e8f056e1a92004c6530769001e00f8e15000e00246eb8c8d1c2d007e1c7801f000e386c5fd84730ade159c70b858500dd007e00f800702d2127470b401fa082001e0048dd7000e051c70b4007800e463c00480371bad001e6cf801f1c2a38440048dd7007e351401e8e1701a601646b380ff011e384c20a80091bae0204003852708923a9c2218e1903563da40828e1a807f007c70a80091bae2fec68e818d007e)) (q (ReplayFast.packedGroup 6 0xa4684187750eae434a13dc27b05220a3e46e828f11190a4604e827b10d2024c04a885d00f201f403f81e7214a16dc135864505e611247038dcd068a206c7a18dc70a12373a0f3c08103ce21e45d8888284f72174434803f109e219c13d887085070a0c147c07d010201ec47c88cb1182425c85a8fa4850721a40f3c08100f6425c13d87510ede1812081c093012a00fc0b9817704d6031c04b81e70206247a0c4c081110a22344418bb102f621e204ec1890505014e029809d0187128400740a38186330204ec81700a601e404e8837014623cc4ca863704fb2b44082c5b704d60c62051c837013a0d2c02984d103c2020403f835b06b20d541ab88fb1096197465588f71ae616e416a863b0146117c04991a5104e188204ec0531f2e0b3441b405380a6041413e809d06b6483c40b409d80a6041413e88fb117a0414029827d0522020403e88c9051e228c84187730ed61d84782877f07a20272148c053020a09f446484d711790a3e029810504fa030c82a881684fb01e419a827d1e3e003c24f88931156232c0ee887884fb003c24f807d01020a3c448827d19c90a3e03c8335001e127c1478f1f0ee21e0403e82911152421c78a429188b6003c24f828f0ee61d847c0428f80fa02048418ec31121041602988d9020a230a141c0c32005041603c8faf11ba22bc007807d010212cc3b98761093e32f401e4053820a014c32582830186478c40642838c96030c80191e3050620743ff81dd100d0a0e26684cb100509f61d5887680a7014c4798817099a2364082807d010204f40bd808d190609f447b8d7319aa18ec5e69035085602f213ec8fb04f62222029c81700f233e40bd883704d633148528d1f00a63d6213dc08100f601fc79f9096820b3f741ad84bb102e05ec319909521d63c641a286a3080204142d391c684df192c06191e284d32164438800110b9098e08d8057046e193426990e3002626a413180131316195c59d84d500ae004c13486730f8e1f343e7878d0e961d1c3c383d9136509a61d680b51c7226aa131c11b046e098c4dd826909aa22fc4dc84d7136d09a608d805704c626344dd82370cae134c3268f09218617e2131c11b046e134c32690e300ad090e321846308ca2b1211bc057002608dc1218a55134628441d685b70cae10e405a867514da1f1c3e6874b00d60ffc75b8a708487004c4008b12846f004c3148b13007907be0f78d98817f021c04480bf018240aa074c5b905aa03a48fe422d9d9a1e7c34a926b16e1087e08d893883cf00bc2db854904d2041a0f2c0311eb24ab20c1c2430459041e2d682bb0b610086010813c815b2eac346404f8916013c7e440a9995e12e459c408f85064132007c33321b2003c083808f015202b45748535043e2b02056c00f21b202a404780ad03ce09ec01e40ad811e02b4078c2e50a6a03be1d79250815b02a486c800f011e3cc45188a270e82288a054d0d90152003c340863f1dce204c87a8d908153003c79880a921b2266c00780a91e6243645188ee714a2023c29a83a30d02193c31e8683015a082c11b85530f161e5c58b855d25ba2922056c2cd113e1a0431f86831e620ecc802870b029a03bc41c848520f23f1a054c685020e0e8c172808f0a6a003c340864f0c8218fc7738f5123fe1e2c3ca8ecd0e5a1cac6c2820b01520d2c18480f10b0e261c59b87bb015903c61a5800f011e1a0432786950d2e171c246886313be257c6628b2e8153003c340864106fe02a422d90d92136244438c89ea81531a142c382cd13bd003e007808f0b8a07941d186850d02193c054824d06fe0d2c34a87dd0f1a47fa054c1e503ce1a0c23985fd1cd9003e79881831c8e060c0f380a903ca07640f181d30d063cc4325928d02d604ec98d8481001e1a1411a822f1e621a0c802870a801f11cc2fe8d6b0d1a0de41288f7d089203c47348cdd1b562cc46a99011001d02a67738f31146a07941d1808f0a6a153c3c9874901521ce452040a9811e3b9c798853503ca0e8c2a7878b0f2e1a043278a350786158410a855d0b7a264c526863d0bfa21340548263089e16ac34582a484c73b9c798826304160944166899e84c71a0c23986810c7a32dc85f87fc83cb1a0c0c18b21252a33320dec3cb079a00bc87e41838d0a09340838385029a35da054c1e50d09023e0f381830d063b9c431808f16b228045b5889f087e070c289878123422c0c87a87e509f606f474c408f9dce1a0c340863d0c9e079c431864104c6023c59489fd09ba227c37c909a811f3b9c34186810c8218f432781e710c6098c43186810c9e18f4341808f21360d2c054843f063a16f448590bf164d098e46889f116aa426c1a5896f015220d41ab8fc316a5060e34285870306079c34189f1011f079c340863f0d063b9c48689fd13b6280404784dd087e112427d8eb283070e8c0f386810c9e1a0c773886321360d2c0c18b5916aa1b2c5a985a91eb625ba0c1c1e710c611247738683113e426c1a58183020e098c21f8d8c84c72ca45b588b31f2a13743f1878704c62c045cc892084c7070c2884183913e426c1a582cd10c60e8c0f386810c9e19043418ee71e62192c0a682630902401480190e30e16082c13e828f052209bc0c1834685232d645aa917516a50a3e5968b270d962ca2137c5570f163b347ca897e84c72884798812d03b2) (ReplayFast.packedGroup 6 0x7ce90885e681bf037c6f541c5a42a17a2098cee9092d04860d582c4810302040dd8ef0811f29ec4ed81310666192c166889f02422c9c4ae80c7011e22e2090c13104ea2ca4199889f038604840e28b1d03e61ee455e41c5818604c6002801302622c744ed83251a962572098c0050a0e276c89c8262824322d47d7406b925a29540248a7314ce19540358fcd14dd01ae03589a30242223c53a41219346048401f8a688243012453986770f8a3b3483489a3006e29b40908a710b7a17040984049806e29b436f806a806f01ac17f812114e214d401b8a730cee392c3e686bb038a0124301860101ca08041498f54838b071453a812114e201ac4d185bf111e29ba01bc1c514ea04842ac806b006e268a00fc5c50a6a0bfc33b80491ac2007c7258ecf0f9a08043ce86bb0e1a225c828840f01ca0b1a0e2c535024229c42e2820880d707140358a6d0a6a28440908a7114aa200421d85d10e261e2c53a800114ce4c2c53441c594ce00f40358a6d0d322952035c9a3024229c40e28a731422195c52a86730f9a136c2db806a838b161492e812114e2071401e843f142229d432e829514de048453889a3125a48fc01f85bd23c229a214aca110cba0484538829511bd08262b18a54838b16143a74131a47e29ba090c1c514da14d40908a731e761f1c3c6872914a9048647589a3041200f453a8295054e29cc0e28a750fb204c41a585bd23e60482153c1c514da29d432c8209007a0a9c4d1820f0b9e34da153ca75041200f414ac4dd14cd082604e8a73221207164d18583038a29cc42985b905a233fc21b8a7514de200471041c595be071450a8853038a098c53983610b72268a0e2c1c514de0a644d141c59346162c53a8537041229cc0e284db0416160c11282d1260108262dc858b14ea00f4325820f1a6e109c4968971041229541d98a6921520a9c1d684d91d25071664c8a728163067c14a81c50e0a02c2191c6770f8e1d7c4d089a31b76269218ec64705c6462c2444319911e269218bc63725d9008e01183b884e7008c1394175804605d2188c023116d0c2e0118f568397008c0e5430980463dd2034c02300d10036011800c860b008c7b842ed80463d7a174c0231a310b9e011920a85b3008c18840038046000a169c0230e490b2601191dc858f008c63b42c580463da2161c0230d5902c601180b0857f008c36c42bd80461b5a15dc0230db50a7601187d48523008c7c5428f80461f0a141c4f3061509ee72b800484d3127c00742319c5e08c4134426f869e46c2134c665236217742c0901283cf1a3c0d8418983122a2a0d8c1b10312079a102c03706d20b220f3c33714d2061c9008585150e366c53b41b185da061a0c4cfdd030d01ee1ad807b1d3e017a0c3c18716a2062493a8a8e83132d1c547818716a2003c24f8b1b1b362bca0c3ca8f12da358c5a780130b96233c114825d168e1da45a540a38cca42544894081884a06c203fc985130217044c4407d875a081455d407b86b60b4c1358c7123e6024c1a281bb0bd101e613585e48047008c03d86730046195432b88410046194c20188cf00f101ee03c802300261f1c3d0807921461dc403e808100f601fc11492df118e420c45082790c0a234a03fc0790f8e1e848518229102901ee011813f106101e641080a300f221a4011808100fe061c3e387c50f423b340c488710b2a219c481834b1d9e328403d4189830e1f1c3d080a3111e428c4334187804619cc32a885481472084011883b0cae136c03e8081023619cc3e38771007e2164258845b10a901e603e80810ff6028c283884f104225dc03c8851097e09a203cc0230d1e028c03c84db0ff61344208407981461fec2688079030e16d441090e30ff218dc1688ccb117242ec0499056830f028c28387fb004601f40408867214620843d187a712ee1f243bb88511e5a420c13440a38046028c13188210ff601e448e40a390ce433c33b802280a7334425a8dc48047014c01187fa813b1284697407b857a100a011c05310da014c0518821013a01ec040802300fe3524194833d02e609bc0c38a3709f5061e04e807b0102008c03f8d4904d60ca419e8c931ab2061c2698188830f008c040807b013a356403f8d4904d60ca419e8c93030e062697f8188830f008c040807b013a356403f8d4906520cf46498d5504de061c14e82830522350a0c4c26f034e0a3c0f3885c804709bc04e807d00f63b7c13d826b24763d2c77f8023031234f469d83d11a81062613791bf031109ee137809d1a3e05cc15f82bb04f646fc91d802303110aee19d82bb236a330a15fc07b00fe0cbc6a342bb8c960fc41f688b90cd219943c2427b80f222e413591f31a3e10b413d4291810201ec3488d5b084e355c284885c8507027403d8081065201fc6a4833d1aaa05cc135826f0a020a0c6ac8977053a216426c885c850701ec040807f1a9232242808d5b1ab21a44147418990ba0a0c0c4427b82e60b0204ec0790c96027413d8291012602542668cf323c62ccc13f84f7068a0dac643429180f2025404982a500fa020403f91bf1b9609fc82a8290854b429413582f3068a0db40b84291909e2164428813310cd09ee13d85b912ee25c414e884f00fa020403d82a511860a4401e42a590b201f4040807b21be1dd43ab84070762214214ec07d010201ec465888d1152)))) (q (q (q (ReplayFast.packedGroup 6 0x442ac819903922f9c5ea8c13216630d401c80db03420a5c4a3830483930c240088239029607245f28bd3184a2fe45dd841f259a0a3a0e4c06101ba07245e78bf717c6068420f80691f660b220e4c1c9083e105c6068c5901ae4b6c5d141c981ba07245e88bb503560b9a0e4c0dd03420b9c6068bb9052e0a3a0ccc01118462fd45ef825b18d2052c14b841f051e2f12001c22b0172002c0d680730022109c7ff8ebd00060c340e44003884e3ffc325864d049215b4251832b0296109c7ff8559056e0c24008863b135e0dcc689833d033234a4125800317da2f646008c49082e0c2a001c0dd0836000c5db82e71771000e20d84910006300c9828bc68497004460c8bbb17924c1460d422b817213540058073002218d432586a104560c342c4832b1d7908ae05c84d50c6a1a840d680730c9607242c484d50c6a192c32684a300021a842f184d50c6a1a84213864d046e4afc0088687051a192c3268a0513da498c4e941c9884e0044326825506be15cc474802f079d02e600581ad00e608ac05c81c911de18d43268c650d42092462783d30766310a05cc00b00e6004432580b9019a0adc15782b308a2095428d858917e630846048c67181e156406b8261173e163c96d8c54845701cc008830d25de0cac12841c98612004432581c9045631945f98c210b1208e42ac8c0925963d8436192aa845707041988372839300441c28c3103820dca0d6c30917262dec0b7851b172206b40d0864b172616242ac807316fa00445c08b7f01ae0c2c5ba841725b62e2a005c24b0612092c005807316fa2e140088b81045615645bd819f038e2dfc06b830b16ea102c07692db08a22e2c28d84171721071e5c981ad84722e0a005c00b06e2092c039801104b6057461c803920ca2f7a005c371049608ac2ac807306220a8c184816f0a0e146c0b08239038e002c06e92ab0d861b247b08705259630245e88bfd035a0722005c011182a2f4c5fc800b17750c26325864d0a4e128a151c151023200441518571038e42ca151c01102ae3af41a882a3256630ea151c011061230545e98c2517761074151828e8613018495586c3256630dc5eb8c47083a0c22188c3710072092c11580730022052c0a390b31d7a4acc61483d3186e305c6238bd7033e0c421b8c24b045601cc3268bf517d20dc45f683d307662faa1b8c01117ca03742b890b317c6052c1d28bb68497092c3268b8f06c331341e983b31881092e0398bf1002208ac63085710ab2307c60380d725822e72115c0730892092c5c98bf5187200441b0852707060dc411581b686e3193427f880118890d86630824b8c961622115c01118460ef43ed8ba080e74acc03941c78022055c0a58b7717522e9c5d687d1174901ce1258245038e092c12283611726318412284230c6e18d411580730aee0f32039c03b02962f140088c2318160a4c06e80610656057419883a500e62f7c61c86c3033a238c15e8c65082e3bcc62b436184960914622424ba58a30cc5c1803b049630d40088c130c961934117800706c230bc77984a31856146c293841918622f540d081ca86c318dc31a864b19ed092e1258b8306a30f4c614424b9866092632590d080230044124824d186500460088b8304962e4a008c64d07660d441258c2700220d4456d824b07ae30b21a8c64d076600441b0905306a10d860088ef30c961a1c16882db21f634840fc89b086a30d4462e401186c2092c614836104960f546168361256a186c979832700210d86326835f876606da1acc3d106af0ecc62241f983f2136a1aacc5d17264bac7f9835187ae31121a7cb7f1712156c5ca432f985a0f5461442f98f460bde22c9248859f024c04a890305d6415c8528ad102ee3a92152c5c105490a0677982810a822e5a162cea912390a963d187df05ed0416082854115a10a460d58491052105c613585b7058a0a2c45c82cf042205c44e28089054905c613585b7058a0a2c10888b9059e02140b842c58106024c04a82a502e305dc0b98170854f00fc693423783e61fc4035420985a216e44f18d06814708dc10482a703e6028c336866b0c9e0b146428b13136e26342a69286858b325c96b89aa854f0a9c332866b000a028c86d873e854f199403d800115e219ac00280a30cda193c15342378cda08dc332866b000a14d403d800115e2028c32790db058a3d4417282f9152628ca162c001046e0ebc23b8fe30eba39241bb423783e6136a051c07b0cca028c11b907714e508de33289d3014701ec33681f309b6046c268863521c6268a03dc66d046e1994336807b14522894332866d146619ac3a0800480f71994335800500f600f4591874115ad01ee162807b0cca18d405185b905a2478c49c82c7840247a203dc2c705ca0b14332866b000a01ec84a85351b26494203dc665058a2ad405186650cd60014585832f00f62c1a104c63d0c82082203dc8a500f629ca197c5bf0f72274c53981c31f890ca61009110858f0b14332909512c10b16332866b000a19b43278af1058a0a9c57542c58cca19ac002866d0c9e0b145148a3f1472289426b8924858b19943358005058e0b1434c8ace858b199433580050a6a0b14163c66515e219ac002864f007a2b5c29a8470858b0b9425742a794660b9423e4295827a244a104d0bb0d3642fa100c1f31fba0d6c0ec87ad1225) (ReplayFast.packedGroup 6 0x18ac7258119150e269c2a081a3014e16dc108826b16b60e440834073807208dc0c3865100c601ac89083b114b101a67698aee80c700e403191390025018e01c813f0072008c1b791b7002500e601c8063151a2b3c5a6843b075a082c4f6802300d2061c3998cc5169101a67e989ec80c7000c01189ed04160b442dc828d01162b3c1d680630b06001409b84e91681018e00182d10b720a3404984e91d9500e65468acf075a27b401c8b4d087607dc3d992e10572022c45c8b490b820b1c0c34039951a358c01140258b7a171413d4023921224c4011896b004a49d44b2402583ce061c13a92b1101225a2011c11b126205144b586770f8a3b343e387a105d624c40f9813f030e259c85588cf12c9004611b811b06d237048e6866d1916177c028801109fa000c2658d73132d00461a480ce8017136c13585b7068a0c8408180508007002c0018011049e052461740118016000c0a48c608017002c63080730017008c005800300221a1c01c80250c3e018c3268c5d06b23142031c0f32605009601c802300160044325864d0d0e018c012862080c7002c05040398046002c00180110c6e18d431d864b0c9a1a1c0b790151de616ac0af917900c608ec18f84db0071018e00891790d0e002c31b85ab0c9619340fc8039a1b6309a011c0690016004434380630c3e008c001868902be056401c8c63183e2f0462f8bdb0a5603fc14b841f1db60b642488c4c80d330cc031c003048e093c034806317cd01a60018155185d018e001824f00c6056c617406380064acc11d824f0172002c3448687186a2ef46188c27015a001c5ea829700c606ac20f804701fe07b40708069057e0b0c3728ffc817300446094023804602e400580110d0e188431a86a10d1218dc31d863918c6307c2948c5f18b631342ff81a71de6416a05cc0b918c2008e00186890c96193401184a281730efc00580110d0e1884050c0030c6a192c11d831680e7000c1278c2e8017002c001815f049e318201cc00302be054c5d9400b80e600446098039185a039400580030c9630cc2c4823b048e15642b5800717ce30a414981ed081e0a74617815b02922f540ce8bbc8073109c00180f3089a002e005860f1865002e00180110d12413c617800b185215ac80e802382b614b2005cc2d0c9a0f44961400380162e3c011864d0c96000c5c492b3170e0f440128b8c8017008c00580390006405462040038046000c008868702de146c0504039801600e400180110d0e0286827898f0c4100e6326864b21b608dc011800b0006028421786890c723bcc28d83fc8017008c26a864b0c9a0ecc29c800b07ae0f4c86d8c4b0a363eac556400b8c9a0ecc29c80230c96002c012c51b0945008e326803900460d8401280230006028663085832529008e32683b3004a02840ae80d70072000c008819902de008c5e98bdf029603743078bb517c206ac14b841f017205d45e740b9848a2f7a011c5070076008c0a5883f1789008e307803b07a606b40d0850700c202e46298297083e008a05cc03b01b6107c20b80b918b1036e0d081cb01b60a5c11c8c0c81b7068406d8304835b068406d80111846183c612841f060a0044966823917f106660cc81ad083e105c6238c3d216e17546db41ad82ba2f5c0d68c470c1e31120d6c1a10022305c06e86870b7a0a5c30f8175048a2faa0ccc15d17ae06840088c1700c206dc61d860f0836311c03486ed02962efc24881571f462eba06bc0a10072009400180d71786052c62f40d798be05745ee819d00223084632860f18ce0a5c06e92b3188600ec1e98305189e106462a80b98b0642da050c039004a000c3268c2f02de11141d98c2707a630a46198583079901ce325864d094630ba01ccb8f172200e40128b790c96193425180a1171212440398b828143193432583b3170e436c21a83bf0cee35941ee40739712106c03380111702000c326852707662dec5c381a117260e243078b9500d21cf41e28239069d00e65c1814b171d009600180110d0e1884827898f00720cbc97486890c96193401240398d12192c3268b8f17060096251815d0a59002e61d8c3f07aa2e1a001c64d00164aec0058b93257a000c0058b8d07a22e245c9864b0b1215ac5ca84130ab22e3c03980e500722dfc008825116fa052c1738b79033a05745bd400b80e600e400180110c964b940058c0518ba16242ac8c2d048a02845f7400b807219341eb800b07662ffa005c3d507ae002c9688245184e193410e8c28801701cc14983d70072000c008864b04aa09442c480b900162fac5f89273004a40540a58b9b17ee2fcc5db84130356085a05cc55900224b94050c0a1259501ce0018011183a2e0400883d72566305a01cc0030072317411c8c2c807302e411c80730022071c01c80d71d8a0c341898011000601846118c39178a06a4174835518d1035e05c823900e6004400181c725ca00e46118bf518224bac1aa90b718d23e2462b40b980e6004401c864b145901ce0e3822f25a100e600181c7007215c462e864d07ae0d5a01cc003038e4bac11c832e80174bc45f7400380062e3c039800317e2000c3258c610b12156400585710846004460f8c0701ae4afc5ce400b8c9a0d82001c1ad001601cc008864b0c9a000c2c4830d04aa1c2401783bb1faa06da001c003017213540d6830900e6)) (q (ReplayFast.packedGroup 6 0x345456a8fe1001501a600f89770159004600f81f314c202b44bb8010803f01bc034801f015e02b42db86770f8a3b343e387710f1a0bac481826b214a0d2c0b68ecf0c4e16f42d783df2106002c01f90a700a102be023816480d301a433b801f008e34343e482eb14be29840b280738ca20a92023d1390159007e0238069156608dc55b801f155e194433b87c9015a0bac1528ab1120601cc91f404780d208dc33b80f505d6011c58680af0016027c57440afa5be29c2023c0f5008e002c96f806a808f03d40e482eb046e19dc3e387a10ee21e340578199114e2c2429b91a707c2455c02383a904ba387c1a3846120dd066617586770f9a1aec3e38199013e2b9a057c0f5015e072617580ad260e19dc3e387710f1a429401c803f02da0624105800b07be18b42a840f58cee1f1c3c6805104164584496813f12a901a633b87c70f1a072410580f50396423c33b87c70f1a45843e28ecd015a24ac0b28ea900d2297a0e5c0f500d5072607a86770f8e1d7c0e4800b24ce01aa0e4c0ad026601420b2c23700d6343453240f581ea082c09f80af8cee1f1c97183af015d03d66b18050815f1e348b08e8325c502b607a8013039e03d400988cf015a03d400986770f8e02bc0f98a0b0f423ddc0b2926a815f03d4056813f140502b607a801303e6072405788cf015902be07a81f3002619dc3e686bb039202bc0e58601119e3de2057c0f503e6004c33b87c70f1a156447280af01590756260800a839703d40098325200203d4009843f119e27c20e4c13f01e9071e2f8800a81eb0c8c07a8fbd120103d61318901134a071c07a800a838f26a413181c71f72491a0e3c9b31e5a269404f82eb00dd06de5278a4b218a28920d8d0b9051106b622d8d351f3e1f740b687710be627120d3c35b0689062610d80a6826f3d0435286a3000a13542de853c826716e409b40d39cc2396c2548dd080fb000427a828280c7003c480405580fa29f402a8063134a16e452b892f026e035c4bb800b14f201ac1f083b1026633a4541407d80c626942dc8a57125e04dc06b82a712ee002c53c8a83246e01aa031c92f00c629f44d2805500fa284c0c48205150501f60318a7d0a6e29fc52b80d314f20624541800100160f8403e41898a6e29fc3fa8a5681a7018c53e853714fe269452b8055034e062403581ad04ba06c454180d324461e8c26a927b249106c64d2805502f6133409b827f145d06b628784d51f6d069e52b8a7f087a141c53e853700aa002c86283e1150646fc88e808f0b0a1124757406394fe269452b805510ae4a2c53c843d04d600fc0b885471506284c031907f0cba19146ce85bd1e15068e09b800a80ab24bc0d187c71502295c037805515061e34360831914f901560d3812703461f3c3c387cd0e8e1f1c3a5878d0d820f6453c805514f9069e540806b046e376c54141a38cee2a020ccc7a10f1a14dc2c891a68313118c2fe81ef0c6600fc45f91c321ea11fc24d8449075a10ec33d41878002002a001c00303f505d6001934682df000c494416980060bba0b1c00321c5057e001899482bb000c6ec4159800637e20a9c00309d5052e0018618826f000c8f1411f80060832083c0031679040e00186e081fb000c86140db8006407a06bc00310fd03460018d72819f000c1cd40b980064022057c6770f9a1aec3b48d3f0e2e360a056c9fb1406007c503409d80061a32037c2630236004c26d809d00de456429d91f880df004c0358263013a00040568c8500de295a056c6510cae287a04ec0130016027411b806b24ce1d943e78f2d1d8e287a02ac49d0f6e26f40ea9149195a1ba43218cd300aa16c413887e8813b004c00182630236136c4ca8fbc8093175c35040238006358c1988d171f0643b426881e901be36041548ca3226e02bc19e8125023e21fc6a885ba8017002c0568023009210d433e8a8508722962024c0ad01722a2c00581e7030e02b404e8f0d150a29dc74d8048817302b453b80b9150e002c0f38187015a1614158874f00923a6c54240b98016079c0c380ad02d229da056c0b9015a002c01180cf04d2034401e8ae5069610e451581b0819f008c0ec80cf1382275a067c02300160cd40ec80ad075611bc06b85fd0766033a06bc0b9015a002c06b81dd24662cfa06bc00b24660622067c0b9015a112472e843908762cfa05cc00b01fa008a056c00b004603f4056800b158e2aac05c81e7075e061c55c833511fe38bc56440b9959a008c0058ac710f62ae419a80d11e3e0d2c4858186815b002c4cc802281430b3c45c40698b6e09ac48182cf02c60a2a031c26b0b6e0d046898cc3056e4432026c00309d100e616783208017013401c80230016061c11b897701410136001803900c6013426d800b0046098c26890c2809b0bac01c86770f8a3b343e387a100d242ac0318a8700d200e433b87c70f1a002c0318023009a02b497a8a58815b018c035406980d2028603189a680d3000c034800b0046134c03190c3151101ce1a5832c80d300e433b87c700e601a4565407380160b14011400b8072018c00586770f8e1e3454486c114b1002e00580631515002e031803900e602844d380ad00163b3c3be85bd247e2a1a005c06310b61a3c01c834b001502b60118063134e216c2a340a18046061c0318171134d01ce011820b00e6134c01c806310b6) (ReplayFast.packedGroup 6 0xd6074820b014200d41a5807304c602f400280c502da05ec06c800a818b01cc062818105460fa2062c537018a13341ef819307d2022c0b282bf1c4902f60748263014202f40bd80c50a1e0d1c6db81c105d6160c74340bd81d2082c039800b017a05b406cc243041a116430540bd814202f41a340d585e61bea05ec00b00e614dc05c820b01420d2c2dc82e305d60b44144808b017a002c146827b0152297205ec53702ca0afc88d40a185a203a413180a100160cf401a84cd017a064a050c26b017203a403982631ba60a74050843502fd028601a826b017203a406a84a50696097403982631ba602841d9829d139e0cf41958e5b1cba034c71d8de31ba20f8426a819b03f20ba493740a181d202e412e826b01aa1a3c13182af06e63ed42dc8dd30141035606c833d006a03a406e8263017b09ac19c8267067a0abc04380b901d20e7c06a84cd0ba6024c04a8dd319aa079408383b3038202f4215842f07410376074918504c503660748263001609ac0398537055e097405c80350b7203741b6897701b20a7405d809305ae06c41058119223e1e2c3c9879f0eca455c88b822a81bb374c14140d986da074a05cc2d1017203642dc80d71d0a057401a829d01ba0a2414386e301ee0bac179810b048a04ec0b040f7868e15f46af824502c1037616880b90b72035c678825d04d60ce4039845f1c0a362206cc5b901ae33c46f789d50c4902e616885b902ba3a1406b82f104ba09ac14e8073234e1e2c3cf811d2109028603986210b7a0a746c4403585a200d419580e9006a028406c81b303ae074c1b98cc3056e0abc9428f67047900d601a80a181d2098a01ad30f01720d2c07485b901420dac15b82af06ca00d43119285008a06340c58185041607f43918583005a0014703807302520602050d30f01b206cc07481d7039a074c66180a101b202e498781d7039a03740398dd301ee04c43da800b053a0ecc72d8e61094e0f846ef822a826310bc72640f783fe101206ec0d902b6374c09840b981b206cc07480f703d64c3c0e980b902b625241198f6d0f6a0b0a05cc1b301d2036407b81eb0b7203741598035031a02e412c40dd8366036407b80e903d6074c98787430466321c1b9840b05fe374c07b900d053a0ecc71d8e591cca39845908cd7052e051c0a880dd1b4a35c407f829083a74c3c2dc836b12ee01ec68340d98b72036406840e9a0ee03a20bfd1a70f261d643b2925f24ce08aa074c0e90662128c098c29d21e103a6742817f12ee0cc44e087f7038600140e98f87086a03a4135834b1a16002c039835b05ce04c463c816483a70cc43fb80051382074c0f1817f0696342c005897722d20b542dc85bd04be3dac039920d05ce03a43f0849704ba05941d68d8882ff0cc40bf42ef8a6e09748ab42e79ba607ca16cc073075a043c2a2800a836f22fc0054003800606da09bc003026d00960018024852b000c14a407f800601fa054c003015108b6001822c8593000c4ce411d80060472002c00300090b16001831a8587000c85e42bf8006233215ac00313d10ac6001886e854b000c48942a3800644a214ec00321b50a3e0018af0851b000c214428b800611e2101c00304050a0e0018f8c84f7000c4874279800633b213ac0031bc9098e001893884c3000c445425b8006236a12ac00311f9093e0018b348497000c591424980062a52121c00314e508de0018aa68457000c55a42178006270a108c003158508360018a62840b000c57041fb80062b5a0fcc003110d07de001894a83e7000c4ba41ef800626120f4c0031439079e00189d283bb000c50441cf800627da0e5c003136107260018a0c8333000c5af418180062aa20b4c00316e505960018ae2827f000c59c412380062d8a08dc00314a503d60018b0e816b000c52740b180062622057c00313c102b60018960813f000c493405d8096342402e4073800601cc4c040538cda0da46e08c8b1e820bac1a180d11066014c0b4818080e7000c502814f154501be5218c8680d31344034836d06d63efa034cc710d4e1acc18140578006292c52785c114a5014616d82cd0006282450285c11419011e4f7800a8073118c005401f84da1662009c0e10161004684489568007004433b87c70f1a000c028820b0d79000e33b87c70f1a004435e80ad029e01bc33b801f0006118c00580ad04861f143238455002614dc29a805500d2027c1b48aa480270bd402a86550d6d000e056801300a201bc0a780ad0026011c02880390cee1f1c3c6801f015a004c02880110006025415a891b0d82174402b82b9050a0cf4034c7a91531015e33b87cd0d764aa45504003803e004c0288057253a048c33b87c70f1a004436085d10005015e33b87c70f1a0e8c8d380b5251a000e0018a98808f02b40098efb0b6e4c1c02b40138022082c37786768023004402380128023004403484db0cee0bac3e387c90f4202bc29b807316222992057ca5f00d3295c03480ad0b6e3fe400f4069815a16dc00f8263111e0bac48190a5069647e40b6800b1e2a491c54b4011803e02b400880690236014433b820b0f8e1e348b080af1d0a03d45328a5714be296c652890281eb007c05680690236014410586770f8e1e348b080af1d0a342c09f8d1500162afc7f08ad2815f298409f8adc80d3007c056806914c22b04009827925be))) (q (q (ReplayFast.packedGroup 6 0x64c0ca894d0366012407c80f70a0602e40598024809301cc1ef83e9000a19bc0ac921f07de011c012c1251de9005e1a58073014202f41a386470c82191417580f700160f7c6db818511c60fa4159857f0009002600180a102c5000e0018009002e09ac4e290a5068a0224322803504fa08da00bc003008a01cc00b80e9006a25dc0be834504ba403c29b908503d20be4035401780e600240018045033208141f08017016a0bac1a3825d210a1e9c3bb8132802f08141f08537009218c4171919506861ddc1a587e31e5100260228003001201cc00b81fb09c6092a00bc0730a6e431410890c50bfa116c32d80170fba1e843de8db10225002602285fd000616dc13590a5017e0d14012864504fa09240d68054800701140b6807d000606640fd800900e616dc13580251f3e092a004c2750269000e03e816d008a01e400480730a6e01cc00182e5009243142e08f9f0421012610283e10102093a004c079008a13640b9816d0b6e09ac0248ea323e60f7c2de90df0eee1f8c34980090cba00140f4886100bd012603e8079008a05cc024820d01ea1e140364049810a012413e407981aa01e43ba87a501da1dc43c0804500fa136428a823681db172c11480ec81eb08dc0b190c500e501e606a816d010a011486f807907be062403940d5808a136403e816d0422005c7ce8f2080fb05b4074820d01d200d4022824900fa01cc29b80790ee61dd43d2915704ba0d044bb82eb04860bdc0f4407d89b200d414c8ea323e6240c00283df0b7a00246b690de80f30f8486f8d97049501160d2818100fa028406a8165008a0954641807900e604fc046803922ee03d2046c0a1011a320c03c80f7001636dc688921f03fe10ac2a1819313ba3d941a28641262209dc2bf823906f901f606a816500fa01cc29b83e10302345408d82e5023a04fc054891680fb0354022826b068a01f40c040d5808a09540b980d504d6150402f8ad101260b047f440d5817a05b40b2812300e6035416c813e81ab059407a82bf021d01160b280d5014202f400281a502d205fc02280730516066c08b83df02620afa06ac1a700e60694022c1650b6e001429a812304aa05a40bf80450f621e342a79055057d011613580d50b6e180419f85bd0572011478141a782ca0f840cd81a581d206020cdc58b000a14d40b4817f051634120c6c11f0b8206020c5c9e5041906161a38345038243e20bfc169087a048a0bec3e1041905ee97e805482bb16fc11b40f9817a028407c410982124a4a011d0770045054683b82a504da008a076c2ef00e500ce061803320ee0a92028c0b10fc61a542de923f00fd00ce08c912509a2078406f852d01da053c283913d013600cc0a88f37064a0d741148f831d7e45fc0288ded034a338a0a8c119224a13440a79130826f08142e08164823f047c11b413383323b0c1274097812e0752098c03901ed04a61999062823f053c0f7411d84ea048c26b813e821f11640da410b894a1412083c4a508d9041625283f28017130c00540f9898a002a07bc4c7001503760be800a81b30fac00540d389da002a068c4f10015031e27c800a818b13dc00540bd82f6002a05cc469001502ce235800a8143133400540978996002a043c4c90015020632d830e80fb40a4082407b80023f3a038c083059d017e814809680a71a2c0384049810a086a01fd0470ce100a616680c7041617f4002845300bd005e102816509ba34d484c82c50b7a48fc039400191d600a40e588eb0052005c0008dd30486028c1068133006a0a9c005807308b204da014c017000203a40fa401780522404014801700020ab41ad9101065208048f486110c2e027435186a7096a19040dd913b06e900a601480011e4500a600b80530b0e03a410f40178052005c2dc8dbc8053000400b81b90052199414a4029802e06e4000803f005234e201fc0170372000469c868b0402047a014c0170c4a32fc0dc835b2202435416f917b0101005e00b80011f69005e0008949000200a4024807b007e16e406880171d96187c07685bd22a23f1c12e820b24ba3c440394017802e3cd48368613006a1a9a03dc8bb0ec603e47b6404986b608048f48fcb1e1d00fe0008d388053000404280872076069c7548d38802f3d041ad85dd002e00a42dc8fd88053005c00084371a71005e13791b1002e00a427b8e26805300a42da85b900020b6c118800b00e608341d681cf021e02ba014c301002f177400080170052022405980c12076112c01f800b009218742c0825b00e609841db84391d21012681d80011e8216e41ad8d38807f030400080b3089600a42ee83c70b0618748fb868b227d00063f38001042e1f9c074804d04c5000601f804901461f9c000800b00e614dc1f0828f00f61a8426a84ab127e1dca03dc7e70002002c03983e10b7a1774165807b00090126000800b0fce01242de85dd0bae001403983e1059601ee3d187530ba101263f38ff90b72072c8458ff90b6a1f9c33580050c82000400580730a6e17443c5879f22ae09743b6403f8bae16d400089ad0146012449982dd00f900d601a80b901d2374c1314035814216e401a8df4806f0a740694035814202e4074803506da0dac03d82631d52082201ac0a101720d2c01a80e9030241c40028535041603a432c820d006e0ec42aa82630f1600fc76682790d2d) (ReplayFast.packedGroup 6 0x14131402b80560cc4194402b83963f4c015403585d6016c3348b1501b5000e001802b01d201fc05881f3015a10fc1b1403184d647cc751842d068a16dc05f8031006a037404c801d1b1d00d613591f31d4610b42db805f037d00c6135834105e60d1475180b701224a4c06c8f588057000c1314025835e4a4a011ce5d19b60f4c733401f80120a9200bc02b005e152401882711c0e16c42168d8e8017034c29440098006072c000c003003e008c00181cf000210e410b40018006085c001801700020724005800903ce073c26c83ab2469005e0058009000604f42da82170406079c0e780af09ae04e2005c0090006079c0e7813d014203f40ee821704060ec40578dbb24121d7c1ef8781242e03e2004c003027a001411486fc800b000c0e5400183464154051800301ae04f40e5835b211645ec0008f990389000600181cb058e0ae482a80a3211616f4000800b002e002417180050a6a180c3d887bd0cc20b22000c00103b9005e06b8003027a3ac40e5400b88b2079a004c003003e072a001c0030016334405e816d0cda0bac01f8369001214dc00b8dc48017012400588b1000600941ad8045001214dc01b80bc80170124022800b000600941b6835b001200d482e80bd008d00d601a80c4808f000c87b836b09a61a741b680090b1641740238f4f007203dc8e1921f02b20ce4142820b22c245ac18e4049800600941ad804500160db41b580090002012405e80a1018a011c0c982b10399011e0418e7e808b000c012800b0d3a0db41b5835b09a213cc0228cad2292321c0499323032605dc19e833b0206011c28d84d126460554110404789e6321c04984d10d3a1a7c0008531029605bc7e8828501f617842c485c919ed011627982b11e89002e005804503b60402022c0030016028c35085bd09a2452458c80d7030e009400485370b1600040ed8f1b04f61afc14e83b3084e2114029806902da0cec0ab849902ea39647308da509220842005c003004a0d6c0048001008a012405e80a1001603e402380b9011207942ed805c809308341f08237049201ac22c83b10f361d543a987610fd60bec7954045800600941ad8009006a06da01bc055041a0f8422d81e919fa092201ac0370492135c02a402580063f4c0048003006a009402280bd06861904351404580020114354866b02ba0012022c4d5006f14dc0f4820d00aa0b941f08663122d00960048537004a09742c987a30b16000c0f4820d00aa4bf4476818708ae092416c806a806b002429b85bd006e00d405e4037801200942de826522f6162c00183430c821a9403d80370142031c04e8ff704fe075c8a940378a6e00d60f4817b04190096004853700060d141a0816d017a190435280178d4613542de818a8013000c0b880728007005c001834b001202f40b6814f1e2a060200bc14f00a9000e00480bd029e0094001814f001202f40b6801706820b8c17580a9006a057c03940358a6e1e3c3b98ed10419005e0018009017a05b4026825d04d601cc29b80450f4e1e943bb87e11da208440b285f704090026001814f009a002400b8345201e0d0c12e826b05c601cc29b80450f4602a43c7802588b6015200bc003002e00dc268814f1a0201340e0834b00124c34012863f0c86191c1a3888104ba099c233810b006a089436e4025804a000a01bc1c1029e4c3426880950bb617ec0258d09006e077c28e851f1102415c2178178802f000c00b80258f6e009201bc2eb06721e1414240258006076c01b834b0006053c26885fb0326064408c829d0092220417980248093022c0018009009a0bac038834700e6097429b80450f461e9c3b08759222e33ec11540458b26455c09b40378696000c0a7930d09a207441b38fb10bf600dc35f81e4806f00b408c800309a217ec4588025815200240a7930d04f600948528f0305c616f40c086950fba1c9c3af87bd05fa153488b8242804b002413d80a90006053c02680730a6e009417187bd0fba047c2cf8180804b01cc29b800904f602a4001804d029e0d1c12e80250b2632a43d1813f11da046a012c18d00e5005e1a58009000601340a7930d09a218fc3218647068e429412e8267004a45040e88fb10bf60454095801703ca040c01a80cf0afe398c11c8036804b191c852834704ba190c31f834b000601340a78881004a033c2328035008a16f46fb404580e60a7412e8d88806b01cc002828b01ce08b4654878b057e2d9a012c0090c8e000c0a7930d068e099c268802504fe0272012c4d1032a04ac0868106802f0e740824009800613448a38003029e4c3426880950126005c069800901a201ba004c00309a2053c9868095002e024c0044017808e002c05c81e48013000c0a784d11a02034c26f80170301000e00480730006028405e8045004a03a401a8345201e0d0c12e86470c82191407b800b07be36dc26a8de1210a00143d281e91afe1f8432e90b0804b002403985370006028405e8045004a34546578049069601b407c80f709aa11543238a5d068e097465482e500ad01b60248003017a02840128c830112277421581c705690126012800900e6000c05080bd008a45ec1a1864701ee002c04683df09aa378400240258006028405e809d004a0d141a1827f0c8e064c07b800b08563faa012c0090006028405e80450696005c133827f0672)) (q (ReplayFast.packedGroup 6 0x260288025001e0124004801102ce002c123823b000e394c6bb8dab1c020e9c006401183b6001401280cb00a6050c09d8021251a2c82005ce5f000a0eca004c0050012053401b86410c7e0094065805300b6076c01081791dca149421081d5021200a2004cfdb03b64c6a002c04d00120094013801b02ce002c0088005103d002e0938058800b0094013816701960044320928d024e00a40059293000900a60288025019600a200dc051004a003c00480c1029a013c242863f0022006c02c402780120442012c05b1fca0124029801d004a050c0a6824d048e08ec71f8d7701ca0f346d5801d00a6016c02880151cd23ffc38f840f1ca635ac14d8e32804b33741eb83d51cbe0f24734402180be0f2c016812d02d5002e06592a1004a002a00dc02f004e006c0104063875e00fa000c20f000101868f7800080bf250c000400f801e330a02ecf2f0001016e86c800080b3003c72240578f7e000202ac7c10001014e341800080a33b9c000404da3560002025c4a1000101263428000808f19a40004045801e2a42021c00f00a90106007885e807f003c035403d801e2a6a01dc00f143100de3408000806b003c4d54033801e285a018c00f153d00ae24f800080430d340104029801e2202011c00f075e369c4d5893502e22a6200ec001003a00cc014803d006a008a014c00100660bfc0148007003a39cc2508ef31ce200dc71e8293005600c466d814902aa056c1238da9030635d46f3925d01fe02ac0ce82d3082e39d2018c001006e38f40158029000e0a4c019801d1ce6127c9018585043a0f3480e8e5d081639d401d83051ce606ac0d08030806700cc01ec01d048e39da019c001006e00cc0148e73093e09642c283cd1c9900de00e82411ced00ce007800108160074739849f1c7a00cc7288cc30cca48042c28247127a3932019c02b0052001c14980651ce600cc15e82bb0d860a846d481490282051c66d8d750de6379a019ce730352067c018cda9028e379a015ce730b4203840ad8de6805300741178e76803b000400e85871ced0076000800f1ce6127c0148215006600ac12882570b0a00c44c783cd08e639e406080cd01760072018c001005600c4739402b8056093473b401d81963974170801d0b6e0a02015c0011ce605246d481551aea03fc6ff804302b6379c0ce802b1ce200a40f6821500ca38f4129829301c216142e68e67224e40741e58e7919ea0e1c1764033800200ac7388dff005207b473986652402161449e8e67006605240aa815b049a36a46ba8de71c7a067402180ff01c20a4c2e640338002199473992010b0a24f4018c49f1c9900ae0008dff005207b4739849f1de600ac9008e4d000216147398ef31cce02240a4815502b601dc1268da91aea379c71e80ff033a038414982731cf220147188c751ca23d0c73a841b09220482015ce731de6399c6ff802903da08540158e77006238f4128814902b636a46f3819d01c209cc73c845d100a162c38a8e30806300047398ef3093e0934726402b8002199c2c282530af215ec15585411a2100a60038029047639da014c0011bfe39cc24f8cdb00c200a433c82350b0a38f42d092ab0d8639348938ef3037a054c73c8e710446029418a829720fa36a40d48e50805300049018b61245a06f200ec3af15fd001606580bb019a10940024019801e2a5a008c86b0001003e000833300560114007801d0079003e014800f0066257c01980310022070c01484570032137428680590f01006601b8045008e006451e8b5508ea4adc3ae4033808a0ca4007803f040d00c601880331b360114194803f164900ce0228047065200fc5ac403180520ca40078986802300441d7889f0056003c48240118056227c007801112090076014802b008e0ca4007895712b2254c0f8894e80230074014802b008e003c01f897b1afa0042014c03100010076194800f008a081a00cc0330652003c10340178cb2196c04740038006176405080bd0686191c07b400f83b2358c0228449008a00041c2800f047e00ac93a82cd048219fc31e8019002e3dfc5b0401798d6084c77991270b6604f2007c385059a00041c083850552358c007801d227a05548398197031e49d4126868b014202149008075067a1d1409e80171c9d007600080df1ac601142249275070a007401583b318d642dc6a78049005235346f18e6100824bda014c3d70051012666f8cb3194e375463781a10ef500a666d8e750092379a00cc00100320e040928161028a211200ec00101d6026c8a1801d24ea01142248028809306844624031801e0b6c018815b0709011e93a8000808b030c000403f887e0ebc83d878110f900e67ef8000806300046f88030806f05140004031800249d42c38128800b3db4002402b84d20002014c3cb18d50026000887300020cdc00080290d0218fc0048481162a134c345928d02d61b8c4a040298002134c03140098002204c24191d700520cdc00086810d0a1a0c33480090dc6091c1268fc68053000400f90d90891007e19b8000801300040078e8902f1000e00181fe800b00e404b400381923cca000c005003e44e4004809f005602c432e8001006e000c13581f30bfa0b340148fe90a82022c01880a706960f7c0288759212e07da01bc15100090006002800101d20a940028d630003001400081ee800b) (q (ReplayFast.packedGroup 4 0x603184dd21c23c4c21a83c3000200d2007c4dd07860ebc789400d801200fa005c0430072000c006800b00620b9429a802b01de00fa005c0390006002c015803f08ae008a005c0090015003601d802b0017366c01f40098056000a002c04b0007013402d8005003a1124002801d00b60c9c01b864f0092010c002801d00a64a54004800300a2002c097880b00ae0154126803f1fb6115c00780310082003418383af1e16390c6f98e8d083a004a007c043000a007402992952371002e0088049001608ec002801d01e6010c001805300b60144018803b001a113400784251b590046024800b0476001400e80f300a64a5402d844d084e38a2006c4d509c2021c295400b8006331a004c005003a014c02d803d252a46e40214007807a10fc02240058006014c00284731bd2038c026843500b601447348067081e44d473e824d048e08ec71f8e01002a001c0f6928d00123ffc38f8e531c66067c7a3400980a2032c219800f027639ec7298dab09220862002c04d086a000c02980511cbe37a41e88e69079a4074218800f1cf614bc79c85090031000e026800500c6397c0288025001e394c0668053000a0eec1138007053e01947ed800900b2102c06580bb00b611cc09d8e691b5635ac0d482a110ea1cc415d800306a61104792854b0039) (ReplayFast.packedGroup 2 0x3e001401c80070002011c02e800300560ecc86b82eb02a5001e00181490002011c175831f04760182000c043000a002c000800d0072005c004800f000e3a6a004cd9b0089000600680390016005c00280090086000402280f10065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30733 : (runProg 6 (evenMask 217) (s30733,get4 s30733 0) p30733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h44 h50 h52 h64 h76 h84 h93 h100 h102 h107 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30733 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4081 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5306 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1946 u46 46),Z6422,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7527 u28 28) u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4535 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R Z5623 u32 32) u107 107),Z1118,Z1118⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨(R Z3120 u128 128),(R Z7767 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5780,Z1355,Z1355⟩,⟨Z2451,Z6866,Z2451,Z2451⟩,Z3470⟩,⟨⟨Z647,(R Z5052 u14 14),Z647,Z647⟩,⟨(R (R Z1655 u94 94) u128 128),Z5986,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2697,Z7149,Z2697,Z2697⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4203 u22 22) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),(R Z5460 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2007 71),Z6522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),(R Z7608 u44 44),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4575,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5647 u32 32),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2287 76),Z6772,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7825 u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4961 u14 14),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,(R Z5799 u107 107),Z1392,Z1392⟩,⟨Z2491,Z6889,Z2491,Z2491⟩,Z3547⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z6094 u52 52),Z1706,Z1706⟩,⟨Z2755,Z7220,Z2755,Z2755⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4335 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1009 84),Z5493,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z2048 36),(R Z6614 u44 44),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2957 121),Z7707,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4619 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),(R (R Z5722 u102 102) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2342 u125 125),Z6813,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3341⟩,⟨⟨(R u76 Z576 76),(R (R Z5004 u14 14) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5821,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z6927,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3649⟩,⟨⟨(R u71 Z751 71),(R (R Z5265 u22 22) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1770 36),(R Z6218 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2827,(R Z7283 u44 44),Z2827,Z2827⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4450 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u22 22),(R (R Z5605 u32 32) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u57 Z2102 57),(R (R Z6694 u44 44) u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),(R Z7745 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4699,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z5750 u102 102),Z1232,Z1232⟩,⟨Z2413,(R (R Z6846 u28 28) u52 52),Z2413,Z2413⟩,Z3390⟩,⟨⟨(R u76 Z593 76),(R (R Z5027 u14 14) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1588,Z5851,Z1588,Z1588⟩,⟨(R Z2637 u52 52),Z7048,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3710⟩,⟨⟨Z800,(R (R Z5283 u22 22) u107 107),Z800,Z800⟩,⟨Z1879,Z6346,Z1879,Z1879⟩,⟨Z2860,Z7437,Z2860,Z2860⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4093 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5310 u22 22),Z859,Z859⟩,⟨(R (R Z1950 u46 46) u54 54),Z6438,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2905,(R Z7568 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4547 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5628 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z6741,Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z7788,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4929 u14 14) u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5785,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,(R Z6876 u52 52),Z2463,Z2463⟩,Z3498⟩,⟨⟨Z687,(R Z5056 u14 14),Z687,Z687⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7155,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4218 u22 22) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z5471,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2016 71),(R Z6542 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z7615,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4587,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z5652 u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,Z6785,Z2310,Z2310⟩,⟨(R Z3263 u125 125),(R Z7830 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4965 u14 14),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1427,(R Z5808 u107 107),Z1427,Z1427⟩,⟨(R Z2501 u128 128),Z6893,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3568⟩,⟨⟨(R u7 Z722 7),(R (R Z5240 u22 22) u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u50 Z1718 50),Z6126,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨Z2764,(R Z7252 u28 28),Z2764,Z2764⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4356,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z5503,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6630,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7714 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4643,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),(R Z5727 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2377 126),Z6822,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3355⟩,⟨⟨(R u76 Z581 76),(R (R Z5009 u14 14) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5833,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2551 121),Z6976,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3658⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5269 u22 22),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1814 u100 100),Z6250,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2837,(R Z7322 u28 28),Z2837,Z2837⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4459 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R Z5609 u32 32),Z1056,Z1056⟩,⟨(R u121 Z2126 121),(R Z6710 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R (R Z7750 u28 28) u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4706,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),(R Z5758 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2426,(R Z6852 u44 44),Z2426,Z2426⟩,Z3422⟩,⟨⟨(R u76 Z597 76),(R Z5033 u14 14),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1592 93),Z5866,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2644,Z7099,Z2644,Z2644⟩,Z3718⟩,⟨⟨Z804,(R Z5288 u22 22),Z804,Z804⟩,⟨Z1908,Z6366,Z1908,Z1908⟩,⟨Z2865,(R (R Z7449 u28 28) u44 44),Z2865,Z2865⟩,(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4102 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R Z5433 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1986 7),(R Z6486 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2911,(R Z7590 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z285,(R Z4555 u107 107),Z285,Z285⟩,⟨(R u7 Z1132 7),(R Z5633 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z6746 u52 52),Z2207,Z2207⟩,⟨Z3231,Z7803,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4934 u14 14) u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R Z5789 u107 107),Z1374,Z1374⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6880 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3505⟩,⟨⟨(R Z701 u94 94),(R (R Z5213 u22 22) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),Z6018,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7165 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4239 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R Z5478 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2022 71),(R Z6558 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7647 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4602 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5713 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6791 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,(R Z7840 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z512,(R (R Z4983 u14 14) u32 32),Z512,Z512⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5812 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2506 u128 128),(R Z6897 u44 44),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3609⟩,⟨⟨(R u71 Z736 71),(R (R Z5245 u22 22) u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u50 Z1729 50),Z6142,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2770 u125 125),Z7265,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4431 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z5507,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2081 u100 100),(R Z6646 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3019 57),(R Z7736 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z334,Z4656,Z334,Z334⟩,⟨(R u84 Z1221 84),(R Z5731 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2390 126),Z6832,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3375⟩,⟨⟨(R u76 Z585 76),(R Z5014 u14 14),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5837,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R Z6996 u28 28),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3671⟩,⟨⟨Z788,(R Z5274 u22 22),Z788,Z788⟩,⟨(R u36 Z1819 36),Z6298,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2849,(R Z7354 u28 28),Z2849,Z2849⟩,Z3864⟩⟩,⟨⟨⟨Z141,(R Z4467 u32 32),Z141,Z141⟩,⟨(R u93 Z1067 93),(R Z5614 u32 32),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2145,Z6723,Z2145,Z2145⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7754 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4714,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5766,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2431,Z6858,Z2431,Z2431⟩,Z3428⟩,⟨⟨(R Z625 u29 29),(R Z5038 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1598,Z5871,Z1598,Z1598⟩,⟨Z2649,(R Z7129 u28 28),Z2649,Z2649⟩,Z3735⟩,⟨⟨(R u1 Z821 1),(R Z5293 u22 22),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1921 u102 102),(R Z6386 u44 44),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2872,Z7463,Z2872,Z2872⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z5438 u32 32),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z6506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,(R Z7594 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R Z295 u102 102),Z4563,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5643 u32 32),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6759,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7812 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4955 u14 14) u102 102),Z440,Z440⟩,⟨Z1381,(R Z5794 u107 107),Z1381,Z1381⟩,⟨Z2484,Z6885,Z2484,Z2484⟩,Z3521⟩,⟨⟨Z705,(R Z5218 u22 22),Z705,Z705⟩,⟨(R u65 Z1700 65),Z6038,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2745 u61 61),(R Z7170 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4251 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1005 84),Z5486,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u36 Z2041 36),(R Z6594 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2952 121),(R Z7685 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4607 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5717 u102 102) u107 107),Z1182,Z1182⟩,⟨Z2332,(R Z6804 u52 52),Z2332,Z2332⟩,⟨Z3328,Z7847,Z3328,Z3328⟩⟩,⟨⟨Z519,(R (R Z4989 u14 14) u32 32),Z519,Z519⟩,⟨(R u93 Z1484 93),(R Z5816 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 (R u50 Z2515 50) 57),Z6920,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3642⟩,⟨⟨(R u71 Z745 71),(R (R Z5260 u22 22) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6182,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z2813 126),Z7273,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4439 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1021 84),(R (R Z5600 u32 32) u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u57 Z2089 57),Z6670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z7741 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4667,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R Z5745 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2404,(R Z6841 u28 28),Z2404,Z2404⟩,Z3384⟩,⟨⟨(R u76 Z589 76),(R Z5020 u14 14),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1582 93),Z5846,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2613,Z7024,Z2613,Z2613⟩,Z3677⟩,⟨⟨(R u76 Z796 76),(R (R Z5278 u22 22) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6322,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2854,Z7415,Z2854,Z2854⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R Z4523 u102 102),Z194,Z194⟩,⟨Z1106,(R (R Z5618 u32 32) u107 107),Z1106,Z1106⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6727 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3105,(R Z7762 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z370 71),Z4727,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u26 Z1296 26),Z5771,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2443,Z6862,Z2443,Z2443⟩,Z3445⟩,⟨⟨Z632,(R Z5047 u14 14),Z632,Z632⟩,⟨Z1640,Z5962,Z1640,Z1640⟩,⟨Z2662,Z7140,Z2662,Z2662⟩,Z3753⟩,⟨⟨(R u65 Z840 65),(R Z5297 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z6406,Z1928,Z1928⟩,⟨Z2876,(R Z7470 u44 44),Z2876,Z2876⟩,(R (R Z4056 u14 14) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4083 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5307 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1947 u54 54),Z6426,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7548 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4539 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R Z5624 u32 32) u107 107),Z1121,Z1121⟩,⟨Z2183,(R Z6738 u28 28),Z2183,Z2183⟩,⟨Z3121,(R Z7774 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1358,Z5782,Z1358,Z1358⟩,⟨(R Z2452 u107 107),(R Z6867 u52 52),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3471⟩,⟨⟨Z679,(R Z5053 u14 14),Z679,Z679⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5990 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u84 Z2699 84),(R Z7150 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4211 u22 22) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R Z5461 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2010 71),(R Z6526 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2929 u128 128),Z7609,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4583,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5648 u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6774,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7827 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z473,(R Z4962 u14 14),Z473,Z473⟩,⟨Z1393,(R Z5800 u107 107),Z1393,Z1393⟩,⟨Z2493,Z6890,Z2493,Z2493⟩,Z3548⟩,⟨⟨(R u7 Z716 7),(R (R Z5237 u22 22) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨Z2757,Z7241,Z2757,Z2757⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4342,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),Z5499,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2054,Z6618,Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z7708 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4623,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5723 u102 102) u107 107),Z1210,Z1210⟩,⟨(R Z2344 u125 125),(R Z6814 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3351⟩,⟨⟨(R u76 Z577 76),(R (R Z5005 u14 14) u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5822,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6940,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨Z758,(R (R Z5266 u22 22) u102 102),Z758,Z758⟩,⟨(R u36 Z1773 36),Z6222,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2829,Z7286,Z2829,Z2829⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4451 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z5606 u32 32) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2115 121),(R Z6698 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R (R Z7746 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4702,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5752 u102 102),Z1235,Z1235⟩,⟨Z2415,(R Z6847 u28 28),Z2415,Z2415⟩,Z3413⟩,⟨⟨(R u76 Z594 76),(R (R Z5028 u14 14) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1589,Z5852,Z1589,Z1589⟩,⟨Z2639,Z7077,Z2639,Z2639⟩,Z3712⟩,⟨⟨(R u76 Z801 76),(R (R Z5284 u22 22) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1893,Z6350,Z1893,Z1893⟩,⟨Z2862,(R Z7445 u28 28),Z2862,Z2862⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4094 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5311 u22 22),Z864,Z864⟩,⟨Z1977,(R Z6442 u52 52),Z1977,Z1977⟩,⟨Z2907,(R Z7578 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z247,(R Z4548 u102 102),Z247,Z247⟩,⟨(R Z1127 u94 94),(R Z5629 u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,Z6743,Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z7790,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4930 u14 14) u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5786,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6877,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3500⟩,⟨⟨Z689,(R (R Z5209 u22 22) u32 32),Z689,Z689⟩,⟨(R u1 Z1666 1),Z6006,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,(R Z7156 u52 52),Z2719,Z2719⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4223 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R Z5473 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2018 71),(R Z6546 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z7623 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4591 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5709 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6786,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,(R Z7832 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z484,(R (R (R Z4980 u14 14) u32 32) u102 102),Z484,Z484⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5809 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2503 u128 128),Z6894,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3570⟩,⟨⟨(R u7 Z723 7),(R (R Z5242 u22 22) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1723 36),(R Z6130 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2766 u125 125),(R (R Z7253 u28 28) u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4363,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1014 84),Z5504,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6634,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7715,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4647,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R Z5728 u102 102),Z1217,Z1217⟩,⟨(R u126 Z2380 126),Z6824,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3357⟩,⟨⟨(R u76 Z582 76),(R (R Z5010 u14 14) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1553,Z5834,Z1553,Z1553⟩,⟨(R Z2556 u114 114),(R Z6982 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3661⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R Z5270 u22 22),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6258,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2839,Z7337,Z2839,Z2839⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4462 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5610 u32 32),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2128 121),Z6713,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),(R Z7751 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4707,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5759 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2427,(R Z6854 u52 52),Z2427,Z2427⟩,Z3424⟩,⟨⟨(R u76 Z598 76),(R Z5034 u14 14),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1594 93),Z5867,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2645,Z7102,Z2645,Z2645⟩,Z3719⟩,⟨⟨Z808,(R Z5289 u22 22),Z808,Z808⟩,⟨Z1914,Z6370,Z1914,Z1914⟩,⟨Z2866,(R (R Z7451 u28 28) u52 52),Z2866,Z2866⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4103 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5434 u32 32) u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1987 7),(R Z6494 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,(R Z7591 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z287,Z4559,Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5634 u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2208,(R Z6754 u28 28),Z2208,Z2208⟩,⟨(R (R Z3232 u61 61) u64 64),Z7805,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4935 u14 14) u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R Z5791 u107 107),Z1375,Z1375⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6881 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3506⟩,⟨⟨(R Z702 u94 94),(R Z5214 u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z6022 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7166,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨Z35,(R Z4243 u22 22),Z35,Z35⟩,⟨(R u84 Z1002 84),(R Z5479 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7648 u28 28) u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4603 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5714 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2321 u61 61),(R Z6796 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3325,(R Z7843 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4984 u14 14) u32 32),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1438 84),(R Z5813 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,Z3611⟩,⟨⟨(R u71 Z739 71),(R (R Z5246 u22 22) u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z6154 u44 44),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2771 u125 125),Z7267,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4432 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),Z5508,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6650,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),(R (R Z7737 u28 28) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4659,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5734 u102 102),Z1222,Z1222⟩,⟨(R u126 Z2393 126),Z6834,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3376⟩,⟨⟨(R u76 Z586 76),(R Z5016 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1579 u29 29),Z5843,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R Z6997 u28 28) u44 44),(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,Z3672⟩,⟨⟨(R u76 Z790 76),(R Z5275 u22 22),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1822 36),Z6306,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2850,Z7389,Z2850,Z2850⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4514 u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1072,(R Z5615 u32 32),Z1072,Z1072⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6724,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7759 u28 28) u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4715,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5767,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2435,(R Z6859 u44 44),Z2435,Z2435⟩,Z3430⟩,⟨⟨(R u93 Z628 93),(R Z5039 u14 14),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1604,Z5872,Z1604,Z1604⟩,⟨Z2658,(R Z7130 u28 28),Z2658,Z2658⟩,Z3737⟩,⟨⟨(R u1 Z823 1),(R Z5294 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u102 102),Z6390,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2873,(R Z7464 u44 44),Z2873,Z2873⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4117 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R Z5439 u32 32),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z6510,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,(R (R Z7595 u28 28) u52 52),Z2923,Z2923⟩⟩,⟨⟨(R Z296 u102 102),Z4564,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5644 u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,(R Z6760 u44 44),Z2280,Z2280⟩,⟨Z3255,(R (R Z7813 u44 44) u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u26 Z450 26),(R Z4956 u14 14),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1388,(R Z5795 u107 107),Z1388,Z1388⟩,⟨Z2485,Z6886,Z2485,Z2485⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R Z5219 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2746,Z7195,Z2746,Z2746⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4319 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),Z5489,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z2042 36),Z6602,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2953 121),(R Z7689 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4614 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R Z5718 u102 102) u107 107),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2334,(R Z6808 u28 28),Z2334,Z2334⟩,Z3335⟩,⟨⟨(R Z545 u107 107),(R (R Z4990 u14 14) u32 32),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1485 93),Z5818,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 (R u50 Z2516 50) 57),Z6924,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3644⟩,⟨⟨(R u71 Z746 71),(R (R Z5261 u22 22) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6190,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7274 u44 44),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4440 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1022 84),(R (R Z5601 u32 32) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2095 57),(R Z6674 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),(R Z7742 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4668,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R Z5746 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2406,(R Z6843 u28 28),Z2406,Z2406⟩,Z3385⟩,⟨⟨(R u76 Z590 76),(R (R Z5022 u14 14) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1583 93),Z5848,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2632,Z7026,Z2632,Z2632⟩,Z3696⟩,⟨⟨(R u76 Z797 76),(R (R Z5280 u22 22) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z6334 u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2855,Z7416,Z2855,Z2855⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4524 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5620 u32 32) u107 107),Z1108,Z1108⟩,⟨Z2164,(R Z6729 u52 52),Z2164,Z2164⟩,⟨Z3117,(R (R Z7763 u28 28) u44 44),Z3117,Z3117⟩⟩,⟨⟨Z386,Z4731,Z386,Z386⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5772,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2448 u107 107),Z6863,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3446⟩,⟨⟨(R u93 Z635 93),(R Z5048 u14 14),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1649,Z5970,Z1649,Z1649⟩,⟨Z2663,Z7145,Z2663,Z2663⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5303 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R Z6410 u28 28),Z1931,Z1931⟩,⟨Z2877,(R Z7472 u52 52),Z2877,Z2877⟩,(R (R Z4071 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4086 u14 14) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5308 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6430,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7549,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4543 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5625 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z6739,Z2185,Z2185⟩,⟨(R Z3123 u128 128),(R Z7780 u52 52),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4927 u14 14) u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,Z5783,Z1361,Z1361⟩,⟨(R Z2453 u107 107),Z6868,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3472⟩,⟨⟨Z680,(R Z5054 u14 14),Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),Z5994,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u84 Z2701 84),Z7153,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4213 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R Z5462 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2012 71),Z6530,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2930 u128 128),Z7613,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4584,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5649 u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,(R Z6775 u44 44),Z2295,Z2295⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7828 u44 44) u52 52),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4963 u14 14),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1425 84),(R Z5801 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2495,(R Z6891 u28 28),Z2495,Z2495⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1714 36),Z6102,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2758,(R Z7249 u28 28),Z2758,Z2758⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1011 84),Z5500,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2064,(R Z6622 u52 52),Z2064,Z2064⟩,⟨(R u121 Z2962 121),Z7709,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4631,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R (R Z5724 u102 102) u107 107),Z1212,Z1212⟩,⟨(R Z2345 u125 125),(R Z6816 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3352⟩,⟨⟨(R u76 Z578 76),(R (R Z5007 u14 14) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5830,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3653⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R Z5267 u22 22) u102 102),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1791,(R Z6226 u52 52),Z1791,Z1791⟩,⟨Z2830,(R (R Z7288 u44 44) u52 52),Z2830,Z2830⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4453 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),(R (R Z5607 u32 32) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),(R Z6702 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),(R Z7747 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4703,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5753 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2424,Z6848,Z2424,Z2424⟩,Z3415⟩,⟨⟨(R u76 Z595 76),(R Z5031 u14 14),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1590 93),Z5864,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2640,Z7090,Z2640,Z2640⟩,Z3713⟩,⟨⟨(R u76 Z802 76),(R Z5285 u22 22),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1894,Z6358,Z1894,Z1894⟩,⟨Z2863,(R Z7446 u28 28),Z2863,Z2863⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4095 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 (R u26 Z884 26) 50),(R Z5312 u22 22),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨(R u7 Z1981 7),Z6446,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,(R Z7588 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4551 u102 102),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1128 u94 94),(R Z5630 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2202,(R Z6744 u44 44),Z2202,Z2202⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7799 u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4932 u14 14) u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5787,Z1372,Z1372⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6878 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3501⟩,⟨⟨Z693,(R (R Z5211 u22 22) u102 102),Z693,Z693⟩,⟨(R u1 Z1672 1),Z6010,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2731,(R Z7163 u44 44),Z2731,Z2731⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4227 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R Z5474 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2019 71),(R Z6550 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7626,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4594 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5710 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6788,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z7834,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4981 u14 14) u32 32),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u84 Z1429 84),(R Z5810 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2504 u128 128),Z6895,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3572⟩,⟨⟨(R u7 Z725 7),(R (R Z5243 u22 22) u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6134,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨(R Z2767 u125 125),(R Z7254 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4368,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1015 84),Z5505,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6638 u44 44),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7723 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4654,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),(R Z5729 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2384 126),(R Z6829 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3372⟩,⟨⟨(R u76 Z583 76),(R (R Z5011 u14 14) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1571,Z5835,Z1571,Z1571⟩,⟨(R u50 Z2570 50),(R Z6993 u28 28),(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z3663⟩,⟨⟨(R u76 Z785 76),(R Z5272 u22 22),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6270,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2847,Z7338,Z2847,Z2847⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4463 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5612 u32 32),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2131 u107 107),Z6715,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3057 121),(R (R Z7752 u28 28) u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4711,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5760 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2429,Z6856,Z2429,Z2429⟩,Z3425⟩,⟨⟨Z599,(R Z5035 u14 14),Z599,Z599⟩,⟨(R u93 Z1595 93),Z5868,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2646,Z7120,Z2646,Z2646⟩,Z3722⟩,⟨⟨(R u1 Z814 1),(R Z5290 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u102 102),Z6374,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2868,(R Z7452 u28 28),Z2868,Z2868⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4107 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5435 u32 32),Z917,Z917⟩,⟨(R u7 Z1990 7),Z6498,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2916,(R Z7592 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z290,Z4561,Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5636 u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z6756,Z2209,Z2209⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7808 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4936 u14 14) u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5792 u107 107),Z1378,Z1378⟩,⟨Z2481,(R Z6883 u52 52),Z2481,Z2481⟩,Z3517⟩,⟨⟨(R Z703 u94 94),(R Z5215 u22 22),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z6026,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7167 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4246 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),(R Z5480 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2030,(R Z6566 u28 28),Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z7669 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4604 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5715 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2325,Z6798,Z2325,Z2325⟩,⟨Z3326,(R (R Z7844 u44 44) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4986 u14 14) u32 32),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5814 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6899 u52 52),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3613⟩,⟨⟨(R u71 Z740 71),(R (R Z5258 u22 22) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6174,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u126 Z2800 126),(R Z7268 u44 44),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4435 u32 32) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R (R Z5598 u32 32) u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2083,Z6662,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z7738 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4662,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R Z5735 u102 102),Z1223,Z1223⟩,⟨Z2401,(R Z6835 u44 44),Z2401,Z2401⟩,Z3380⟩,⟨⟨(R u76 Z587 76),(R Z5017 u14 14),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1580 93),Z5844,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7003,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3674⟩,⟨⟨(R u76 Z791 76),(R Z5276 u22 22),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1825 36),(R Z6310 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2852,Z7404,Z2852,Z2852⟩,Z3868⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4518 u102 102) u107 107),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1103,(R Z5616 u32 32),Z1103,Z1103⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6725,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7760 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4719,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),Z5769,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2437,Z6860,Z2437,Z2437⟩,Z3441⟩,⟨⟨Z629,(R Z5040 u14 14),Z629,Z629⟩,⟨Z1637,Z5954,Z1637,Z1637⟩,⟨Z2660,(R Z7132 u28 28),Z2660,Z2660⟩,Z3738⟩,⟨⟨(R u1 Z825 1),(R Z5295 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1923,(R Z6394 u52 52),Z1923,Z1923⟩,⟨Z2874,Z7465,Z2874,Z2874⟩,(R (R Z4053 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4119 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R Z5441 u32 32),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1996 7),Z6514,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2925 u128 128),(R Z7596 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z297 u102 102),Z4570,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1145 7),(R Z5645 u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2281 76),(R Z6762 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3256,(R Z7815 u52 52),Z3256,Z3256⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4957 u14 14) u107 107),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1389,(R Z5797 u107 107),Z1389,Z1389⟩,⟨Z2487,Z6887,Z2487,Z2487⟩,Z3545⟩,⟨⟨(R u7 Z710 7),(R Z5220 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z6086 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2748,(R Z7200 u52 52),Z2748,Z2748⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4330,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),Z5491,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2044,Z6606,Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R Z7692 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4615 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5720 u102 102) u107 107),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2336,Z6810,Z2336,Z2336⟩,Z3337⟩,⟨⟨(R u76 Z573 76),(R (R Z5002 u14 14) u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1487 93),Z5819,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2518 57),Z6925,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨(R u71 Z748 71),(R (R Z5263 u22 22) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z6194 u28 28),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2825,Z7275,Z2825,Z2825⟩,Z3835⟩⟩,⟨⟨⟨Z87,(R Z4443 u32 32),Z87,Z87⟩,⟨Z1023,(R (R Z5603 u32 32) u102 102),Z1023,Z1023⟩,⟨(R u57 Z2097 57),(R Z6682 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3031 57),(R Z7743 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4671,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R Z5747 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2407,(R (R Z6844 u28 28) u44 44),Z2407,Z2407⟩,Z3386⟩,⟨⟨(R u76 Z591 76),(R (R Z5024 u14 14) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1585,Z5849,Z1585,Z1585⟩,⟨(R Z2634 u52 52),Z7028,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3707⟩,⟨⟨Z798,(R (R Z5281 u22 22) u107 107),Z798,Z798⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6338,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2856,(R Z7434 u28 28),Z2856,Z2856⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4526 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5621 u32 32) u107 107),Z1109,Z1109⟩,⟨Z2171,Z6731,Z2171,Z2171⟩,⟨(R Z3118 u128 128),(R (R (R Z7764 u28 28) u44 44) u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z387,Z4732,Z387,Z387⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5773,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2449 u107 107),Z6864,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3449⟩,⟨⟨(R u93 Z641 93),(R Z5049 u14 14),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1653 u94 94),Z5974,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2664,Z7147,Z2664,Z2664⟩,Z3757⟩,⟨⟨(R u65 Z845 65),(R Z5304 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z6414,Z1937,Z1937⟩,⟨Z2878,(R Z7491 u28 28),Z2878,Z2878⟩,(R (R Z4077 u14 14) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4087 u14 14) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5309 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6434 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7557 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4545 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5627 u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,Z6740,Z2186,Z2186⟩,⟨(R u126 Z3204 126),(R Z7787 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5784,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z6874 u44 44),Z2454,Z2454⟩,Z3475⟩,⟨⟨Z682,(R Z5055 u14 14),Z682,Z682⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨(R u84 Z2710 84),(R Z7154 u44 44),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4215 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5470,Z969,Z969⟩,⟨(R u71 Z2013 71),(R Z6538 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z7614 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4585,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5650 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2306,(R Z6783 u28 28),Z2306,Z2306⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7829 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4964 u14 14),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R Z5807 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2498,Z6892,Z2498,Z2498⟩,Z3564⟩,⟨⟨(R u7 Z720 7),(R (R Z5239 u22 22) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u50 (R u36 Z1715 36) 50),Z6118,(R u50 (R u36 Z1715 36) 50),(R u50 (R u36 Z1715 36) 50)⟩,⟨Z2761,(R Z7250 u28 28),Z2761,Z2761⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1012 84),Z5501,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2076,Z6626,Z2076,Z2076⟩,⟨(R u121 Z2963 121),Z7713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4635,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1213 84),(R Z5725 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2346 u125 125),Z6821,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3353⟩,⟨⟨(R u76 Z579 76),(R (R Z5008 u14 14) u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5831,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2550 121),(R Z6972 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3656⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5268 u22 22) u107 107),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6242,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2836,Z7295,Z2836,Z2836⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4455 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5608 u32 32) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),Z6706,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z7749 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4704,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5757 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2425,Z6849,Z2425,Z2425⟩,Z3417⟩,⟨⟨(R u76 Z596 76),(R Z5032 u14 14),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1591 93),Z5865,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2642,(R Z7097 u28 28),Z2642,Z2642⟩,Z3716⟩,⟨⟨(R u76 Z803 76),(R Z5287 u22 22),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1897,(R Z6362 u28 28),Z1897,Z1897⟩,⟨Z2864,(R Z7448 u28 28),Z2864,Z2864⟩,(R Z3923 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z5432 u32 32) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1984 7),Z6482,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2910,(R Z7589 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R Z269 u14 14),(R Z4554 u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1129,(R Z5631 u32 32),Z1129,Z1129⟩,⟨Z2204,Z6745,Z2204,Z2204⟩,⟨Z3211,(R Z7801 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4933 u14 14) u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5788,Z1373,Z1373⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6879 u44 44) u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3503⟩,⟨⟨(R Z699 u94 94),(R Z5212 u22 22),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z6014 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z7164,Z2735,Z2735⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4235 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),(R Z5477 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2021 71),(R (R Z6554 u28 28) u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z7630 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4595 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5712 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6789 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3321,(R Z7835 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R (R Z4982 u14 14) u32 32) u107 107),Z493,Z493⟩,⟨(R u76 Z1430 76),(R Z5811 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2505 u128 128),Z6896,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3579⟩,⟨⟨(R u71 Z733 71),(R (R Z5244 u22 22) u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6138,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R Z2769 u125 125),(R (R Z7255 u28 28) u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4427 u32 32) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),Z5506,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2080 u102 102),Z6642,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3018,(R (R Z7728 u44 44) u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),Z4655,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),(R Z5730 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2386 126),Z6831,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3373⟩,⟨⟨(R u76 Z584 76),(R (R Z5012 u14 14) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1572,Z5836,Z1572,Z1572⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R Z6995 u28 28),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3670⟩,⟨⟨Z787,(R Z5273 u22 22),Z787,Z787⟩,⟨(R Z1817 u107 107),Z6294,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2848,Z7340,Z2848,Z2848⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4464 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5613 u32 32),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2136,(R Z6721 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R Z7753 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4713,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5764,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2430,Z6857,Z2430,Z2430⟩,Z3427⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5037 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1597,Z5869,Z1597,Z1597⟩,⟨Z2647,Z7123,Z2647,Z2647⟩,Z3733⟩,⟨⟨(R u1 Z817 1),(R Z5291 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u102 102),Z6382,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2869,Z7461,Z2869,Z2869⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4115 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5436 u32 32),Z935,Z935⟩,⟨(R u7 Z1992 7),Z6502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2917,(R (R Z7593 u28 28) u44 44),Z2917,Z2917⟩⟩,⟨⟨Z294,Z4562,Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5637 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),Z6757,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7810 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4953 u14 14) u32 32),Z436,Z436⟩,⟨Z1379,(R Z5793 u107 107),Z1379,Z1379⟩,⟨Z2482,Z6884,Z2482,Z2482⟩,Z3519⟩,⟨⟨(R Z704 u94 94),(R Z5217 u22 22),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),Z6030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7168 u44 44) u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4247 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5484,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z2035 36),Z6570,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2951 121),Z7679,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4605 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5716 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2330,(R Z6802 u44 44),Z2330,Z2330⟩,⟨Z3327,(R Z7845 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4987 u14 14) u32 32),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5815 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6900,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3620⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5259 u22 22) u102 102) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6178,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u126 Z2807 126),(R Z7270 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4436 u32 32) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1020 84),(R (R (R Z5599 u32 32) u102 102) u107 107),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u57 Z2086 57),(R Z6666 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R (R Z7739 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R Z5736 u102 102),Z1224,Z1224⟩,⟨Z2402,(R Z6840 u28 28),Z2402,Z2402⟩,Z3382⟩,⟨⟨(R u76 Z588 76),(R Z5018 u14 14),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1581 93),Z5845,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z7022,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R u76 Z795 76),(R (R Z5277 u22 22) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1831 36),Z6318,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2853,(R Z7413 u28 28),Z2853,Z2853⟩,Z3875⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4519 u102 102) u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1105,(R (R Z5617 u32 32) u107 107),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z6726,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7761 u28 28) u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4723,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),Z5770,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2441,(R Z6861 u52 52),Z2441,Z2441⟩,Z3443⟩,⟨⟨(R u93 Z631 93),(R Z5041 u14 14),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1638,Z5958,Z1638,Z1638⟩,⟨Z2661,(R (R Z7133 u28 28) u44 44),Z2661,Z2661⟩,Z3739⟩,⟨⟨(R u1 Z827 1),(R Z5296 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1925,Z6398,Z1925,Z1925⟩,⟨Z2875,(R Z7466 u52 52),Z2875,Z2875⟩,(R (R Z4055 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4195 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z5442 u32 32),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z6518 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u128 128),Z7607,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z298 u102 102),Z4571,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5646 u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2284 76),Z6771,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3257,(R Z7823 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z467 76),(R Z4959 u14 14),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1391,(R Z5798 u107 107),Z1391,Z1391⟩,⟨Z2489,Z6888,Z2489,Z2489⟩,Z3546⟩,⟨⟨(R u7 Z713 7),(R Z5221 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6090,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2749,(R Z7217 u28 28),Z2749,Z2749⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5492,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z2047 36),Z6610,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2956 121),(R (R Z7693 u28 28) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4618 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5721 u102 102) u107 107),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2339,Z6811,Z2339,Z2339⟩,Z3339⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5003 u14 14) u102 102) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1490 93),Z5820,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2525 57),Z6926,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3647⟩,⟨⟨(R u71 Z749 71),(R (R Z5264 u22 22) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨Z2826,(R Z7276 u52 52),Z2826,Z2826⟩,Z3837⟩⟩,⟨⟨⟨Z88,(R Z4449 u32 32),Z88,Z88⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5604 u32 32) u102 102),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2100 57),(R Z6690 u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3032 57),(R (R Z7744 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4695,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5748 u102 102),Z1228,Z1228⟩,⟨Z2409,(R Z6845 u28 28),Z2409,Z2409⟩,Z3388⟩,⟨⟨(R u76 Z592 76),(R (R Z5026 u14 14) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1586,Z5850,Z1586,Z1586⟩,⟨(R Z2635 u52 52),Z7045,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3708⟩,⟨⟨Z799,(R (R Z5282 u22 22) u107 107),Z799,Z799⟩,⟨Z1871,(R Z6342 u52 52),Z1871,Z1871⟩,⟨Z2859,Z7436,Z2859,Z2859⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4527 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R Z5622 u32 32) u107 107),Z1112,Z1112⟩,⟨Z2177,Z6733,Z2177,Z2177⟩,⟨(R Z3119 u128 128),(R (R Z7765 u28 28) u44 44),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4922 u14 14) u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5779,Z1341,Z1341⟩,⟨(R Z2450 u107 107),(R Z6865 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3469⟩,⟨⟨(R u93 Z644 93),(R Z5050 u14 14),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5978,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2665,(R Z7148 u44 44),Z2665,Z2665⟩,Z3758⟩,⟨⟨(R u65 Z847 65),(R Z5305 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6418,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R Z7526 u28 28),Z2888,Z2888⟩,(R (R Z4079 u14 14) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30733 ok30733)
