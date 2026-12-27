import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s13052 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8191327237512327004198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1107989974220161190) (lf 62129454063665) (lf 8265105215404137693238)) (node (lf 1433739) (lf 14295802051) (lf 3490133) (lf 136347495825484)) (node (lf 119307280507017) (lf 12544308436063486623812) (lf 85772107743256) (lf 7010510420318724866056)) (node (lf 401447) (lf 193520556818520) (lf 864793387331960876) (lf 7010456384819777716246))) (node (node (node (lf 4630618117) (lf 7969930285327948841008) (lf 4630618117) (lf 4630618117)) (lf 991297) (lf 8121147479) (lf 1116998268757803072)) (node (lf 1812111379) (lf 44535120453641) (lf 3506545) (lf 136347495776346)) (node (lf 2080595991) (lf 135804250415303) (lf 9150449835259330035736) (lf 7231916385199915925512)) (node (lf 102266058326154) (lf 1908933) (lf 1117015860944044076) (lf 7674755344256643710998))) (node (node (node (lf 1122313) (lf 7969930297422576746566) (lf 1122313) (lf 1122313)) (lf 4362575917) (lf 16712007896) (lf 126450682921032)) (node (lf 99516339626131) (lf 99739700883462732043010058) (lf 10201686040) (lf 6493884492663606050824)) (node (lf 15101075615) (lf 66526426882073) (lf 116558433779736) (lf 7969876220142187741192)) (node (lf 16040452263) (lf 131407143526599) (lf 12080218164) (lf 8560081973902582349860))) (node (node (lf 1663115) (lf 860289795624386718) (lf 3227925) (lf 15033172040)) (node (lf 6715326495144419672198) (lf 62128917192777) (lf 105562445267008) (lf 7969669054559328321544)) (node (lf 12013887651) (lf 136904298930389) (lf 864776894657429532) (lf 7231799293808627335180)) (node (lf 12282388627) (lf 8121098345) (lf 136351522422836) (lf 8191147093527231856678)))) (node (node (node (node (lf 1597573) (lf 7969786166841337839658) (lf 1597573) (lf 1597573)) (lf 4362526773) (lf 974931) (lf 9150620988537844842550)) (node (lf 783713206245867654) (lf 98531217785703672605851654) (lf 3375457) (lf 9150548947436481200212)) (node (lf 14563877001) (lf 117112149942421) (lf 98966247473176) (lf 7674593206973476683784)) (node (lf 303113) (lf 15101272273) (lf 1116998268757737516) (lf 6494001593950499291158))) (node (node (node (lf 10000375941) (lf 8560289146082511536176) (lf 10000375941) (lf 10000375941)) (lf 34638576050203) (lf 16712130791) (lf 9150539929242110165056)) (node (lf 12013707411) (lf 48933703852101) (lf 3449251) (lf 1117019159479009382)) (node (lf 6375596055) (lf 9076770979996205891734) (lf 963853888912949272) (lf 7969786148149640167432)) (node (lf 26941055082509) (lf 127558517031076) (lf 7896026217641687826484) (lf 8191210137324945391642))) (node (node (node (lf 684626317392527492) (lf 8191327260602071187536) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094009373) (lf 208915397509180) (lf 963886874261880904)) (node (lf 117110136316053) (lf 44535388921925) (lf 9328721964) (lf 7674476113383164837896)) (node (lf 12953264273) (lf 66526426865737) (lf 117657945423896) (lf 7969885227341442498568)) (node (lf 7583703085) (lf 9076870068535266394310) (lf 116560312827956) (lf 7969885242734605287460))) (node (node (lf 81000834017446539126980612) (lf 4765294659) (lf 3375405) (lf 136347495776328)) (node (lf 1253401) (lf 1728595) (lf 9329000520) (lf 6272631650169745866760)) (node (lf 12148056197) (lf 1117015867454570708) (lf 98966515908636) (lf 7969732107153134878732)) (node (lf 12148162708) (lf 16644907238) (lf 100060658991158) (lf 8560145025396877279270)))) (node (node (node (node (lf 1597579) (lf 7969849220534656024624) (lf 1597579) (lf 1597579)) (lf 8120705079) (lf 1859795) (lf 12214730806)) (node (lf 1187981) (lf 126458200121478) (lf 3514795) (lf 1117009263874359380)) (node (lf 711654513434574986) (lf 972894631594852500) (lf 819738702581776408) (lf 8781397851398063046664)) (node (lf 860169) (lf 1859779) (lf 136347495497772) (lf 7969849206241004863510))) (node (node (node (lf 13221798021) (lf 7969885257028256448574) (lf 13221798021) (lf 13221798021)) (lf 104466155389082) (lf 16577781943) (lf 117660629778496)) (node (lf 14161207443) (lf 48933166948361) (lf 3391869) (lf 16643981424)) (node (lf 1826975) (lf 48934106603593) (lf 1116976278525247512) (lf 7231979435594699227144)) (node (lf 11879702699) (lf 61029808136231) (lf 9150422829054728552500) (lf 7453232293481722200100))) (node (node (node (lf 1138699) (lf 8781695132953935151192) (lf 1138699) (lf 1138699)) (lf 106115691405471) (lf 3260681) (lf 1008923970718318664)) (node (lf 6641530511650192507012) (lf 1495239061920104516) (lf 1116992772475125814) (lf 6051198663690790535176)) (node (lf 1008911880251736208) (lf 53332287234073) (lf 9150593950447406153752) (lf 7969903241739952013320)) (node (lf 11879694480) (lf 9076870068535266164902) (lf 123157382692916) (lf 8781623046772594769956))) (node (node (lf 85771571798154) (lf 14161584323) (lf 3178821) (lf 16643981384)) (node (lf 1677893641) (lf 14430150867) (lf 126453166194790) (lf 7453223270889304653832)) (node (lf 127005875364007) (lf 1117015867454554264) (lf 9150422815860589019164) (lf 7969759128750899150860)) (node (lf 4228309031) (lf 1958118) (lf 100063074910262) (lf 7453376409769309945894)))) (node (node (node (node (lf 7158066364012550996100) (lf 7969876242132420296752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8120705077) (lf 991349) (lf 12483117114)) (node (lf 14026940553) (lf 57729259987013) (lf 3285391) (lf 126458199326806)) (node (lf 1279055281468424212) (lf 103367511432038939215151174) (lf 102264782405656) (lf 7674611221371986198536)) (node (lf 90067113590792198824411146) (lf 15638225093) (lf 1008922871206674476) (lf 7453367393773962166294))) (node (node (node (lf 1122439) (lf 7969930296323065118788) (lf 1122439) (lf 1122439)) (lf 4094124085) (lf 13872496543863466164312) (lf 9150620994035402981440)) (node (lf 46732801155093) (lf 57729796874249) (lf 3506557) (lf 936845487771353136)) (node (lf 14966579351) (lf 66526963769431) (lf 7896161310237346398232) (lf 8560145008904202862600)) (node (lf 11745452199) (lf 131407277777095) (lf 105565196386356) (lf 8781397866791225835556))) (node (node (lf 614411) (lf 864796144299327662) (lf 3162383) (lf 7114276936)) (node (lf 7822230220957885309060) (lf 1712209) (lf 102263910383674) (lf 6493929528659879837704)) (node (lf 15235063971) (lf 136903762043093) (lf 10201415704) (lf 8560262102494514708488)) (node (lf 12148170915) (lf 7584161895) (lf 1116991671688314932) (lf 7010555472807673069606))) (node (node (lf 1187975) (lf 15235342531) (lf 3457357) (lf 1117015860944044108)) (node (lf 84122774184073) (lf 14430134419) (lf 136348770959466) (lf 8560027915313891016712)) (node (lf 1035927981531652230) (lf 15034212510) (lf 116558702215196) (lf 6493992585651732906004)) (node (lf 105015642841255) (lf 16040902830) (lf 12214435894) (lf 8560199068592405823526))))) (node (node (node (node (node (lf 1138821) (lf 8560262118987189125158) (lf 1138821) (lf 1138821)) (lf 1107989974220161174) (lf 1657386792662138960) (lf 117659958689846)) (node (lf 1302663) (lf 14295801989) (lf 3359063) (lf 16643981388)) (node (lf 10268876937) (lf 12544308436063486623764) (lf 819738698689380376) (lf 7231871349203642138632)) (node (lf 319497) (lf 193520556818512) (lf 102261695397932) (lf 8191048005539336503318))) (node (node (node (lf 10000343173) (lf 8560226095687728234544) (lf 10000343173) (lf 10000343173)) (lf 8120705049) (lf 8121147447) (lf 12885491776)) (node (lf 1812127763) (lf 57730333745223) (lf 3252619) (lf 16643981402)) (node (lf 4228112411) (lf 118211661586583) (lf 105563317338136) (lf 7305703361494888349704)) (node (lf 26941055131685) (lf 1908901) (lf 136347495825452) (lf 7969930271034297679894))) (node (node (node (lf 4899151881) (lf 8560226107782356140102) (lf 4899151881) (lf 4899151881)) (lf 4362575901) (lf 1007723) (lf 7114162248)) (node (lf 117110136283283) (lf 13624688778) (lf 864776899690758172) (lf 7010393326728413020168)) (node (lf 12953297049) (lf 53332287332425) (lf 8265105198911463276568) (lf 8560172030501967134728)) (node (lf 16040583343) (lf 127008828350631) (lf 7896161325630509187124) (lf 7969849213937586257956))) (node (node (lf 42333143932933) (lf 1581121) (lf 3277083) (lf 126451354222664)) (node (lf 7895918115861830975622) (lf 1835217) (lf 1116998270033264704) (lf 7010456377123196321800)) (node (lf 15235113123) (lf 123709622493337) (lf 85769020866588) (lf 7453160222693544607756)) (node (lf 1482805) (lf 7584161865) (lf 864791191529979958) (lf 8560081975002093977638)))) (node (node (node (node (lf 1204359) (lf 8560262121186212380714) (lf 1204359) (lf 1204359)) (lf 450613) (lf 2023651) (lf 126456051843126)) (node (lf 1140957193) (lf 127008023044291) (lf 3408225) (lf 1008922871877861460)) (node (lf 972861642219094152) (lf 119311307415701) (lf 819738699897421848) (lf 7969741112153366380552)) (node (lf 860197) (lf 123709958062288) (lf 12885426220) (lf 7969741119849947774998))) (node (node (node (lf 11074117765) (lf 8781695110963702595632) (lf 11074117765) (lf 11074117765)) (lf 105015911276715) (lf 16712130775) (lf 116561118134336)) (node (lf 14161191059) (lf 57729796874309) (lf 3506553) (lf 136354877866086)) (node (lf 6375858207) (lf 9076798001593970114710) (lf 1008889885857742872) (lf 8191147077034557440008)) (node (lf 11068316686594672508964) (lf 61029942616135) (lf 8486322028001467220020) (lf 6272640672762163413028))) (node (node (node (lf 79174032212100) (lf 8560262142076933308496) (lf 79174032212100) (lf 79174032212100)) (lf 35738356244535) (lf 3195139) (lf 1008922871206674504)) (node (lf 99516339626117) (lf 44535388921869) (lf 1116991672963498036) (lf 8559919828922833928200)) (node (lf 15101075609) (lf 48933972287513) (lf 10201284632) (lf 8560181037701221892104)) (node (lf 7583834161) (lf 9076870068535266394278) (lf 117659824472116) (lf 7969903257133114802212))) (node (node (lf 81000834017453136398098442) (lf 5033746499) (lf 3457325) (lf 868424)) (node (lf 1677910037) (lf 5839167571) (lf 9329049672) (lf 6493992579054663139336)) (node (lf 98967120789636) (lf 1008925627905638552) (lf 100066027552796) (lf 7674593209172499939340)) (node (lf 99517749035156) (lf 61030076604459) (lf 963870381587365942) (lf 7305793449980110340134)))) (node (node (node (node (lf 1335443) (lf 8560145030894435418160) (lf 1335443) (lf 1335443)) (lf 450585) (lf 1859763) (lf 136351656640566)) (node (lf 11879456909) (lf 1035945575395639430) (lf 3359079) (lf 136353669906516)) (node (lf 837756402579759242) (lf 117112082825364) (lf 9150404799263056248856) (lf 6494019600652427411464)) (node (lf 58827831877675) (lf 1859747) (lf 589868) (lf 8191210135125922136086))) (node (node (node (lf 73735) (lf 7674737355146901635140) (lf 73735) (lf 73735)) (lf 102816283967642) (lf 16577650871) (lf 12885639232)) (node (lf 1220629) (lf 57729259970569) (lf 3416479) (lf 891789699885613068)) (node (lf 10671579287) (lf 66526426882133) (lf 10201137176) (lf 7305766411889671651336)) (node (lf 11879702695) (lf 108203214782563847118798918) (lf 102266661453876) (lf 7674593222366639472676))) (node (node (lf 106507) (lf 106115691372719) (lf 3178765) (lf 117654858416200)) (node (lf 7822122132367603810436) (lf 5436465227) (lf 12214951990) (lf 6493920521460625080328)) (node (lf 11208532131) (lf 66526963769369) (lf 123155503644696) (lf 8560199052099731406856)) (node (lf 12886352016) (lf 9076870067985174806694) (lf 1035926877858742324) (lf 8560289139485441769508))) (node (node (lf 85771370446980) (lf 15235326147) (lf 3162439) (lf 1117009263874179148)) (node (lf 5972893717) (lf 14295916739) (lf 1117019160754192486) (lf 7674584199774221926408)) (node (lf 819750800901554310) (lf 1826911) (lf 85769021095964) (lf 7969786150348663422988)) (node (lf 4228309015) (lf 16040902830) (lf 1116992771199664182) (lf 7674737338654227218470)))) (node (node (node (node (lf 872488965) (lf 7674737344151785357360) (lf 872488965) (lf 872488965)) (lf 434201) (lf 958549) (lf 136351925076026)) (node (lf 1450129) (lf 40136939708425) (lf 3375473) (lf 1117010363385987158)) (node (lf 10537361557) (lf 119311441748167) (lf 864774696171208728) (lf 7969759126551875895304)) (node (lf 837765199679471754) (lf 15638225061) (lf 1117009263874179116) (lf 7674728322658879438870))) (node (node (node (lf 1237127) (lf 8560226106682844512324) (lf 1237127) (lf 1237127)) (lf 4094124077) (lf 16712122600) (lf 1116998268758130752)) (node (lf 46732801187861) (lf 57730333745161) (lf 3383707) (lf 6051162634893771505672)) (node (lf 14966841503) (lf 53332287348761) (lf 8265096191712208519192) (lf 7305793433487435923464)) (node (lf 12819226795) (lf 135805324288199) (lf 963869282075738164) (lf 7969759141945038684196))) (node (node (lf 1155211) (lf 864796144299327646) (lf 3211535) (lf 737352)) (node (lf 47832447000599) (lf 53331750395977) (lf 1116994971498381370) (lf 7010438362724686807048)) (node (lf 11476983971) (lf 119311441764505) (lf 1116976278525575192) (lf 8781623031379431981064)) (node (lf 12148170899) (lf 8121032807) (lf 12080463924) (lf 7453277330577507614758))) (node (node (lf 1302673) (lf 8338874188302428700867) (lf 3391829) (lf 126450951569484)) (node (lf 119307280507029) (lf 963886882651390098) (lf 1138794) (lf 8781388844198808289288)) (node (lf 8486322024707295297670) (lf 123160269340830) (lf 9150548916650155622428) (lf 7674593213570546450452)) (node (lf 105015642841239) (lf 62129856913489) (lf 7896161326730020814902) (lf 8781559997477323096102))))) (node (node (node (node (node (lf 1204357) (lf 8560289140584953397286) (lf 1204357) (lf 1204357)) (lf 1107986125593821334) (lf 1657386792662138928) (lf 12214550582)) (node (lf 1433735) (lf 116561454579844) (lf 3424599) (lf 8265105231896812109908)) (node (lf 14563877013) (lf 119311307530437) (lf 1116976278525018136) (lf 7305658325498614562824)) (node (lf 860199) (lf 193520556769360) (lf 1116994970222805036) (lf 6125057705276382412822))) (node (node (node (lf 11074084997) (lf 8560262124484747264048) (lf 11074084997) (lf 11074084997)) (lf 991257) (lf 7986798679) (lf 7896161332227578953792)) (node (lf 10134659219) (lf 48933166964745) (lf 3408249) (lf 1117015860944126048)) (node (lf 6375596059) (lf 9076798002144061571270) (lf 83567984574488) (lf 7453277314084833198088)) (node (lf 26941055131661) (lf 15637979301) (lf 819754093328646196) (lf 8560262110191096102934))) (node (node (node (lf 79791760533807327459983364) (lf 8560262136579375169606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094074925) (lf 1007707) (lf 136347495530568)) (node (lf 99516339658901) (lf 1663114) (lf 85771235688476) (lf 7231754255613330292744)) (node (lf 12953297041) (lf 66526963769429) (lf 963853890255241240) (lf 7453376393276635529224)) (node (lf 1450033) (lf 135805726941383) (lf 8265096207105371308084) (lf 8560145024297365651492))) (node (node (lf 42334217805837) (lf 12953575601) (lf 3440925) (lf 1117019159478976584)) (node (lf 7896026202252887867526) (lf 1712272) (lf 9328754760) (lf 7305604282303086018568)) (node (lf 1351717) (lf 136903762026649) (lf 1116978477548273692) (lf 7674521151578461880332)) (node (lf 99517816152213) (lf 8121032777) (lf 9150449851752004452406) (lf 8781442903887011250214)))) (node (node (node (node (lf 1204363) (lf 7231979457584931782704) (lf 1204363) (lf 1204363)) (lf 8120623157) (lf 2023635) (lf 100063075188790)) (node (lf 3288473613) (lf 117661100425350) (lf 3440993) (lf 9150593983432754987092)) (node (lf 50031738724379) (lf 118761551708356) (lf 819738700165857304) (lf 8191102041038283653128)) (node (lf 401417) (lf 7181492323) (lf 116553870278700) (lf 8560036930209727168534))) (node (node (node (lf 11074183301) (lf 7305793463174249873470) (lf 11074183301) (lf 11074183301)) (lf 104466155454634) (lf 16712130743) (lf 963875879414054976)) (node (lf 10403111059) (lf 44535120437257) (lf 3187075) (lf 136347495825514)) (node (lf 1302679) (lf 1777753) (lf 83569997840408) (lf 8560081958509419560968)) (node (lf 11068316686594672459788) (lf 61029942616103) (lf 100067638165556) (lf 6494001601647080685604))) (node (node (node (lf 83572078723204) (lf 8781623070961850581072) (lf 83572078723204) (lf 83572078723204)) (lf 106115691405495) (lf 3482023) (lf 116555346772040)) (node (lf 117110136348821) (lf 42336231399437) (lf 12080734260) (lf 8781280757807751200776)) (node (lf 15101075601) (lf 66526426865689) (lf 1008889886529028120) (lf 8781541966586139164680)) (node (lf 105564995960976) (lf 8781695141208057757862) (lf 1116991671688183860) (lf 7969930278730879074340))) (node (node (lf 702640716170477700) (lf 13356277955) (lf 3277113) (lf 136347495825480)) (node (lf 1677910025) (lf 6107603027) (lf 136348770959432) (lf 7231862342004387381256)) (node (lf 6912663591) (lf 1117012018962530456) (lf 7084387479601361141788) (lf 7969741114352389636108)) (node (lf 12148048020) (lf 13355992209000575549482) (lf 1008906378532159542) (lf 7674728331454972461094)))) (node (node (node (node (lf 1597587) (lf 7305793455477668479024) (lf 1597587) (lf 1597587)) (lf 991287) (lf 1728691) (lf 102261695512634)) (node (lf 1187977) (lf 44535120453701) (lf 3457383) (lf 1008923971389489238)) (node (lf 837755303000948874) (lf 118761551593620) (lf 100065759117336) (lf 7010528434717234380808)) (node (lf 58827831894059) (lf 15504007363) (lf 136347495530540) (lf 8560145016600784257046))) (node (node (node (lf 188423) (lf 7969885260326791331908) (lf 188423) (lf 188423)) (lf 855786745484361882) (lf 1117028512710705334) (lf 9150593972437638709312)) (node (lf 29139004497941) (lf 57730333810761) (lf 3441021) (lf 999883787524096026)) (node (lf 12819095707) (lf 48934106603545) (lf 1008889885857775640) (lf 7453340364479616499720)) (node (lf 12819243183) (lf 108203214755541699262988326) (lf 7822284277342989189172) (lf 8191102056431446442020))) (node (node (lf 221195) (lf 106115691372703) (lf 3195149) (lf 1117010363385823304)) (node (lf 7822230220957885309074) (lf 5436465223) (lf 864793392365174842) (lf 7969660047360073564168)) (node (lf 11476967587) (lf 66526426767385) (lf 83570400772120) (lf 7969930263337716285448)) (node (lf 12282405043) (lf 1908841) (lf 9150620987438333214772) (lf 6494019617145101828134))) (node (node (lf 81605370723245044590002182) (lf 13624729795) (lf 3408201) (lf 1117010363385823308)) (node (lf 5972893705) (lf 14295916691) (lf 15436177510) (lf 7969732104954111623176)) (node (lf 1035923583015338118) (lf 53332690034775) (lf 1116978477548503068) (lf 8781623033578455236620)) (node (lf 3691307031) (lf 1958062) (lf 12214403126) (lf 7969885243834116915238)))) (node (node (node (node (lf 1409392645) (lf 7969885249331675054128) (lf 1409392645) (lf 1409392645)) (lf 991285) (lf 958517) (lf 954868679756546112)) (node (lf 1712273) (lf 48933703852103) (lf 3457393) (lf 14362165334)) (node (lf 10537312397) (lf 119311441748119) (lf 8265006119719660945432) (lf 8560054936911655288840)) (node (lf 95668988559498) (lf 1859749) (lf 1117010363385823276) (lf 7674737329858134196246))) (node (node (node (lf 1368199) (lf 8560262135479863541828) (lf 1368199) (lf 1368199)) (lf 4094124061) (lf 16712122584) (lf 12885819456)) (node (lf 83417800140907063963435012) (lf 99135754527527676485877828) (lf 136348770959367) (lf 6124949611188743929864)) (node (lf 12953313437) (lf 66526426882121) (lf 954846691000483864) (lf 7453367386077380771848)) (node (lf 16040452267) (lf 135805324288167) (lf 1116991671688036404) (lf 7969786163542802956324))) (node (node (lf 1269899) (lf 864796144299262110) (lf 3260687) (lf 123152416637000)) (node (lf 118209782161559) (lf 62127843418185) (lf 105562445021248) (lf 7231799291609604079624)) (node (lf 12013854883) (lf 136904298930391) (lf 136349643374616) (lf 8560289124092278980616)) (node (lf 12550856883) (lf 7047274569) (lf 1116991671688364084) (lf 7674638259462424887334))) (node (node (lf 1433745) (lf 46734412161093) (lf 3424597) (lf 136347495776332)) (node (lf 10268893321) (lf 1744981) (lf 16644137080) (lf 6272640657369000624136)) (node (lf 319525) (lf 14967029918) (lf 1116991671687872556) (lf 7010555462912068419604)) (node (lf 105015642742935) (lf 62129856913457) (lf 8265096208204882935862) (lf 7969930279830390702118))))) (node (node (node (node (node (lf 1335429) (lf 8781695105466144456742) (lf 1335429) (lf 1335429)) (lf 1107989974220062870) (lf 1657386792259289136) (lf 123157516910646)) (node (lf 1433759) (lf 56630687899719) (lf 3473751) (lf 963886875604074580)) (node (lf 119307280490633) (lf 119311307530389) (lf 7896017195049270280216) (lf 7453232278088559411208)) (node (lf 401445) (lf 15101321433) (lf 12482723884) (lf 7010501420816051503126))) (node (node (node (lf 13221568645) (lf 8781623053369664536624) (lf 13221568645) (lf 13221568645)) (lf 11511308769138041061400) (lf 7986667575) (lf 8265096213702441074752)) (node (lf 10403094675) (lf 57729259986953) (lf 3424633) (lf 136354475212896)) (node (lf 4228112407) (lf 9076798002144061571222) (lf 954846689523990552) (lf 7674638242969750470664)) (node (lf 24741897609229) (lf 1613989) (lf 7822239241346715402292) (lf 7674593216869081333786))) (node (node (node (lf 684626317392527492) (lf 8560262138778398425162) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094074909) (lf 1007675) (lf 622664)) (node (lf 99516071190661) (lf 13624688778) (lf 105562444922924) (lf 7453115184498247565320)) (node (lf 15101075613) (lf 53332287332377) (lf 9150548914451132366872) (lf 7674737322161552801800)) (node (lf 4362477613) (lf 135805189808295) (lf 9150539922645040398388) (lf 7674737337554715590692))) (node (node (lf 80999653353768227677749252) (lf 12953567408) (lf 3195179) (lf 15435874376)) (node (lf 7896026205551422750854) (lf 15034097808) (lf 9328869448) (lf 6125057697579801018376)) (node (lf 12148056227) (lf 136904298930329) (lf 9150395794262824747036) (lf 6272586616372495335436)) (node (lf 12148162724) (lf 16712016103) (lf 105565330604086) (lf 7969849215037097885734)))) (node (node (node (node (lf 1335435) (lf 7674701315354766327856) (lf 1335435) (lf 1335435)) (lf 532535) (lf 2023603) (lf 12214681654)) (node (lf 5435957261) (lf 126457193447558) (lf 3490145) (lf 9150621005030519259220)) (node (lf 85232590831888008332066826) (lf 118761551708308) (lf 819738702179123224) (lf 8560036922513145774088)) (node (lf 860209) (lf 1892579) (lf 123151745351724) (lf 8560081966206000955414))) (node (node (node (lf 13221666949) (lf 7969876249829001691198) (lf 13221666949) (lf 13221666949)) (lf 104466155454618) (lf 16577781975) (lf 9150548936441364922432)) (node (lf 12013723795) (lf 57730333745221) (lf 3219847) (lf 16643981418)) (node (lf 1564831) (lf 53332287348821) (lf 83570400493592) (lf 8781442887394336833544)) (node (lf 7449600047) (lf 57731273252903) (lf 837768492777685044) (lf 7010510435711887654948))) (node (node (node (lf 83572548509830) (lf 8560289163674697580624) (lf 83572548509830) (lf 83572548509830)) (lf 106115691405487) (lf 3514795) (lf 1117009263874179144)) (node (lf 117110136283269) (lf 44535388872717) (lf 1035927979182309430) (lf 5534689829625983565832)) (node (lf 1008893188419813520) (lf 66526963769417) (lf 1008889886931681304) (lf 7674755336560062316552)) (node (lf 12886352046) (lf 9076843046387410583718) (lf 12080332852) (lf 8560262117887677497380))) (node (node (lf 79174300680324) (lf 13624713411) (lf 3350935) (lf 917576)) (node (lf 5972893719) (lf 6107619411) (lf 1138760) (lf 7305649318299359805448)) (node (lf 127005875298467) (lf 1117015867454570648) (lf 837755299711893532) (lf 7453250294686092181516)) (node (lf 1499191) (lf 62129856929895) (lf 100062672257078) (lf 7969876236634862157862)))) (node (node (node (node (lf 1597603) (lf 7674728336952530599984) (lf 1597603) (lf 1597603)) (lf 532533) (lf 135255098540210) (lf 1116994970222919738)) (node (lf 11879456905) (lf 48933166964805) (lf 3359083) (lf 9150593984532266614870)) (node (lf 15944730714125) (lf 1761367) (lf 9150422813661565763608) (lf 7305676339897124077576)) (node (lf 58827831861283) (lf 15504007331) (lf 622636) (lf 7305793441184017317910))) (node (node (node (lf 581639) (lf 8560181070686570725444) (lf 581639) (lf 581639)) (lf 4362575931) (lf 2039929) (lf 123158187999296)) (node (lf 46731190542357) (lf 48933703852041) (lf 3473789) (lf 936845487368699952)) (node (lf 12819095703) (lf 53332287348809) (lf 83570400526360) (lf 7969849198544423469064)) (node (lf 16040468655) (lf 128108608643239) (lf 9150449850652492824628) (lf 8560036937906308562980))) (node (node (lf 352267) (lf 7084410014100092207262) (lf 3244301) (lf 14362001480)) (node (lf 7822230220957683957892) (lf 5302214727) (lf 102263910105146) (lf 6124994647185017716744)) (node (lf 12013838499) (lf 123709622509781) (lf 1116976278525526040) (lf 8560226073697495678984)) (node (lf 12550840499) (lf 62129454243913) (lf 126455917625396) (lf 8560054953404329705510))) (node (node (lf 1187979) (lf 14161600707) (lf 3342667) (lf 123152416637004)) (node (lf 10268893333) (lf 14430134467) (lf 9329049706) (lf 8191093033839028895752)) (node (lf 1035927981061849222) (lf 15034212566) (lf 9150539909450900865052) (lf 7969669061156398088212)) (node (lf 34638307581975) (lf 16040902830) (lf 100062672289846) (lf 8560181054193896308774)))) (node (node (node (node (lf 2483134469) (lf 8560181059691454447664) (lf 2483134469) (lf 2483134469)) (lf 532505) (lf 8121147495) (lf 963875879145504832)) (node (lf 14027202705) (lf 57729796874311) (lf 3482023) (lf 136353804124246)) (node (lf 86321998758028) (lf 122610110881991) (lf 864774698855563288) (lf 7010555456314998652936)) (node (lf 102266259726474) (lf 15235326117) (lf 136347495645228) (lf 7969885235038023893014))) (node (node (node (lf 1630343) (lf 8781560015069509140550) (lf 1630343) (lf 1630343)) (lf 4362575925) (lf 136905708339416) (lf 136352327729216)) (node (lf 99516071190675) (lf 58829979623499) (lf 83572212432920) (lf 6272523563778688778248)) (node (lf 12953313433) (lf 48934106505241) (lf 9150539907251877609496) (lf 7674728314962298044424)) (node (lf 12819226791) (lf 128108608413863) (lf 12080185396) (lf 8191147092427720228900))) (node (node (lf 1400971) (lf 864796144030826654) (lf 3326223) (lf 1117015860944044104)) (node (lf 118209782145171) (lf 62128917192781) (lf 105562445135936) (lf 7453160220494521352200)) (node (lf 15235080355) (lf 136903762043033) (lf 837755296490553372) (lf 8781695088973470040072)) (node (lf 12282388643) (lf 66528037642313) (lf 12080513076) (lf 7969786164642314584102))) (node (node (lf 1302667) (lf 11953832472922519257092) (lf 3473749) (lf 868428)) (node (lf 14563877015) (lf 48933972254741) (lf 6715317487938654404632) (lf 6494001586253917896712)) (node (lf 2617548809) (lf 1585320401457315920) (lf 12080021548) (lf 7969885233938512265236)) (node (lf 855784546461073558) (lf 62129856716849) (lf 116560447045686) (lf 8560226090190170095654))))))
set_option maxRecDepth 524288 in
private def p13052 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf42096c88d10890426084877681ef04b407b46d5876e1b5244dc1b302f122660a98176912f104c1e74891882a0812439c1d7045d035e01680d68d9f109421086aa81e703cc3674667854220da238c4710ccd21ae218838f07910f661f083d90cc90fb643583ec808b21ac3ab80450eb121ae439886a8087010c2ae4397872e0062447c23304c11dde04a804e8dab102c208815f036605d2224c6d501da1dda1c2c449070920de41b82ad0566210a41bc833057220da1e8c29f07a10a8e15182af0e7521164228835057620da422c2b105662112446c29b054e0a9441e4873854a0a84153884a8e9f1d2c14b8742859b1d3c16686c890d721ac15b82b9108921ae42082bb10850f4614c873e810b1044205832880f3021403c81d0879b0f4420583cc90d30de41954867885610ea40ec42d0875122601e8489031a06243d64489807a00e437f81870dcd120e175831906fe120c244481982be05ca068c0a9000e076406840f781ee038a40ac0b10646039a281c03d02ea003c04444ff8a06019427f47e585e21ebe21984168f530d9421e479387d61f923c5c1f30f5d1d96040807f00ee09840e882668ec31e2c3b282c90ec11e2e16582cd0f350d761ae84b089a701fc03b814e89970bb418144b5896a003403f803b01ce132c1af84fc899701fc00680e7096a12c427e44b5842a134a104c2090995113e227830287830f0425a448189020c023c1c09b036607420b1c1b30f0105860b08163082d1e060a981748e5b04bc04445b3836205540cd4587802a12e417a80d2897712ec39681830fc512ee0c78181031a1c3a224c48f089112e61ca84b78862105a0e9c07d07e9073e0e9807d039d12ce2d982450b0d03660f9878a81ab103c0f4400581b2001406a44ab814e044213ac27510c91136255844d080d12062408448896310ac21e44af83ae08ca23ec4330405117e21980dd04050f0623e830282570e4c1e04083810610e2094c1d70459049e0aa819c824b016c22f412382460484092412382461e0409487a88247049c091812b0f05049609281230f2512a6254881d05622052254c29b054a20621e0c391003109e61e083c5082d09de13c8277082d09ce1398284894704bc12e449f83aa079a09cc13900751186001885a88af06dc0e8425184a2022205ec0d301b202a40f3406780ce02f42308456893309b414243f783860fda248c013000a02bc446428984d20a22139c27304e2105a103c449091e0dfa0ffc0e308660802034c1ff081e081a029c05300d10fb61ea886a808b0adc434403380660112087c44307d9015602a810e851300dc144406780a6019a160c059058101ae029806a8607106c181430188360c02242c4a9090911862518460891f124424744818922120224ac49f092911e624f8478892f12ec24b44938976124a236c49908d9112625c8448895712dc2244477807a12ba239c42b0955068602f887280e7016c039406f80b601ba0b9c03d02e505ee01e817a82ef00f40bb4175807a05d20bcc03d02f1066e02f819a833b017c0ce419f80be067a070c05f034100ee01d80e081cf00ec073404f8072013a036c05b00d901c602d807081cb00ec07240e38076038a088c05d0221045602e8114852300fc148428f84ea0a3207ec12d007603dc4474049807604b407e80488017002c00a828e852700fc149446f813a0b9222ec18103061c92229c46f08ed012e012804a80eb117403a406988a601a2024c0e1000a012213fc27f08e50e1e1c38328895b017c0d88088858b018416244a7807a06cc044447187de19aa13fc4ad08e209fa22fc0910111112e22f80748003000403a88910895114e229807488b7116c03a4199807a129a02bc0570331119e02d809308cd12be0d981728107112425284b30961011e03d8083008d113e2278480894f06cc253447b896611ea08ec0910239012604a8048809b00940264455895e115225ac4b50891119e015806c88b312bc233445388b212b422940238046219a44ac02510b5011e01180469127008c026488d83d205aa08ec05b023a2232231c49908c52246257845a82270174089488f814a0382024c0fd00912236014806c911701f41304889807a06fc253c15302e5127601e81bf02a605d2226c44d0939096e0da809b03a1025e04b81d084b3096c043825887bf0d3c17083df094d12ae1ac843c82bf05740af8416889f113c255488781ba081208cc10d02312216062848a863310941438318891707540f4438388920e0c24584b0910710b421e415782ae0062440c42b06be10f243fc0c510fb075c0f4448b8966122a43dc1d710f303240f4446588ca11f6254847c90ef10a421d487581360732241c4bb090521ce0dd819a894f10e41bf84a709521232438c41b06620bac180486f800a0054142486d845e08cc02f815503760672026c03900990b1e0308275058d21ae4358755053e1d22435c8690eae0a8c3a34869856a0a743a5486780720254081804882b3075c0f3415782ae056420b4865807e0a3a146c03f0519218e05582fa90c310a421f485f820a0dc242ec0a501a5012e01c80970095216e01c804a90b306dc1fb42c380c20b0a42bc2f705f210540f3885582d2059c00c446b889211ac24f84b690a710542068133026a080a17ac2f305ea006221cc419087119e616e82e10cf1) (ReplayFast.packedGroup 6 0xfe4007817b07560eb2114c05f00ba1c5c11486e487570ebc1d544fb84621d9212bc08100fe1d9412b44f1881e225a230c07708c1133e21d84f2875702041fc8081001e05ec030870700be07dc38883ab09e106e627d84b50102003c0bd805f07f206e40fb83af09e907de37e83eb0e2106e6040800f02f6018439a86df0e0e06e40fb84ce895f017c02e84ae83531afc37481a90e251b36366872f03521bea114c2290e650eb63a683ad0e091d1602f871700c21d143a683eb09f2227c278455382960da2290c5210aa507e61e9858d03f2105a0aec1bf111205cc0ae81e68b1b06fc40c40b18402081409b80b10fca038a0d5c23b035512b637982a50f8d11f60ec81e688b7163400c439787ae0e5a22cc459031e062c0c287ac88b311640be81870fc511663e081810f6d115604e838a837306e43f883ab0ff506e61d783ad107d00ce00d803282b707c43c2413382b606e40b94047814a011c01d40ad815a04ca229c1d5005a07a2225c0a501c9093e12784ad02510e5645581e68583078400c80bf03d109be1ca828b079d01ae0ea877308f90166066848a80af00c4137403784d60b5c01b80590242112c22d845308b211541608057021a01aa461c15f02ed11d623d847490130a6c41d444f889e10e207bc0a501ed161e216821882af005c2c34025804a055a3ddc02f10de034a3cdc0e708cb076c0f4436386c60c3a08cc2ed016e0c0c23281188d9f021c1fa4299825a1d0414c87588b1b077c2c6462f8c5e18a2325c64b0c7d09ee17b827a893710cc24d441f8d9e107a0bfc7cf0eb205fc401449782d2125a317c621066218ba3b9c153097118b6110862c8357064c0d5461d8c3a0ccc1a4861e8ee3111c22186188ed30a04179831285f310bc17c426f80c209ba370c6e110121dcc0d387bc8dc31b840d181a90ee11b863b481a50f75073603b808103990f361e6879b051d11263cd88cc82ab06c40cd41338266038a078c15501c103ae22480f101d61b82453c1831005229609980ad007509be1378018903708744534817847608e42bf45d98bb215f23d7c3130f2f10540f4468d840a080409b80e28b8318dc2c685c08b8f10742e3447d81ba12e423e8651837e05d2325c61b0496184a31bc1d50f5d07fe0ff80688bcb1c9c40b829b10350a6614c8748892f21540f085e4821f125c087454384da078219cc3390a8502c610280b1082d17662d881930bb1179606081e88b1b10cc17c45518b1e0d142c641e183b2076c00c41df83be07822a5c5910b420d0c2cd431d863a105a0f0c1e1003107060e0817486a7152c29383530c95152e1a683450a550d1e1a385510c6e1a322a4c651043a085c31f451984961462290c54b06ea152221ac435082d144e290820f043e144a290c5e504261482111c6dd042a179c11185148dbb18fc1078612897712ec0c8818f030a1bfa34cc42d0d311ade05480ab082d1a660f082008d0f0f8c3104663842e086c2914651914a17821edc3d90cc60f6c336425185b609422dec6b70899107e20f86988a7f0f8c2de420d841a1942128c27d068620e2127c24f04a10d2e3cb8686866b14fc36e834b066a1952460c8c106920d3429648c18c9a0d5429e453986920d5429c461d8c3a0cf431247978f2e1514198852c8f3710bc1e5479786960cd432946878d0e14f419f864c8a7f1a2429f833f0c9d1b7629883310a8d0c963cd86dd05421e5a09cc32902720c92443c07d00f6097a3e8c40f08791f2e3dd87cb07d61f421d9c26d05250e5e1f783b284330d9c21e4211885e105c1ca8396841b084410682190bcd08fe11f88c28ca319442f044b98866221a1bcc2f709710bee00b82fa864f0de419348b78382206231bc3510c9d170617b88548943123c1bf449b85ee105a249c0b309150b462e885c10b9e16fc2e4834305a1123e24784a088ff124c24d4479842e18da180c38f07510b4617688b704fa0b6c18082d108f211fa45bc2bf0bb512de1c784b68b6f22dc2db82410af90d1e1a385508d0b0d141a4834d0a550d1e1a3834b0cbd199e17082450b15194610588c08aa3154429883430a7d1206175848087db194433383ed11911946342865111951a16342868d067a192a328c33306921942466c28d0799232e32f83310d2d232634483370c9d231e0718068918b173c1ba85ca918716e4120857e8463017402f823086730d4c19c834f0a51150e2a1834106aa19422a1c52b067a150a08fc05d00b6047a350c44508861a82460c2170bc922fe1ea88768b170724226423f847e09142c5438585be0e12430c3e710c122f61c788649177108c30748b98c0e0dd430148b7847e09142c440938052024c036422f846608bc0dd819c842308442dc40838832020a45ac42f082d22ce2158416916302dc28448af885a0802456c431040910fe1af842b087d120620d8480805700ac03948ab881e10ea454c1dd049a08ba214c42907a51a76210869c914f089428448a5844216e2088c203026602b408848a3813a0b9a44fc3e7071e227a450c3e710ed227e21483c88a0302ec05c850087db0ce41a7864885f30be420b404587da011244ec0a5040912b6256826687670a1c1d9488d8842172a422c343065e194a2e3c4190836171a3bbc3370d0d199e1a18345065e1952108c2110b590b6616c8666823308f408c43d1854e)) (q (ReplayFast.packedGroup 6 0x986367826089731adc06943e185e60c321c3c3e107ca19ba077c40b082610441c380a501c6021c09b80ee896b0c8c102408d81ee02321c9c1d305cd037e06f838681df0e4c0ba80ee8937118c1c8837a82c7058c1334237848e02ec1e041dd846e077411e82490b01004600480108487033c24d41dd848608da088c1dd049a044445440398372024406f80388937030c00c4303886206d40db8302892f077c20b448f85ee08421abc0a701a504be097888b029d0cd61ab833482c305840704489842a08942854321842617ca167c2f104210b36064848a803f007c07682c986420b3416482cf0d8d11d63ac80ed0f4911ae0668796810b02440f54039807202120ddc0390375027601c809c85af00e416b42118072084202bc03900ad095e01c8256825700e4095424f8072093a160c039058111a601c849686f700e41bd41e1807207820efc03903bd004601c8010824b00e40924463807221521a8c03910ad022601c8088803300e400c42f580720bd21a6c1d5063902de1a680b685f7089428d401380260bea18bc31706a10fee05280e286430c843624397874610ea1a2c29b0fd9056e1c6839680f30d140ad8786807b060c3934039807a00e403c84bb07460fec0c18488880306342004461831a1f7218ac0cd0629100e06687ae8803060438443fb807212240be83ef83021baa1e7c1f303e21e3208bc1170fd10c4e1f7840284d308ec11e8564837706ec43c81db082a09a406481ed062600c43b480188117022c3ab880910850b663eb81830e3909fe0e1826680c7104c2078415079e22dc03141bb8192122c43d876482f706ec0bd408b85b2022c3a5426983b221e2125c3fb0802209a04ac8c50ba1009e013809510b500861678021052a09a413f824a88bf214c255445580fe12bc12e408588660ca4042841508a9116e0e381cb0b45115624d845a811b10c4033c1d504050076046801d00cd007e3b0801f0ec60b3c3d0413182620e2a184c30910c5107e21687a887fb111c30d434986ea195a1a2c1f50f150cee1a483450b1d045e0fa8794814321341fe882080cf028408b80668673027c1734317862e0ce432f833b0a610d4619c85470caa0d4434b43cb881e104c1e542bd866221c423a82bc8347111422385ae832b025444a40b5832a068c2bc80b50b91082610a85e6837f09ac0df8208866b0bc4186419b883610742da417b881e10540cd40f9815e08c204ec09d04ad022e14f817a8067022c019404781f2011a137c42f04dd055e21b841e802300440ab402580720092199c3330669114e1c888bc837b106420e85cc824f06f40934209881a224209dc13b04120a9414e82970e7d04ee09d845305620aa43a3445390660adc39d413b827620d2202c1bf02f10fe606d87a28783106c1e043af86c20c3a05bc41b016d04ee09d8840875b0f9c40e434188aa0b941c5433d8d561ac41f786ae835b0924032846b03590cce199833d0a710cce1998341069a1922199c527066614a21d5c329014a04e2056c1dd049a02b44544387840608140df815e87031f440f3437b83aa17021aac405091e0e021a9c24d03ba117a181c0ef0795065e0cb830284830cdc1ba8206846f09042b082370abd0906120823b0ad90d1e124823d0b0900fe01f854286431cfc165873c803f1d843cc401b8036007c01086ec863b09dc1464091800e004c0694071812201c20a8c07700fe05420cbc185032d0c0e0cb818302fa1be216bc12b07510b561d4841303d50afe229849e854f075425c428983aa099c3c18200816f02dc1e0426b881a1054101425f810e05d209dc209055a1d22056c42d103a220c457820304ce1b5418e80ac81eb064c40540f382760dea077c4130816080202ac3ef071a0152075c0eb01de03d4079425783861cb20d8c1b103a1057e0af817484970b5414a8288846b0f0c1e38416833705840cd423380f60b9a118c13701cd08a61c3832a841308243a082a11071082614a829b0ea907361a383530d0a0d541a7853a8373079c245802d01a506ae190831b082d06a628a85190a45068e0ca8540832f065c3db81910dcd065e0c4818b0e1d04d611981350459065628088b10ad105ee15082950e8504861b3835f06ed047e17888b48147033408f40018002028c1f084ea80bb0174263410f85d60ccc181405d8986138426f84dd09aa016e0c9806100b6017c02e80650ede1d9c15f810d09b1028e1f2800080eb038c101400189fa000400888bf10c9018e2078413079101560d58193021e11a2028c3d5054e20da000c19100020f5440e84fc80030f54000805500c6003c118847700a1018e3b281cc80ab015412b846101020fe41d581b90e89015602a83d508c2017c02e806302f622ac11a40638102018c02ac3d508c2017c02e876500aa08ca000c08100fe017c02e83d50002223c207843b09f9018e03f825e80ab0eac20784ce80a3020403f805f00ba13c44474037835200dc35d81a30d8100de0d281a70dd50006030805b00a2017c02e84fb08c20eb425e84d109f2138c10484b509b608a412586e30e2a1b0c39a871f0db606540c98197011a0b5c1358121014600dc03a8001057e118c0318054841313ec271820909a105ee27184d10102003c279817b075e136c104c4af04110ebe114824b075e1c021d6c46107aa21dc27a83ab8102) (ReplayFast.packedGroup 6 0x7a41c4816906061eec06980150526014432c85730c9a14b408c8614829f143c00f85f68263018c0bb8196820713cc2a983a30876103c08281e881eb09343b882490d3a020a078c1e5095100ce0cc888904cd008601983ff0041029e1488298805f0a14171826d0089008601984c7004210dc199838706da00bc053849f06260c040bb817e814f0e9c05340eb87d62142053c169004210dc0198333070e0db401780a7091220f43ac82ad08de212a055c83d0eb20ab4171884a814f00bc010843700660db41998387091607540698015015612dc1f8829310a20a640fb40718fde0a6c3fa402f804210dc1f4838f00660db40dc807103da02f404e8009005e04c427f848880e300cc01084c70606038421b83e9071e0db419981b900aa0e940b480f104ce01c444481c3058a0c94075843707d20db425c83bb014e1222036c07d00d903c60108169074a00cc263830301c210dc1f4838f06da0ccc0dc805508ce034404f809b08ae0b1419280f1077612e4075c0eb03060854261876c81e304ec244406d810e053a019c03300da040c0f6406d832a00ce036803303da00841c38437029604141f6875903121f3a036c06d09f6099a036c03303ce05ec010843702960fb40f681050292104c207841502b2127c2c683e90eca095c27c81f8806700841c3843700660e8c0a583ed0eb201b43c188a680db06344124033804210dc2a9402182c200cc0f381ed0826008405e802f0751008601981ed03ce104c0ac849f02c2008422180c707521d9401f810302b207b40a5810507da0b8c02285750cda193c32f8645068e106c1c2403382c20084019836d066601540b4830307fe03c403680eb08ea07940698015015603d4437815d05260a641ec866c82bb05341c784b702ba099c44481c3089105763c181d1036e112207ac33306da228c1468191008a1c6c2c881930c2d01b6298855b0a0a145c1f180f480ab11ac0ea84468067052c0ca802106d20fb40b4816704c6058407481e3029201b402a84bb02ba22640e081ef044e0cf4451829108da1dd43ad804508a200ca0aec15d04cd08ae046848a82bb0da40ae8431069a19c44358393008901560a4836902d2059c0b281c504ca1e0c0e881b1025202040db82c106720e441158291008a19b4332859100aa185a115c3cd05b1074e218822b069a07440e9886a89ff228c1c5c28d027505860b0838b09eb008c0f6438b832a058601083e90746079c0ac8415081e027427a836d02c213fc098c38b02620df227fc1ed017a00a4017833306da13fc280c09b029e021c0e844f580420fa41d1809d03ce103c20a81ed02b2031c27a814b07da13ec1d0807302c213fe37085910b361684128859489f70e8c24f84f5029600840f381d9081e10540ac847707da0fa41c781610292115c1e984f9851e1f2c0c484d089eb0e8c279c10503d913460d7817d09c102760f3840f082a07b41c78107017a000c004828d013e099c04e81f889530eec18e41078296228a053c18d09510086083802110ee207421d840f03ce226427984bb103a10ec20781e703d200b406980a710ee005444c83f1020e21b42d982c305b30b6426844f3820e008421d840f03d20414220405782ce015a268c4d1030a06ba278c19103061fdc15087fe85b306440c182d9100e0fac3fc44eb8306201a083c3ff032a041a010c3a307ce0fc401044e3831a06240c187ac8043079c0ec849f02ee0e04207841503da0564082811d06d602f40b08389001200bc14982c309be00840be81ae834f05f437e81a70d79008637786fb0d761b9c37986ed07620082270c6f10df60fac37444dd8dde1bcc14a86ec84c3137438441c38386098226fc18903061ee43d583eb0f610d2632d83490cc1137638182950e09117622e84db8e5e0fac38944d983060d161a282ad05421faa1a2c3450fe511c63ea87930fb50c9638d875b07d61d420fbc4710cdd06be0fb870681171c440d7870080a3014404540ed81da0c94156829b0f391356017803103d9041e1c0810703d904be097826689a31d4c38e83eb0ebd133e096874e813f027c172404385c619e4021875487ff224c02681ec81430284428882507fe212a250c1bb03d2224c1d2846985c60a4409d40d1833211dc0f380d103d906e624581b908621ada07cc0f903d1101e2508406888f079c0f4802d10b90f0e1e18204884b0bac11e8618880706ec34886a1078108f6223823d07810d5e1ab86530c9a0cbc32e435786ae2114198869486af1ddc345434f8cd20f8c3564313899e07b215ec2dd04fa0af2184c28b06e204e2051c40301460a040654303898e075c0ac887d045e05a41ab427185c20c4a115c1b3060507ee138830882f708ac0bd40f983f603e2120c445048106e60ea81b8849f12bc127433b8676152a0adc42502b5032e23480ca8677154419d834f0b31133e01780bc88d7112c23280e4849311ac124823b0add11ae2c1823d0ac511561c7811e819b0334235830e86c710bc209836303c1108e25781d710fa030c1674409810211521b1c28b07a5092e064879706c502de0418409084614542ff80b70ad5028612580a0898f059c04240b981721452259c8170965032e0f381ed01960782104c2210411130e27f850c810b076404243d185020764121405180a20f4439d82ab0e8d12f60f0824303d1))) (q (q (ReplayFast.packedGroup 6 0xe201fc4d5007d042e0c9810a84a303f4232803a81d7211c075880a83a70c2c3dd41b383662062078c70f059203c2017c3a9060200ba0b0c0450932010e021816105760abc15a873e825b0a6409682a3099d03c607885e8834b059c1c780cd85f2123c00c404d8e4e1b240d287188087058402182b105521d5a021c743056e20ea017c4110826102c1c881eb10ca0eaa010c043005e00840f681430099010e0178021018a224a017c021028e00840a1802f01460daa017c02f08820e8c1c0402f80860e9c0218021019a21bc0a1833303a6127c072814709aa00bc24482e304a1074e1d0804384c2127c0218021062a050c199814705c6058433883870eb206340c188251006074c05842618086008418a81430666051c23582e302c21224128c2510a61010e0108143008607be1d1849e8087093401082270196098418a814707da0024235813b051e051c0a2806f03de007c11280430d01094632a85f304a20fe2130c021028e0b8a0b0c16104c20aac156875884c31d54159884a84a319b432282df0cbd05ce0368172845714bc29282df0a5500c616a80cf05ad008601081bb07fe00c20f7c377007a1484424403d807a153c16e853480e70b7c2f64031804201cc24f81e703da089c1e880308387137c0f7822a806301cc24f803104c2099c0ac802103ce1054186836103da0b140e1825083df061c0f74261806201cc24f8159029a074401081e7082a0c340f68361058a06dc128c1bb023a09441c481d901c211ac0a7c14f09be1342128c02100e6079c20a840f093e06ec127c0d10b1a099a126c489049a14c2115c4db0e49023e2ab801f0cf901ce1d3802100621ebc0618073061a0bcc047822708c5023e186840d051209541be834080e701cc010822b074600c43d7830706c204740f2803302ce023c1ce8434849b1224190408f849a00840dd846b071e093c04783f5036e09fa047c3cd011d093e01081bb08d601441478279047909360ce80e100fa021c127423d85b2053e0a782150426155a115c3a3004200c43d7830706c2079403984b701620a440dcc3f100a2058e0fb83db01df13ac3af40b1893a058a039c3890063008401881e703da127c0ac876507a200c40f3841500420c3401881e7004207640f680cf093e05640dd836f11460e54070807307ce0a440bb80550b261404271803680ab015426c817d09b9023e16c80538c86007c2964031847a0084047805307d202c401883b302ce0a0417184bd008a016a058c1bb0372033c0f2816701620f8411540b181de0c3420682f5016202043c0408f847a014c010843d081e220c22084a10376023a11ec3a700a600840dd836f0522228c1d1881d00a2023a115c4bd044f12bc3b2408f8a66084c2fa4053874e014c01081b9019e07940b3838f011e0c3420682f5063a02041fa83c8811f014c0478167004206e406781e510c206ec4518227095204ec18b80d8844f0e3c1df83bd0276105c17a805b895e016a047c0210116023c018816703f30a0425e408f8042022c02981b9019e059c17a830c811701dc04081d080a700840dd88a106dd00d602a818109b21c8c2f282950e41006e03c817d03121c2435e86d701161c1c16482d30036023c01a805280f301e40a781ef89be138201ec2db05c214da00ec01d030200f200ec77b0ed61f7400e87a6838312fc11284ec83731e5c18841af8e0a0a5c381419383261c2415887ec83270adc154870282ff1d740c1880482f710a40fc847704cd058641e883905721d020aec6f50f9a0a843e4413189e20614382829f0e11042e085870a8233060c0be86f480b713a427284d70992131402d84e682171fbc15687fc820706040c1845c81f306bc0c6847081eb03d4384829d0e0903d615282b70fe503c60b6864081b303640c081830e510366385818d0fbd01c6038870a816f02dc0fa81f10f2102de06c87e6814f1c2c3fa82a10ff902760ca84f48043008427a8195004101561a282608043008408180a7069603c41c080b700aa040c078838107d2127c01080a7062607b404e80bd00120e2c08340f18042029c1a581030746110405b8055888201542ab85450a7a0bac2108215089e124c28740ab860602ac35740b7870e0d3a02ac05508e902ae1248771016d029e010811902960d5c053849f03ce07b40ac841303b2031c3b280ab026200fc1d440ab80420564124849f03da02cc1ea877101061a6c34882eb0805020e45d8082814f0464081802101e2029c09f80f903ca0b8c083804501ea0ecc05541078bde085433440f5871e011418e83c7078a02ac136844881570d5c05583870cfa1a4412886a4814f03c40108357020603d417180a70766011433540f5891602cc01081d501e2040c1ab843105c612dc18e82e908be011443685730c9a08f430a40f1820604641f480f5027e03c407cc79b021503c608c83e9020600841ab80f1016603e40a483a504ce027c0d8813b025215cc32984250c9903e6081811907d20e94010810702ba03e4085415d81e204ec33540f587aa00841ab848b03aa12dc174845f10da09243b8822b091602cc1e080f50d210466081802108820e0443083a5029611a433540a7814e19aa081c02102060dac02a8119093e0c4c0f680bd001200a41c482c3029e084c2ac411982060db41b5832d00420e8c21d8877081e) (ReplayFast.packedGroup 6 0xe6c1d283e90c6e070409d83bf096900260058147044e002c06583910012005401083510146005c43f81d7091e105c215803e802f089c00580cb0722002400b802106a200e4440842b10ce0f9c20b88c305c6006c133813d028a09440d0806f003a07b41d2802d07ee09d4014401d844e002c06580090072006c0a2806f002e099c0d08021110204f412882e310ce0f9c1a8842b11860e4420b81e507420fdc00e8035058e00a60148032803b07dc2c984e30d99006e01c802110ce006c1d181ec803700e4113800b0196005c0aa802110ce0f54258832d07ce0d4421588c30722105c44081e510b204f4128811d04ca046c1d0801d063e0b1c017812305c6010c00d804d05c20112021c043003701e426f81a70035010e2a6801f0ced00760e282e306560dcc02a81f7003a1982017c2e3008a010c017404d8aaa084c3064039844e002c065800900420d440518143007200fe1b8824d07d20b8c0b04039802a10bc18440338cfe007c2ac402d881e1054434401d86aa19ba005c01d005a099c0a58021001610cc0ea82bf0916127c019820502a619441c7811f097100ce010814b093e07542238335073e1f92016c021001610cc1328288801700e400e802106ba089c01f8267029a002c0f4803304ae05a41b183e90975002e00e814b029a089c01c802103ca00b40198167034a01343dd82e5005a002a026c1f9066900fe00e814b044e01340f4840f082a00e443e85b3003a0084233819906ba026c0a081d104a206dc114803f058e05a404f836307d208f2026c039005a07940cc8227003a00840a581a5013e0e9c005c35d07d20cd400581b88073079c0ec8413081e10540f68159003a00841ae8227009a052c133824f034203f408e814d045200fc19a83a9058e0f541f483b905ca00e40148050807300740108335029600a401c404d83da024c0ac81e703b2055420784150366026c0e881b7013e0132028c8c1011d01360f3801d004207b4207841501fa08a41638227007e052c1ae814e8073008400e835d01550006000805f014203ac27b403184d20d1c2b84029820603e200ec021003a127c24582bf03aa10cc014888108e6207425c8447040a0edc05840298042007421981d5005209dc432802105c6007424f848b057e00a401881d5086609dc01c82a7017e054c11a8019063613bc1df81608073075425c8447078500c60ea84530fc900a600e82bf0916127c010803900d600a4171801d093e008401c806b09160fa401880c300b6126a01cc021003a10cc0ea82bf0916127c1718379007206ec15380bf04e6054c00c804d00a213ba026c1ef003900e601481d508a900a6069800d00710076010801d085610ec01483a3004210ac21d8473110207b405e800907ce2192021c2e300860116067818903061eca021c213045500be2f880730bd100a600e8029004210ac1cb4029803a0084239888105c605640f68085017a0c4c004802902e600bc07082c3008601b407e83f3006a070c029404380422204280402f83ce104c20a888108e602140ac842b02f600bc097403180a2074c022401d803a018c1f4889b006207b443e81e90eca16cc0ed804d04ea00fc42c80cd0ee209d41f482e300860cb416c824900ae0f941ee86a880af020c357404d8b66119c44d83e9009a015c42c80c7019b0b6408340c787d20b8c09884f105b21d5c3a9874b0d961d7c38782cb076219ea026c3e905c601441ed8859019900c600e806311360fa401882e30042013401681e508ce031c13a800b017e022c095846303562164136816107b603c40fb84ea8017002c06940c791360fa4063885902c60fa41718105008903360fb80ee818f0b8c1b887bb02760932026c3e90099018e018801d00c607b40f48415004210bc0ed81d9027206640b4808b06c6052422b4063803a00841c78063005a07940b3808b0199018e010842f003a079c20a81b302b200c403180c701a20a2c3b281e081a30084018842f03ce105413d40cf8de605f4384406385c60dc40e687bb049a0464085404d83ce065c0ec8476806309e402683e90376007401080cf0186022c095806303ca0f44018406387d2022c17882e303ce118c140830d03560144126404d803a01340f681e903b6022c131404d803a00840678423009a079422a404d83ce0764010804d05161d94121404d83ce104c010842f037603441e9802f836e0fd200ec02f03da064c01781ed0066008401781e903da098443e81db03b21054207813902d2089c0f0828b00c60e9401580e905c60d8c0938035022a0074337864705be198200ec1e3003a01340c18460827300841b88139051605a41138018805f09840178211018e064c1f4802102b2079c3b28415081e104c0f083a904da09ea108c3e9012205dc25d402f84c2008401780bf018e09fc0f2822706a2084213fc0c702b2079c0ec827f0eca0b0213fc1e7082a0084217828b04f7217c07e8328805f0084217826106e207343dd838f044e1adc25c8351005a04e401783bf01b10986130827880c70a2c031427983d2076c0f6822704c71da423142618376134c13081e503b2103c06181bb0042090c13183e904f209b4018427987d2030c1788139061600c2131c413081e0bc4145813906160b1413d426183ce030c0678021044e0b3c0c9c3e9113212ea01cc1d506e2)) (q (ReplayFast.packedGroup 6 0x18e39481870dea0186430889880bb0964444815880b7000c02d805d0bf9016e02d862680bb000410585c480b7083c2fe405983ca035a029c05900a618e202cc0010baa000c105860880a7000c02940458416084c283403f879e045a01cc0f5014d00be00185f4805b00b400085bf0006082c2fa402d800617d4107862280571f640c1871e803300642dd8003041617aa00cc0030002187c10785ea8023057425682b7053a1bba007c18503221c02006c0030445002e0018208800b021c43a40038016000c002800d001e161c44284af00ba088427e400f800a000c005800d110a0542005c0010007000c1d6800500ca13f2001c00500ee000c42d800a801b0014007807f002200340ea843100de12dc257802f093e0c8c04083f5074621aa006c1d5000a020403f8077001a140c20481fe80230004007c0050982086c266400b80ee020403f85030006003c0e8816b006d0016008800b000a0e3c1bd849e80230014005849f057e059c00c837a80170114002800b00c200440ea84b7110a117c01580f7115900ae24f81d502e221b4251808c8023002c218800503aa01840158011075a224c02284b7063a07ec0968069044219c2015c1ef00090046002800b03aa0184039816f075a0db402c80110485002e015800500160114442805a805700140058885093e075424580c1014210b4022803e8017001403080b3000201e4005838702ae01d4035400b80f2001400080630056059403382910d42002c317806d0b36071c01c400b800a019c000807900c601840b381d5005a002c34940578046036201cc6730aee166c01c80570d6606b203cc0050002018403380c900b60324000803f87d2073c02680c7007e030a035c439094a11ec03582210c5501d6110861c80db106c03a8079066215d4036859080f315ec036859c80eb19d4198864480170ff40ee869f0ce2002c341406d838e06b2034c2fb0c41019e0028061085a01a40ea809100ce127a034c42d03aa0b34245809f02ce127a031c49f000901862458004808b0004002403d84ca12ea00cc41107220062009c81b0025006621981df01be0062017c1bf00d1002e13e8480800b002c017881b000a002e00580ab0b0e1522017c14b00150016005814b0026002c0a3800b0b0e220c40e803d06ba05040a6810901060e8c0024013808a1782005c00b002608742df40138016004c338400b805e002c028c21d0bbd011610d855c805f004c358800b801608742e8800b0026087420c881b005e15fc02283530a9101161f181a309660142017c095111a0f7a005c0130d4e004c005802f0d420b842e383e3008a01342db844c808b1a842e383e3008a014412285e0808b1a842be859b0676167c176823702861592005c00b00261a9a005c3e300260b8400581cf009a16dc019c2e30d7216f2005c033027e018c00983e305c200cc09f86a100160ddc022843102860444089807900c210740de86b50b6204342b3406185c20f8c103833700a21672022c3e905c6213a019c013005f0f8c35085e1083a01b200fc3d700e9004e00f80130c46085c2df401f802602c400980bf003e2204017801300660d0c19b80bc806700cc17083e3042e072c04a84068067066c170823f0c620904319402f883e007e0558013875a20741d180130286004c0178883027a04240a2801f0672129c022803304360b4200fc01f002500be009888306b2024c00fc13d04ce094c0a280888027007c09f801304b600bc0a484a68027007c1338253085a1ea444080131106042401b401f8a02220c084801f000b001405a8084803f220c084808b04a6095409288a3015a0d64066829101e60184162809d003e023c0c481870e55027644181090139022e2808266805f00bc441401382ea004c0af4085810a022a066c883103a0e642168283060a0a0424b40cb830220a2063c63b043e156a061c3f1018501ce218807281870cf4415406d8436156c333850480cf10f407d81d500da019a05fc4790ba102f62e182170c4902c62ef82170c7902ae3318509043e16e2050c68d093a1e04101808701c50246048809f813e194444e868c813f080c100825f07f5027613381fd006d024e09e81450107096c041408f8f7e063437b408b8ef206343684085830e06243694037806e0212041c267094e020a042c4e307de1b9a01bc18702fa062437f401f86921484076801f006e165a041c699118d01e603c857d047616c203cc2450472161203ac27108fe056a039c8ad014a1a32037c1d5001a01fc204807480db1274102406b8996043c316406984ba09aa032c21d0999018e178835b08660374193406180da067a02fc215043a16b202ac49f00a9016e11082250a45015e33980650b35013622d863b08b6013202ac0010411014e107860880a30b842c5404d83921622021c177113211f201fc3e307b500f61b0888280731a2434782870c9d00ce01e822a805f03fc034402d845e12ac043819d026900a640682ff0ef900560168029002900b64168731054a20ba014c2b1052e1cca010c2f71165007622286048037082432540178fa207a200ac737053620c2005c6a70d460dd434f4001813a0002004c82303021ffa000c00b028e002c004848b0182008402c8885093e126c04083f500020e8c40e400180ee0b9c030808b086607540e683710002) (ReplayFast.packedGroup 6 0xc8001000e0854107863f000a000c00c88a100850016003821300ae00242848039000900260008005802a0014001825902b20e8c00440058016001c10780570b720014006801700460042006c00b02120032002c007042a002c10780090c76006c31480050006003c05b80110046009c43e864b039e01340144011801600360e7800c801f001c10a801300160414084887d001d0036002800700da07d40f9801e800b0064000801d003200440038213041e000c006806f114a00ec0728873000a0d740d4851d00f600b4027823305c21004407401f8e0206343ec400d839e006400681ed0032073c006801d03d2103c10c801d0022073c00483e7074a2204016800301ce01ec1198895052200d2006c01d001200b41f3801900be001c001804701f6031401b8059074a0e6c006886500420a4200ec0190002001c10a820f0c7d006e00382150026092c0038215002606ec43d83d5041e18d401682e1014600c40e7804d00650066003821300ae142401c8015800e083c02b85b88023001c1078057015e029400881eb0b72029400880af03d60052008c0a50921003e0e78007042a000c325804d005500260038011030a06040be81f100320024007804b10250026008818502fa001c0f8801903ea0604001825b09761e3c023849100220614003825b02fa07c400c84bb112a096c00881850976026400480770302001c0fa878f026e05f40f8801902da0854001803b0462040421f802d104a014c14e842f04de207c40a8024803311640cb87c5036a025a008c0110322010425d809b03621f5c003801b007e0854109805703a206dc27580190a1203fc22085d9067a0f2c11640198002006200dc0190022010401e4019802201040e784ba8023001c1078057001616e4008870f0006012400580110e1e001c001803f04b2221c0324015800e084c02b80390a110046003821500ae004400a80110002001c10a820f0d0e18ea008c011000e083c01683e30c79005629f80508023015c43b802d00020f741f185d2801b00740f880148017001c109805700d2000401c4007805e003400180110002006c28a800b0dba0d7410c836700be180c20785ff0662001c0f440118006015c2d6400d80ba004400c8001008a003200cc0110016018a008c00300ae0064008805f0b59004600880548033000c00c85150022006a00cc003003e0cb400c8343066212c43004019803e0cb4001805b066e12c42fd401180ae0f8c00188a1000216ac00c8509110200442d485a7050e0af42d2405f8f52032406a401f910222840018603000617fc00f80030c15007e001860705c2120c1ba801e80af085c00180570416179a02bc20b0436078c00180390a2900461b28010807300e40088057008b017c01c801100c500e60228367007222041ea832d003e00b4030820b0ba2172c10588a10bae109c1ba82ef02da0a1c18c8487092a0ed41c685da80c301141b3832d005a220400f80030c0e000c30188a106ea0bbc001805d05c20dfc24684850632182a02ec0030c2100e6001803906be017c02e820b0c25017601c835f00be178201cc039008b015c00180450b59015e10582150bc1011610e86128073007c00183670242011401c8095041622e201cc057030a05f401c87d280af20140c58191031e1ed4386804b0fc1011643b800300e500e60bf88050096032a00fc0030c0a007c10585ce803f000410786328027004c00080668033000c109805c8023000401c88830b5a00e4008850900c2006425885cb0b7e015c00f85da8023006400888610962220c074802d008a03a406d8287067e0a443cf844b0efd018600085df0073082c01c88830c2100e610584b11106180c0f18019005a018428a814b0c0e007c307401d80e206bc15882a50fd5006600c88611106082c3054019800221842eb4011887a103c43080b303d2004403a85d6802312c443080b3087a10344418441081e07a400e807900d601f418883b3075e0b8c00c83a500e6009c008817d007101f610585c280d710f420780b303d2007403c807d1106218421e840d016601cc1d784b106ee007420781e902da082c2e8809500d6200203ec20b0b9101ce202807280f301d421e840f016607a425885cb00f2174419785df0b7e0b84462848280f310f420780b303d20bf40a3814b016901d6105801c80e7226c13340578296174200ec43d081e02cc0f488830b5a10742588603081a01d42b580bb048e17fc1d7860700ae0074039838280eb10f420780b303d2220c2d6840d061e050c05c85fe80e70dd4302406f80de084c10f85e280df1444107851e80db01b40c081830db101b636b818d0f1101ae19b802c80d30004284405f8006017a02cc0a900b1019e001851280a301442ee400f801e1ce40c187e880cb22540ac400d801a000400940638006184a030c00300bb086c2d640578bf20b7c30840558036000c28a401b8006087c2f34007800e073c02b4007800e083400d819908fa11da00dc133000e083402e812900c2018c0c38055032a006c39b4055841a01543e140638266083402e81290e5220440ca805580aa192a030c133000e083402e8129031a006c408400780c6001c0c6818900c21ef2031c8611135001e031886102ee05e4003807d10b5))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13052 : (runProg 6 (evenMask 217) (s13052,get4 s13052 0) p13052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h63 h64 h80 h84 h94 h100 h103 h109 h114 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have good : Claims4 f s13052 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z7627,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1389 u92 92),Z2897,Z5474⟩,⟨(R u71 Z325 71),(R u114 Z1746 114),Z3713,(R (R Z5750 u102 102) u120 120)⟩,⟨Z581,(R Z2157 u46 46),(R (R Z4750 u63 63) u127 127),Z6809⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5222 u86 86),Z7179⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7723,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u28 (R u20 Z1412 20) 28),(R u57 Z3021 57),(R Z5596 u100 100)⟩,⟨(R u1 Z392 1),Z1825,Z3831,(R (R Z5833 u109 109) u117 117)⟩,⟨(R u7 Z716 7),Z2223,Z4836,Z6831⟩,⟨(R (R Z1074 u86 86) u117 117),(R u118 (R u114 Z2598 114) 118),(R Z5296 u86 86),Z7278⟩⟩,⟨⟨⟨Z141,Z7823,Z141,Z141⟩,(R u62 Z1515 62),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5658 u100 100) u102 102)⟩,⟨Z472,Z1893,(R (R Z4048 u63 63) u127 127),Z6720⟩,⟨(R u80 Z794 80),Z2252,(R (R Z4867 u63 63) u127 127),Z6859⟩,⟨(R u71 Z1174 71),Z2651,(R (R (R Z5372 u63 63) u102 102) u127 127),Z7520⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1605 u127 127),Z3415,(R (R (R Z5692 u63 63) u100 100) u127 127)⟩,⟨Z540,Z2047,(R Z4456 u117 117),Z6760⟩,⟨(R u65 Z854 65),Z2280,(R Z4924 u86 86),Z6909⟩,⟨(R u121 Z1277 121),(R u20 Z2684 20),(R (R Z5417 u63 63) u127 127),Z7585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7639,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1395 28),(R u57 Z2940 57),Z5501⟩,⟨(R (R u71 Z333 71) u103 103),Z1788,Z3758,Z5759⟩,⟨(R u80 Z590 80),Z2171,(R (R Z4798 u63 63) u127 127),Z6813⟩,⟨(R u28 (R u20 Z984 20) 28),(R u80 Z2498 80),(R Z5245 u86 86),Z7216⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7730,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1461,(R u121 Z3046 121),Z5615⟩,⟨(R u65 Z421 65),Z1829,Z3861,(R Z5864 u117 117)⟩,⟨(R u7 Z723 7),Z2239,(R Z4840 u100 100),Z6835⟩,⟨Z1088,(R (R u114 Z2610 114) u122 122),Z5318,Z7367⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7843,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u62 Z1520 62),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5663 u100 100)⟩,⟨Z482,Z1925,(R (R Z4208 u86 86) u100 100),Z6726⟩,⟨(R u80 Z801 80),Z2256,(R (R Z4875 u63 63) u127 127),Z6865⟩,⟨(R u20 Z1195 20),Z2660,(R (R Z5381 u63 63) u127 127),Z7548⟩⟩,⟨⟨Z270,(R u1 Z1663 1),Z3527,(R (R Z5703 u100 100) u117 117)⟩,⟨Z546,Z2083,(R (R Z4500 u100 100) u117 117),Z6794⟩,⟨(R u114 Z910 114),(R Z2289 u100 100),(R (R Z4951 u63 63) u127 127),Z6955⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5443 u100 100) u102 102),Z7603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7701,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u28 Z1401 28),(R u121 Z2961 121),(R (R (R Z5507 u63 63) u120 120) u127 127)⟩,⟨(R u80 (R u71 Z362 71) 80),(R (R Z1816 u100 100) u103 103),Z3763,(R Z5784 u117 117)⟩,⟨(R Z647 u109 109),(R Z2186 u122 122),(R Z4810 u120 120),Z6817⟩,⟨(R u28 (R u20 Z990 20) 28),(R u121 (R u114 Z2541 114) 121),(R (R Z5256 u86 86) u100 100),Z7261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7778,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z3059 121),(R (R Z5624 u63 63) u127 127)⟩,⟨(R u65 Z428 65),Z1833,Z3874,(R (R (R Z5872 u63 63) u120 120) u127 127)⟩,⟨(R u80 (R u71 Z740 71) 80),Z2244,(R Z4847 u100 100),Z6848⟩,⟨(R u71 Z1158 71),Z2632,Z5338,Z7495⟩⟩,⟨⟨⟨Z194,Z7851,Z194,Z194⟩,Z1582,Z3355,(R Z5673 u100 100)⟩,⟨Z487,(R (R Z1945 u46 46) u54 54),Z4364,Z6734⟩,⟨(R u80 Z808 80),Z2260,Z4887,Z6870⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z2664,(R (R Z5402 u63 63) u127 127),Z7563⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R u65 Z1694 65),Z3632,(R (R (R Z5707 u63 63) u100 100) u127 127)⟩,⟨(R u28 Z560 28),(R u121 Z2112 121),(R Z4696 u117 117),Z6800⟩,⟨Z961,(R Z2294 u100 100),Z4977,Z6978⟩,⟨(R u28 Z1346 28),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z5451 u100 100) u120 120),Z7612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7708,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u28 Z1407 28),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5583 u63 63) u117 117) u127 127)⟩,⟨(R u71 Z367 71),Z1821,Z3823,(R (R Z5810 u63 63) u127 127)⟩,⟨(R (R Z675 u16 16) u46 46),Z2210,(R (R Z4825 u63 63) u127 127),Z6824⟩,⟨Z1044,(R u114 Z2589 114),(R Z5270 u86 86),Z7266⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u62 Z1507 62),(R Z3092 u64 64),Z5645⟩,⟨Z456,Z1837,Z3878,Z6515⟩,⟨(R u71 Z749 71),Z2248,Z4859,Z6854⟩,⟨(R u71 Z1167 71),Z2645,(R (R Z5351 u63 63) u127 127),Z7500⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1601 u127 127),Z3382,(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨Z492,Z2030,(R Z4408 u117 117),Z6753⟩,⟨(R u65 Z847 65),Z2271,(R (R (R Z4900 u63 63) u117 117) u127 127),Z6879⟩,⟨(R u121 Z1270 121),(R u20 Z2673 20),(R Z5413 u117 117),Z7579⟩⟩,⟨⟨(R u71 Z319 71),(R u65 Z1701 65),Z3675,(R Z5736 u102 102)⟩,⟨Z574,(R u121 Z2125 121),(R Z4716 u117 117),Z6804⟩,⟨(R Z968 u84 84),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R Z5020 u63 63) u127 127),Z7084⟩,⟨Z1378,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z5463 u63 63) u102 102) u127 127),Z7621⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7628,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1390 u92 92),(R (R Z2899 u54 54) u64 64),(R (R Z5480 u63 63) u127 127)⟩,⟨(R u71 Z327 71),(R u114 Z1758 114),Z3716,(R (R (R Z5752 u63 63) u102 102) u127 127)⟩,⟨(R u80 Z583 80),(R Z2159 u46 46),(R Z4769 u86 86),Z6810⟩,⟨(R u28 (R u20 Z978 20) 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5231 u86 86) u117 117),Z7185⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7725,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1413 28),(R u57 Z3022 57),(R (R (R Z5597 u63 63) u100 100) u127 127)⟩,⟨(R u1 Z398 1),Z1826,Z3854,(R (R (R Z5837 u63 63) u109 109) u127 127)⟩,⟨(R u7 Z719 7),Z2230,(R (R Z4837 u63 63) u127 127),Z6832⟩,⟨Z1077,(R u118 (R u114 Z2599 114) 118),(R (R Z5310 u86 86) u120 120),Z7283⟩⟩,⟨⟨⟨(R u20 Z161 20),Z7825,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u62 Z1516 62),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5659 u100 100) u102 102) u117 117)⟩,⟨Z476,(R (R (R Z1919 u102 102) u103 103) u109 109),Z4072,Z6722⟩,⟨(R u80 Z796 80),Z2253,Z4869,Z6861⟩,⟨(R u71 Z1175 71),Z2655,Z5373,Z7535⟩⟩,⟨⟨Z265,Z1606,Z3446,(R (R Z5699 u100 100) u120 120)⟩,⟨Z541,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),Z4464,Z6770⟩,⟨(R u65 Z856 65),Z2281,(R (R Z4933 u86 86) u117 117),Z6911⟩,⟨Z1288,(R u20 Z2685 20),(R Z5440 u120 120),Z7586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7683,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 (R u20 Z1396 20) 28),(R u121 Z2955 121),(R (R Z5502 u63 63) u127 127)⟩,⟨(R u7 Z335 7),Z1805,Z3759,(R Z5770 u117 117)⟩,⟨(R Z596 u92 92),Z2177,(R Z4801 u100 100),Z6814⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z2501 u110 110) u128 128),(R (R (R Z5246 u63 63) u86 86) u127 127),Z7223⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7732,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1484,(R u121 Z3047 121),(R (R Z5616 u63 63) u127 127)⟩,⟨(R u65 Z422 65),Z1830,Z3863,(R (R Z5868 u63 63) u127 127)⟩,⟨(R u7 Z725 7),Z2241,(R Z4842 u100 100),Z6836⟩,⟨(R Z1098 u54 54),Z2619,Z5322,Z7489⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z7844,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1554,Z3319,(R Z5665 u100 100)⟩,⟨Z483,Z1928,Z4308,Z6729⟩,⟨(R u80 Z803 80),Z2257,(R (R (R Z4882 u63 63) u109 109) u127 127),Z6867⟩,⟨(R u20 Z1200 20),Z2661,(R (R Z5389 u63 63) u127 127),Z7553⟩⟩,⟨⟨Z271,(R u1 Z1672 1),Z3531,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127)⟩,⟨(R u28 Z549 28),(R u57 Z2086 57),(R (R Z4504 u100 100) u120 120),Z6795⟩,⟨(R (R Z911 u84 84) u86 86),(R Z2290 u100 100),(R (R Z4965 u63 63) u127 127),Z6966⟩,⟨(R (R Z1339 u94 94) u122 122),Z2735,(R Z5445 u100 100),Z7605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7703,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 (R u20 Z1402 20) 28),(R u121 Z2962 121),(R (R Z5508 u63 63) u127 127)⟩,⟨(R u71 Z363 71),(R Z1817 u103 103),Z3784,(R (R Z5788 u63 63) u127 127)⟩,⟨(R Z649 u109 109),(R (R Z2187 u110 110) u122 122),Z4811,Z6818⟩,⟨Z1032,(R u121 (R u114 Z2542 114) 121),(R (R (R (R Z5257 u63 63) u86 86) u100 100) u127 127),Z7262⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7798,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z3060 121),(R (R (R Z5631 u63 63) u109 109) u127 127)⟩,⟨Z440,Z1834,Z3875,Z6073⟩,⟨(R u71 Z742 71),Z2245,(R (R (R Z4848 u63 63) u100 100) u127 127),Z6849⟩,⟨(R u71 Z1161 71),Z2634,(R (R Z5339 u63 63) u127 127),Z7496⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1584,Z3372,(R (R Z5676 u100 100) u117 117)⟩,⟨Z488,(R u7 Z1981 7),(R (R Z4368 u63 63) u127 127),Z6737⟩,⟨(R u65 Z840 65),Z2261,(R (R Z4888 u63 63) u127 127),Z6872⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z2665,(R Z5409 u120 120),Z7564⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R u65 Z1695 65),Z3642,(R Z5715 u102 102)⟩,⟨(R u28 Z562 28),(R u121 Z2117 121),Z4704,Z6801⟩,⟨(R Z964 u84 84),Z2401,(R (R Z4998 u100 100) u117 117),Z6988⟩,⟨(R u28 Z1347 28),(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z5452 u100 100),Z7613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7713,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 (R u20 Z1408 20) 28),(R u62 (R u57 Z2971 57) 62),(R (R Z5586 u63 63) u127 127)⟩,⟨(R u80 (R u71 Z368 71) 80),Z1822,Z3826,(R Z5812 u117 117)⟩,⟨(R u80 Z679 80),Z2217,(R Z4826 u100 100),Z6825⟩,⟨(R Z1070 u86 86),(R u114 Z2590 114),(R Z5275 u86 86),Z7267⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u62 Z1509 62),(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z5650 u120 120)⟩,⟨Z459,Z1838,Z3881,Z6717⟩,⟨(R u71 Z751 71),Z2249,Z4861,Z6856⟩,⟨(R u71 Z1169 71),Z2647,(R Z5354 u100 100),Z7508⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1602 u127 127),Z3384,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127)⟩,⟨Z503,Z2041,Z4416,Z6755⟩,⟨(R u65 Z849 65),Z2272,(R Z4901 u120 120),Z6880⟩,⟨(R u121 Z1271 121),(R u20 Z2675 20),(R (R (R Z5414 u63 63) u117 117) u127 127),Z7582⟩⟩,⟨⟨(R u71 Z320 71),Z1706,Z3708,(R (R Z5743 u102 102) u117 117)⟩,⟨Z576,(R Z2131 u109 109),(R (R (R Z4720 u63 63) u117 117) u127 127),Z6805⟩,⟨Z969,(R (R Z2452 u103 103) u127 127),Z5027,Z7102⟩,⟨Z1379,Z2884,Z5464,Z7622⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7630,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1391 u92 92),(R (R Z2900 u54 54) u64 64),(R (R (R Z5487 u63 63) u109 109) u127 127)⟩,⟨(R u71 Z328 71),(R (R Z1760 u100 100) u102 102),Z3719,Z5754⟩,⟨(R u80 Z585 80),Z2164,(R Z4782 u86 86),Z6811⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5233 u86 86),Z7202⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7728,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 (R u20 Z1414 20) 28),(R u57 Z3032 57),Z5608⟩,⟨(R u65 Z415 65),Z1827,Z3859,(R Z5848 u117 117)⟩,⟨(R u7 Z720 7),Z2236,(R (R Z4838 u100 100) u102 102),Z6833⟩,⟨Z1079,(R u114 Z2602 114),(R Z5316 u102 102),Z7288⟩⟩,⟨⟨⟨Z163,Z7828,Z163,Z163⟩,(R u62 Z1518 62),(R u62 (R u57 Z3130 57) 62),(R (R Z5661 u100 100) u102 102)⟩,⟨Z478,(R (R (R (R Z1921 u102 102) u103 103) u109 109) u117 117),(R Z4076 u100 100),Z6723⟩,⟨(R u80 Z798 80),Z2254,(R Z4872 u117 117),Z6863⟩,⟨Z1182,Z2656,Z5375,Z7537⟩⟩,⟨⟨Z267,(R u80 Z1640 80),Z3454,(R Z5700 u100 100)⟩,⟨Z543,(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R Z4472 u100 100) u102 102),Z6772⟩,⟨Z864,Z2284,(R Z4935 u86 86),Z6912⟩,⟨Z1322,(R u20 Z2686 20),Z5441,Z7587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7697,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 Z1398 28),(R u121 Z2956 121),(R (R Z5503 u117 117) u120 120)⟩,⟨(R u7 Z337 7),(R (R Z1813 u100 100) u103 103),Z3760,Z5772⟩,⟨Z609,(R (R Z2183 u110 110) u122 122),(R Z4802 u102 102),Z6815⟩,⟨(R u28 (R u20 Z987 20) 28),(R u57 Z2518 57),(R (R Z5248 u86 86) u100 100),Z7225⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7769,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z3048 121),(R Z5617 u109 109)⟩,⟨(R u65 Z424 65),Z1831,Z3866,(R (R Z5869 u117 117) u120 120)⟩,⟨(R u80 (R u71 Z736 71) 80),Z2242,(R (R Z4845 u100 100) u117 117),Z6837⟩,⟨(R Z1102 u54 54),Z2620,(R (R Z5326 u63 63) u127 127),Z7490⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z7845,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1580,Z3335,(R (R Z5668 u100 100) u117 117)⟩,⟨Z485,Z1931,(R (R Z4312 u63 63) u127 127),Z6730⟩,⟨(R u80 Z804 80),Z2258,(R Z4885 u117 117),Z6868⟩,⟨(R (R Z1229 u84 84) u86 86),Z2662,(R Z5395 u109 109),Z7557⟩⟩,⟨⟨(R Z294 u86 86),(R u65 Z1689 65),Z3585,(R (R Z5705 u100 100) u120 120)⟩,⟨(R u28 Z554 28),(R u57 Z2089 57),(R Z4508 u100 100),Z6798⟩,⟨(R u20 Z926 20),(R Z2292 u100 100),Z4966,Z6967⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2741 u54 54),(R Z5447 u100 100),Z7607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7705,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 (R u20 Z1403 20) 28),(R u121 Z2963 121),(R (R Z5528 u100 100) u117 117)⟩,⟨(R u80 (R u71 Z365 71) 80),Z1819,Z3789,(R Z5798 u117 117)⟩,⟨(R Z650 u109 109),(R (R Z2188 u110 110) u122 122),(R (R Z4812 u63 63) u127 127),Z6820⟩,⟨Z1038,(R u121 Z2547 121),(R (R Z5266 u86 86) u102 102),Z7263⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7799,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1499 u125 125),(R Z3069 u127 127),Z5636⟩,⟨Z452,Z1835,Z3876,Z6281⟩,⟨(R u71 Z745 71),Z2246,(R Z4852 u102 102),Z6850⟩,⟨(R u71 Z1163 71),Z2637,Z5342,Z7498⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1585,Z3373,(R Z5678 u100 100)⟩,⟨Z489,(R u7 Z1984 7),Z4372,Z6744⟩,⟨(R u65 Z843 65),Z2262,(R (R Z4898 u117 117) u120 120),Z6874⟩,⟨(R u121 Z1265 121),Z2666,Z5410,Z7567⟩⟩,⟨⟨(R u7 Z317 7),(R u65 Z1698 65),Z3653,(R Z5723 u102 102)⟩,⟨(R u28 Z566 28),(R u121 Z2119 121),(R (R Z4708 u63 63) u127 127),Z6802⟩,⟨(R Z966 u84 84),Z2402,(R Z5000 u100 100),Z7033⟩,⟨(R u28 Z1349 28),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R Z5453 u63 63) u100 100) u127 127),Z7614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7714,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u28 (R u20 Z1409 20) 28),(R u62 (R u57 Z2972 57) 62),(R Z5588 u100 100)⟩,⟨(R u80 (R u71 Z369 71) 80),Z1823,Z3829,(R (R (R Z5813 u63 63) u117 117) u127 127)⟩,⟨(R u80 Z689 80),Z2219,Z4831,Z6827⟩,⟨(R (R Z1072 u86 86) u117 117),(R u118 (R u114 Z2593 114) 118),(R Z5283 u86 86),Z7273⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7813,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u62 Z1510 62),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z5651 u63 63) u120 120) u127 127)⟩,⟨Z461,Z1839,Z3966,Z6718⟩,⟨(R u80 Z787 80),Z2250,(R Z4864 u117 117),Z6857⟩,⟨(R u71 Z1171 71),Z2648,(R Z5361 u100 100),Z7518⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z1603 u127 127),Z3386,(R (R Z5689 u100 100) u117 117)⟩,⟨Z529,Z2042,(R Z4428 u102 102),Z6756⟩,⟨(R u65 Z851 65),Z2274,(R (R Z4903 u63 63) u127 127),Z6881⟩,⟨(R u121 Z1274 121),(R u20 Z2676 20),(R Z5415 u120 120),Z7583⟩⟩,⟨⟨(R u71 Z321 71),Z1723,Z3710,(R (R Z5748 u102 102) u117 117)⟩,⟨(R u80 Z577 80),Z2136,(R (R Z4732 u63 63) u127 127),Z6806⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z5206 u86 86),Z7119⟩,⟨Z1384,Z2885,Z5466,Z7623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7632,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1392 u92 92),(R (R Z2904 u54 54) u64 64),(R (R Z5493 u63 63) u127 127)⟩,⟨(R u71 Z330 71),Z1773,Z3721,(R Z5757 u117 117)⟩,⟨Z587,Z2166,Z4790,Z6812⟩,⟨(R u28 (R u20 Z981 20) 28),(R u80 Z2487 80),(R (R (R Z5234 u63 63) u86 86) u127 127),Z7206⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7729,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1417 28),(R u57 Z3034 57),Z5610⟩,⟨(R u65 Z418 65),Z1828,Z3860,(R (R Z5852 u63 63) u127 127)⟩,⟨(R u7 Z722 7),Z2238,(R Z4839 u100 100),Z6834⟩,⟨Z1082,(R u118 (R u114 Z2605 114) 118),Z5317,Z7327⟩⟩,⟨⟨⟨(R Z188 u84 84),Z7838,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u62 Z1519 62),(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z5662 u63 63) u100 100) u102 102) u127 127)⟩,⟨Z480,(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z4204 u86 86),Z6725⟩,⟨(R u80 Z800 80),Z2255,Z4874,Z6864⟩,⟨(R u20 Z1193 20),Z2659,Z5380,Z7547⟩⟩,⟨⟨Z268,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3519,(R (R (R Z5701 u63 63) u100 100) u127 127)⟩,⟨Z545,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z4484 u100 100) u109 109),Z6793⟩,⟨(R u114 Z899 114),Z2287,Z4950,Z6920⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u114 Z2694 114),(R (R Z5442 u63 63) u127 127),Z7601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7700,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u28 (R u20 Z1399 20) 28),(R u121 Z2957 121),(R (R (R Z5505 u63 63) u117 117) u127 127)⟩,⟨(R u7 Z338 7),(R (R Z1814 u100 100) u103 103),Z3762,Z5781⟩,⟨Z621,(R (R Z2185 u110 110) u122 122),(R Z4809 u117 117),Z6816⟩,⟨(R u28 (R u20 Z988 20) 28),(R u121 (R u114 Z2535 114) 121),(R (R Z5251 u86 86) u100 100),Z7246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7772,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z3058 121),Z5623⟩,⟨(R u65 Z427 65),Z1832,Z3868,(R (R (R Z5871 u63 63) u117 117) u127 127)⟩,⟨(R u80 (R u71 Z739 71) 80),Z2243,(R (R Z4846 u100 100) u120 120),Z6838⟩,⟨(R u7 Z1149 7),Z2623,(R Z5332 u109 109),Z7492⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z7846,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1581,Z3337,(R Z5670 u100 100)⟩,⟨Z486,Z1937,Z4352,Z6731⟩,⟨(R u80 Z806 80),Z2259,(R Z4886 u120 120),Z6869⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z2663,(R (R (R Z5396 u63 63) u109 109) u127 127),Z7562⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R u65 Z1692 65),Z3613,(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127)⟩,⟨(R u28 Z556 28),(R u57 Z2095 57),(R (R (R Z4512 u63 63) u100 100) u127 127),Z6799⟩,⟨Z958,(R Z2293 u100 100),(R Z4975 u117 117),Z6976⟩,⟨Z1341,Z2826,(R (R Z5450 u100 100) u117 117),Z7608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7707,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u28 (R u20 Z1405 20) 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5530 u100 100)⟩,⟨(R u71 Z366 71),Z1820,Z3801,Z5800⟩,⟨Z657,Z2189,Z4824,Z6822⟩,⟨Z1041,(R u121 Z2548 121),(R (R (R (R Z5267 u63 63) u86 86) u102 102) u127 127),Z7265⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u62 Z1504 62),Z3071,(R (R Z5637 u63 63) u127 127)⟩,⟨Z453,Z1836,Z3877,Z6513⟩,⟨(R u71 Z748 71),Z2247,(R (R Z4856 u102 102) u120 120),Z6852⟩,⟨(R u71 Z1165 71),Z2643,Z5350,Z7499⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1600,Z3375,(R (R (R Z5679 u63 63) u100 100) u127 127)⟩,⟨Z491,(R u7 Z1990 7),(R Z4376 u100 100),Z6751⟩,⟨(R u65 Z845 65),Z2269,(R Z4899 u117 117),Z6876⟩,⟨(R u121 Z1268 121),Z2672,(R (R Z5411 u63 63) u127 127),Z7576⟩⟩,⟨⟨(R u71 Z318 71),(R u65 Z1700 65),Z3670,(R (R Z5734 u102 102) u117 117)⟩,⟨(R u80 Z573 80),(R u121 Z2123 121),(R (R Z4712 u117 117) u120 120),Z6803⟩,⟨(R Z967 u84 84),(R (R (R Z2448 u103 103) u109 109) u127 127),Z5019,Z7049⟩,⟨Z1358,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R Z5460 u102 102) u117 117),Z7616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7716,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 (R u20 Z1411 20) 28),(R u57 Z3020 57),(R Z5589 u100 100)⟩,⟨(R u71 Z370 71),Z1824,Z3830,(R (R Z5816 u63 63) u127 127)⟩,⟨(R (R Z703 u94 94) u110 110),Z2220,(R Z4835 u120 120),Z6830⟩,⟨(R (R Z1073 u86 86) u117 117),(R u114 Z2596 114),(R (R Z5290 u86 86) u109 109),Z7274⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7822,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u62 Z1513 62),(R (R Z3121 u92 92) u122 122),(R (R Z5652 u63 63) u127 127)⟩,⟨Z469,Z1879,(R Z4004 u100 100),Z6719⟩,⟨(R u80 Z790 80),Z2251,Z4866,Z6858⟩,⟨(R u71 Z1172 71),Z2649,(R (R (R Z5362 u63 63) u100 100) u127 127),Z7519⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1604 u127 127),Z3390,(R Z5691 u100 100)⟩,⟨Z535,Z2044,(R Z4440 u109 109),Z6758⟩,⟨(R u65 Z853 65),Z2278,(R Z4923 u86 86),Z6883⟩,⟨(R u121 Z1276 121),Z2683,(R (R (R Z5416 u63 63) u120 120) u127 127),Z7584⟩⟩,⟨⟨(R u71 Z324 71),(R Z1735 u50 50),Z3712,(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127)⟩,⟨(R u80 Z579 80),Z2151,Z4736,Z6807⟩,⟨(R u20 Z973 20),(R (R Z2475 u46 46) u64 64),(R (R (R Z5207 u63 63) u86 86) u127 127),Z7154⟩,⟨(R Z1388 u92 92),Z2888,(R (R Z5472 u63 63) u127 127),Z7625⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13052 ok13052)
