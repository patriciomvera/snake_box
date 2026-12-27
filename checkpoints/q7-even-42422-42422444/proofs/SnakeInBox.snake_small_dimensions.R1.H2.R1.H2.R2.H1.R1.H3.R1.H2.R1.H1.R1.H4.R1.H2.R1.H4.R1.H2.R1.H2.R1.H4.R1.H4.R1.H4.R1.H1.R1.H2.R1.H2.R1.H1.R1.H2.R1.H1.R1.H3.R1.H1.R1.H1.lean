import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32831 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1080962874132447284) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 909823890007081008) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203773485231) (lf 7674755349754201849888) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 117653516124167) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361715875) (lf 963872582892437562) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 855758702299824136) (lf 7449731143) (lf 7449731143)) (node (lf 69826975227999) (lf 7674755355251759988778) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013707411) (lf 1053928082765594652) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 15301804132) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 855760901323079692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227941)) (node (node (lf 85232590957989897477251082) (lf 8633995055385167888428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482909) (lf 1080980466855444564) (lf 1482909) (lf 1482909)) (node (lf 7181475939) (lf 7453340372176197894166) (lf 7181475939) (lf 7181475939)) (lf 3408215))) (node (node (node (lf 1335435) (lf 11275427880) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 123157516910646) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (node (lf 974965) (lf 118759067353124) (lf 974965) (lf 974965))) (node (node (lf 253969) (lf 123154631426144) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 14362001480) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 7010429357724455305228) (lf 62128917192777) (lf 62128917192777)) (node (lf 3252619) (lf 909823888060923952) (lf 3252619) (lf 3252619))) (node (node (lf 12147925139) (lf 119858042454056) (lf 12147925139) (lf 12147925139)) (node (lf 3557072917) (lf 1053958868151468104) (lf 3557072917) (lf 3557072917)) (node (lf 1108003719927611542) (lf 6125012668180596998164) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211569)) (node (node (lf 18143888187405) (lf 94566053888044) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 119854821326938) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789637) (lf 7010483408616565243930) (lf 15369789637) (lf 15369789637)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 12483354682) (lf 10000343173) (lf 10000343173)) (node (lf 819747502366670982) (lf 954863184614424630) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 129207314784459) (lf 693629111821877256) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023635) (lf 7010555472807673069606) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 7822194192156302082076) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 117661971955796) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 720652908609404940) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 972888582937722942) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044238822162438) (lf 1008898683561574440) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 1144042956669141064) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698561690) (lf 7453340371076686266388) (lf 14698561690) (lf 14698561690)) (lf 3506491)) (node (node (lf 4228128799) (lf 123157382692916) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 128650914381926) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 7453340374375221149722) (lf 61030076801099) (lf 61030076801099)) (lf 3441003))) (node (node (node (lf 9740205138888510980100) (lf 15033491552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11342766217) (lf 123157785346106) (lf 11342766217) (lf 11342766217)) (node (lf 112713566560397) (lf 7453232278088559411208) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 8781541983078813581350) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 10469965852) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 139652339056726) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 7231871351402665394188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195163) (lf 972891882009526342) (lf 3195163) (lf 3195163))) (node (node (lf 10805747849) (lf 8633913990591875072044) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 8043744303011894837332) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 765694402843934742) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457353)) (node (node (lf 53328528793629) (lf 7896161325630509187124) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042086981) (lf 118757323137046) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574823) (lf 7453232291282698944544) (lf 69826572574823) (lf 69826572574823)) (lf 3539315)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1080962874669400116) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 936853183950094398) (lf 56630151012419) (lf 56630151012419)) (node (lf 9372026984762365821102) (lf 855775192826560548) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 81000834017453136196747268) (lf 112159515000908) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633859947400709554314) (lf 981886981401952314) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 7453376393276635529224) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902398014) (lf 7453340386469849055280) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 94569274638376) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 983142) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 8781532961585907662860) (lf 119311441748167) (lf 119311441748167)) (lf 3227943)) (node (node (lf 120407194820755) (lf 8265096202707324796972) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148527) (lf 1008923972329013334) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 8781505945485701529622) (lf 15772459235) (lf 15772459235)) (lf 3391835))) (node (node (node (lf 1597603) (lf 819754097556504628) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 1477220814650114056) (lf 6272523563778688778248) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1007735) (lf 1071961172301299748) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 139647305891942) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 835656) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 675616912335618060) (lf 132505178595533) (lf 132505178595533)) (node (lf 3482023) (lf 1071975470382039088) (lf 3482023) (lf 3482023))) (node (node (lf 10537312389) (lf 128654135607336) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 1053959967663112264) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 972862191839690772) (lf 15101272277) (lf 15101272277)) (lf 3391797)) (node (node (lf 1279039888305586188) (lf 1144008871808794668) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 860289795624386718) (lf 1080983765390327898) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808136231) (lf 765696601867190298) (lf 61029808136231) (lf 61029808136231)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 102263910498362) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 1008906380142968886) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 7305631303900850290696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 7231979452087373643814) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 14227914836) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 7010483400919983849484) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 936853182406590526) (lf 3293455) (lf 3293455))) (node (node (lf 14429642899) (lf 9371999924124690235432) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220161174) (lf 8634031101774372962380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690034775) (lf 7453367392674450538516) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 6375596059) (lf 131953475846196) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 1144042956669255786) (lf 15235342531) (lf 15235342531)) (node (lf 13355992207350703931434) (lf 7453367395972985421850) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3285391))) (node (node (node (lf 11342520453) (lf 1106022) (lf 11342520453) (lf 11342520453)) (node (lf 32438747504683) (lf 12483231802) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362968260748) (lf 7453250292487068925960) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986667575) (lf 8781559997477323096102) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 918820093944234012) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849705) (lf 131956025983066) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531287650685304852) (lf 7305676342096147333132) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3391773) (lf 118760812560458) (lf 3391773) (lf 3391773))) (node (node (lf 87970997764232) (lf 112161729380396) (lf 87970997764232) (lf 87970997764232)) (node (lf 11585104749883086422042) (lf 9371909876321398472788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556818512) (lf 6272640665065582018582) (lf 193520556818512) (lf 193520556818512)) (lf 3293515)) (node (node (lf 1297089471455674396) (lf 954862085102796852) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 125908377182403) (lf 118757591523354) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833839) (lf 7231916398394055458848) (lf 61030076833839) (lf 61030076833839)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 10470088732) (lf 1138821) (lf 1138821)) (node (lf 1017911383730471075) (lf 7822257256844736544822) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 98531217821735768159698950) (lf 891820486613844036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713616) (lf 882798990016725028) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 112710479093893) (lf 116557561659476) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 102262635282490) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656582) (lf 7674755336560062316552) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114775742) (lf 7453367408067613327408) (lf 17114775742) (lf 17114775742))) (node (node (lf 29139004465171) (lf 810740299956912168) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 16107110512) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 972888579582279692) (lf 135804250415255) (lf 135804250415255)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 963864886311043116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705567) (lf 1053959967663243350) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772442787) (lf 891795195900248086) (lf 15772442787) (lf 15772442787)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 981883684142137396) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 963870381587365942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 5682263782215928414216) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 1071965570347876388) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 131950724448368) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 17046683720) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 972859992279531532) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 972885284402790462) (lf 3227913) (lf 3227913))) (node (node (lf 14295408773) (lf 92367030386728) (lf 14295408773) (lf 14295408773)) (node (lf 4228309015) (lf 123153356161096) (lf 4228309015) (lf 4228309015)) (node (lf 52232909905947) (lf 7305631310497920057364) (lf 52232909905947) (lf 52232909905947)) (lf 3178809)) (node (node (lf 10537361549) (lf 102266661453876) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1144037459110969440) (lf 1597507) (lf 1597507)) (node (lf 13208400242012120989734) (lf 7010510430214329516058) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539301))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 1144014369366786102) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 765686706262540296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958549) (lf 972881984257245222) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 112160655638556) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 139652204838996) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 972865489837752332) (lf 14698586323) (lf 14698586323)) (node (lf 3293461) (lf 1071961172301561918) (lf 3293461) (lf 3293461))) (node (node (lf 118209782210711) (lf 810742498980167724) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421737) (lf 981896877006602316) (lf 3691421737) (lf 3691421737)) (node (lf 69825498701911) (lf 8781559987581718446100) (lf 69825498701911) (lf 69825498701911)) (lf 3457347)) (node (node (lf 10805829787) (lf 954862082686779444) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 118756383612936) (lf 1613893) (lf 1613893)) (node (lf 130857656139978) (lf 7674755346455666966554) (lf 130857656139978) (lf 130857656139978)) (lf 3457393))) (node (node (node (lf 221195) (lf 15704612970) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 918836586618650682) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 7453277314084833198088) (lf 5436465227) (lf 5436465227)) (node (lf 139654554370230) (lf 7305703380186586021930) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 14027202705) (lf 963856090218020892) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 15033221216) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 7453277316283856453644) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522845) (lf 130856380121182) (lf 3522845) (lf 3522845))) (node (node (lf 118757994446984) (lf 125355869110316) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911276699) (lf 1008922872817385556) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622460577) (lf 972868789043773462) (lf 123709622460577) (lf 123709622460577)) (lf 3490125)) (node (node (lf 123705863954589) (lf 8412697181293080428596) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 14496522276) (lf 125908377182341) (lf 125908377182341)) (node (lf 110621361578709332567638062) (lf 972881983854592032) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 774711504212951080) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 112162400469046) (lf 55528894308389) (lf 55528894308389)) (node (lf 117661100425350) (lf 1071965570817966150) (lf 117661100425350) (lf 117661100425350)) (node (lf 16175194289) (lf 118758664650788) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046280383705464964) (lf 117657073287254) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1080966173204283450) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 972891877848776712) (lf 62128917192783) (lf 62128917192783)) (node (lf 3187075) (lf 972886382974910512) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 11274879016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6863008549520194945170) (lf 1053954470104891464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 1071975467966119948) (lf 972895731106496662) (lf 972895731106496662)) (lf 3309867)) (node (node (lf 1286173) (lf 1008900882584829996) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 1080981566367072342) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603345245797105732) (lf 8781559988681230073878) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 9371864823832450269238) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 7010438362724686807048) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 1071967769371164708) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 6715371533333206204444) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 13691043916) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 7010456379322219577356) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195149) (lf 972886383914434622) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957683957892) (lf 963862687287787560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 8053899336) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 7453232284685629177876) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359035)) (node (node (lf 720662262378037388) (lf 112162266251316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644359235) (lf 125352379465828) (lf 6644359235) (lf 6644359235)) (node (lf 16107995304) (lf 972870988335497242) (lf 16107995304) (lf 16107995304)) (lf 3457383))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 12482838586) (lf 2751766537) (lf 2751766537)) (node (lf 1495237412451287052) (lf 118756382900232) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 882796792738512934) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 14362132566) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 909804095509135372) (lf 14430134467) (lf 14430134467)) (node (lf 3277079) (lf 7674755369545411149892) (lf 3277079) (lf 3277079))) (node (node (lf 14563860629) (lf 819749698234925100) (lf 14563860629) (lf 14563860629)) (node (lf 171527438237736) (lf 1053954471044661324) (lf 171527438237736) (lf 171527438237736)) (node (lf 69825364451415) (lf 7453178242589612261398) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 12819095707) (lf 7822338320538517733428) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 909804098797781004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071985919098699946) (lf 118757591334938) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391859))) (node (node (node (lf 1269899) (lf 983051) (lf 1269899) (lf 1269899)) (node (lf 96218878664867) (lf 8855392020763685584954) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 7305766411889671651336) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 7453340383171314171946) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 8634085118581622439964) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 139653010145376) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112082825364) (lf 7231979437793722482700) (lf 117112082825364) (lf 117112082825364)) (lf 3277089)) (node (node (lf 50031738724379) (lf 139649520484396) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532085) (lf 116556286443604) (lf 1532085) (lf 1532085)) (node (lf 123709555343520) (lf 972870988067061782) (lf 123709555343520) (lf 123709555343520)) (lf 3473749)) (node (node (lf 123705863938193) (lf 8634103146174271488052) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276495052932) (lf 118758396878886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192090799) (lf 7674728328156437577760) (lf 132507192090799) (lf 132507192090799)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 98964100399156) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 118759067967536) (lf 56629748359235) (lf 56629748359235)) (node (lf 1144046262788374734) (lf 909815091967901728) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 80999653353768227677749252) (lf 117653516124171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 9371909862027747311674) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 8781505937789120135176) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 972888581595545642) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 9371999917527620468764) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672278) (lf 8781505939988143390732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309861)) (node (node (lf 120407194837147) (lf 918828890037256236) (lf 120407194837147) (lf 120407194837147)) (node (lf 1417373) (lf 1144030862041350228) (lf 1417373) (lf 1417373)) (node (lf 6778806339) (lf 7674701301061115166742) (lf 6778806339) (lf 6778806339)) (lf 3424599))) (node (node (node (lf 1597579) (lf 11543830572) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 125356540198966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 5682227753418909384712) (lf 44535120453641) (lf 44535120453641)) (node (lf 958563) (lf 882809985133166628) (lf 958563) (lf 958563))) (node (node (lf 385041) (lf 128652189450342) (lf 385041) (lf 385041)) (node (lf 11611234445) (lf 14630469704) (lf 11611234445) (lf 11611234445)) (node (lf 53331750363153) (lf 7305577262904345001996) (lf 53331750363153) (lf 53331750363153)) (node (lf 3260675) (lf 8781560002974881234992) (lf 3260675) (lf 3260675))) (node (node (lf 14295408787) (lf 123156577386536) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 116556286296136) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709622509781) (lf 7010456383720266088468) (lf 123709622509781) (lf 123709622509781)) (lf 3244337)) (node (node (lf 1279039888305635348) (lf 1053936878858616876) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866527) (lf 1144034160576086106) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369781444) (lf 7305631313796454940698) (lf 15369781444) (lf 15369781444)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 12483387450) (lf 13221568645) (lf 13221568645)) (node (lf 819750800968704134) (lf 9371900852629469298742) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416439491) (lf 7453178234893030866952) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 7305703377987562766374) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 774704905868115996) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 6125039685380314759180) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 909831584642318398) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 1026913082071089192) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 131949449314376) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698496154) (lf 972881983049285652) (lf 14698496154) (lf 14698496154)) (lf 3522875)) (node (node (lf 6375612447) (lf 125356405981236) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 131949449314406) (lf 15235326147) (lf 15235326147)) (node (lf 13355992209000575549514) (lf 972881983451938842) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3457387))) (node (node (node (lf 79791760605864921497911300) (lf 15033524320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879653513) (lf 125356808634426) (lf 11879653513) (lf 11879653513)) (node (lf 114912724033677) (lf 972868788104249352) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 7674755353052736733222) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 139648446742556) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 125358956118106) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 7305658327697637818380) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 118760544124998) (lf 3244315) (lf 3244315))) (node (node (lf 14563942549) (lf 837764096744439852) (lf 14563942549) (lf 14563942549)) (node (lf 32439015923739) (lf 8265105231896812109908) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658223678075989245982) (lf 792716001010810902) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490121)) (node (node (lf 53328528777233) (lf 8043735278220454035508) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 891797396467007514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856897103) (lf 972868789714862112) (lf 62129856897103) (lf 62129856897103)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1144013269855305780) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 118760007491646) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144046262788145326) (lf 891803990382395428) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 112709673787525) (lf 112159515148364) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913991695816810634) (lf 9371927876426256826426) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 972886380290555912) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388927) (lf 972881984928333872) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161240211) (lf 774711499716657192) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 17046683750) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 7453376395475658784780) (lf 119311441748119) (lf 119311441748119)) (lf 3260711)) (node (node (lf 120409073901723) (lf 954857685848326188) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 1026938369630568534) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789635) (lf 7453367393773962166294) (lf 15369789635) (lf 15369789635)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 12080701492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 12214796342) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477224663142137864) (lf 6493884492663606050824) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 974947) (lf 909834881834975268) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 128652189565034) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 15704342600) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 6272568601973985820684) (lf 132506252353743) (lf 132506252353743)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795))) (node (node (lf 12147990677) (lf 131952670539816) (lf 12147990677) (lf 12147990677)) (node (lf 3691405351) (lf 117655797940296) (lf 3691405351) (lf 3691405351)) (node (lf 123159866687700) (lf 720657306655916052) (lf 123159866687700) (lf 123159866687700)) (lf 3424565)) (node (node (lf 88521223397525) (lf 100067638165556) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019321196298414) (lf 1144034160576233562) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13208400242012121219142) (lf 792718200034066458) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613))) (node (node (node (lf 882786900221427845) (lf 1105992) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2751782949) (lf 1026920777444524086) (lf 2751782949) (lf 2751782949)) (node (lf 8634004080183119200394) (lf 7453205256490795139080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135255098540210) (lf 7305766428382346068006) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1140957193) (lf 102265050841116) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 7231844329804901122060) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 8781587032269226901566) (lf 3178773) (lf 3178773))) (node (node (lf 12282224791) (lf 1144006672785539112) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 954875279242330188) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034767) (lf 7453376399873705295892) (lf 53332690034767) (lf 53332690034767)) (lf 3309887)) (node (node (lf 4228112407) (lf 12080578612) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1144046255204139120) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 7453376403172240179226) (lf 131407411962059) (lf 131407411962059)) (lf 3309935))) (node (node (node (lf 11342585993) (lf 835595) (lf 11342585993) (lf 11342585993)) (node (lf 58826892337187) (lf 139650460008506) (lf 58826892337187) (lf 58826892337187)) (node (lf 112713499443340) (lf 972870987127537672) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783959) (lf 972891879862042662) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940553) (lf 8265096193911231774748) (lf 14026940553) (lf 14026940553)) (node (lf 97318390276241) (lf 14630715482) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308434414017740820) (lf 7453250294686092181516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3440925) (lf 1071975472126869578) (lf 3440925) (lf 3440925))) (node (node (lf 972865490509791368) (lf 116559775957036) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819325099) (lf 8265123246295321624660) (lf 12819325099) (lf 12819325099)) (node (lf 193520556818464) (lf 7010510428015306260502) (lf 193520556818464) (lf 193520556818464)) (lf 3391821)) (node (node (lf 1297089471455674384) (lf 9371900851529957670964) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125908377247941) (lf 118757591572506) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438291535) (lf 7453277327278972731424) (lf 69826438291535) (lf 69826438291535)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 8043618185729653817398) (lf 55528357404707) (lf 55528357404707)) (node (lf 118211393151171) (lf 118760410144836) (lf 118211393151171) (lf 118211393151171)) (node (lf 202317723713584) (lf 891806189405683748) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112711552835717) (lf 117654589980679) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 1144016568390041658) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 972888579313844232) (lf 1712209) (lf 1712209)) (node (lf 17114710206) (lf 7674728336952530599984) (lf 17114710206) (lf 17114710206))) (node (node (lf 29139004465157) (lf 100066832859176) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 139654083887216) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 909804096851623948) (lf 118211661586583) (lf 118211661586583)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 9371909854331165917228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 117655798071382) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1053967672365564066) (lf 7674755344256643710998) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3211615))) (node (node (node (lf 2483101701) (lf 98964099989511) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 100063611781174) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 5903624711100845686792) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007699) (lf 936859778536783908) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 1144046256076603504) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 116561923440716) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 693631310845132812) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260681) (lf 8781532989073698357310) (lf 3260681) (lf 3260681))) (node (node (lf 14295670933) (lf 918826691014000680) (lf 14295670933) (lf 14295670933)) (node (lf 3691307031) (lf 125352379449416) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 7453205263087864905748) (lf 52232909840411) (lf 52232909840411)) (lf 3227961)) (node (node (lf 88521223348365) (lf 8043618184630142189620) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1053965466160939104) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 7453232287984164061210) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359079))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (node (lf 2751782921) (lf 1053942376416755766) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 792708304429416456) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 8781505954281794551846) (lf 958517) (lf 958517))) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 765688905285795852) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 972886384317087812) (lf 3162391) (lf 3162391))) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120623157) (lf 1008918474770874444) (lf 8120623157) (lf 8120623157)) (node (lf 53332690001951) (lf 972891878654083092) (lf 53332690001951) (lf 53332690001951)) (lf 3227973)) (node (node (lf 10805829783) (lf 1026919677798449204) (lf 10805829783) (lf 10805829783)) (node (lf 55530236715075) (lf 76974068629516) (lf 55530236715075) (lf 55530236715075)) (node (lf 130857656139946) (lf 972888580521803802) (lf 130857656139946) (lf 130857656139946)) (lf 3482023))) (node (node (node (lf 352267) (lf 16107233392) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 9371864826031473524794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 7674638242969750470664) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 7453277332776530870314) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7674638256168252833928) (lf 8265123215508996046876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 797232803100295312) (lf 128657893703776) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 7674638245168773726220) (lf 119311307415701) (lf 119311307415701)) (lf 3178785)) (node (node (lf 118757994430600) (lf 11543560236) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911211163) (lf 9371954912317672259668) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101264080) (lf 747680007824130070) (lf 15101264080) (lf 15101264080)) (lf 3375445)) (node (node (lf 15100813471) (lf 981883682867068980) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276964839618) (lf 891803993939427366) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110621361574202983892762670) (lf 8781505950983259668512) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 11274616839) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 116560447045686) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661570228358) (lf 118761215451216) (lf 117661570228358) (lf 117661570228358)) (node (lf 132507191877809) (lf 93464796938276) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7527046286980976582794) (lf 119856096395354) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 1144016568390189114) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750395977) (lf 118756383375368) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 891809489551409200) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 112161460944936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 112158239719496) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 7453160227091591118868) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3440941)) (node (node (lf 18143888236565) (lf 9371954890327439704108) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 1144031961552978006) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603345245797105700) (lf 118757322899478) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 12214255627) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360931) (lf 7896161326730020814902) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509478091) (lf 7453160220494521352200) (lf 129206509478091) (lf 129206509478091)) (node (lf 679987) (lf 118761215098916) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 92369446043676) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 128656551526476) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 7305604284502109274124) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244301) (lf 891817186132803646) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 9371909852132142661672) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 139646433280072) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388194831515674) (lf 7453250299084138692628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391803)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 1053967665184194660) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1867944) (lf 7453277323980437848090) (lf 1867944) (lf 1867944)) (lf 3506535))) (node (node (node (lf 1630343) (lf 14362435670) (lf 1630343) (lf 1630343)) (node (lf 3288670217) (lf 112162668904506) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920055308) (lf 74773099216904) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147479) (lf 7453376409769309945894) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 10469818396) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 128657222615126) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 936825693676011532) (lf 14430134419) (lf 14430134419)) (node (lf 3293463) (lf 972891881875308612) (lf 3293463) (lf 3293463))) (node (node (lf 10805764233) (lf 102266124582956) (lf 10805764233) (lf 10805764233)) (node (lf 171531867439156) (lf 9371999943915899535436) (lf 171531867439156) (lf 171531867439156)) (node (lf 69825364451407) (lf 972862191973908502) (lf 69825364451407) (lf 69825364451407)) (lf 3342663)) (node (node (lf 12819095703) (lf 8412634130898297126964) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 936825696562053132) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 1071975468905644058) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 1400971) (lf 1138808) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 954865383637680186) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 7453340364479616499720) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 972881984525680682) (lf 1007675) (lf 1007675))) (node (node (lf 5570256915) (lf 9371954881531346681884) (lf 5570256915) (lf 5570256915)) (node (lf 1080961229026295952) (lf 15301656676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118761551593620) (lf 7453340366678639755276) (lf 118761551593620) (lf 118761551593620)) (lf 3293473)) (node (node (lf 50031738740763) (lf 954857684640268332) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532077) (lf 1144030862041202772) (lf 1532077) (lf 1532077)) (node (lf 123709555343520) (lf 7453277321781414592534) (lf 123709555343520) (lf 123709555343520)) (lf 3490133)) (node (node (lf 15100813457) (lf 1026919679140855860) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 909820591069544490) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735759) (lf 7453376406470775062560) (lf 140203907735759) (lf 140203907735759)) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 1053941276905127988) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 909831586185822270) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144046262788374702) (lf 8781559994178788212768) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 81000833945388945089052676) (lf 9060679752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 8265123232001670463546) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 972885280778911752) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529118) (lf 118758665076778) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111059) (lf 1080949680529866780) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 15704342630) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 7305793435686459179020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162407)) (node (node (lf 120407060603027) (lf 7896161321232462676012) (lf 120407060603027) (lf 120407060603027)) (node (lf 102266662387868) (lf 981902374564741206) (lf 102266662387868) (lf 102266662387868)) (node (lf 7181492323) (lf 972881983183503382) (lf 7181492323) (lf 7181492323)) (lf 3490135))) (node (node (node (lf 1335443) (lf 11543863340) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 12214648886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 5903588682303826657288) (lf 44535120437257) (lf 44535120437257)) (node (lf 958547) (lf 909831583300042788) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 131950724382822) (lf 647185) (lf 647185)) (node (lf 11879686285) (lf 15033172040) (lf 11879686285) (lf 11879686285)) (node (lf 62127843385361) (lf 7453151215494289850380) (lf 62127843385361) (lf 62127843385361)) (node (lf 3293443) (lf 972891880533131312) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170901) (lf 1144030862041055304) (lf 12148170901) (lf 12148170901)) (node (lf 14564384981) (lf 7305604288900155785236) (lf 14564384981) (lf 14564384981)) (lf 3260721)) (node (node (lf 1279039888305635340) (lf 9371999926323713490988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551833775) (lf 1053962167626055770) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808365607) (lf 7453205266386399789082) (lf 61029808365607) (lf 61029808365607)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 981886982677020730) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 963870383869182006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 972862191034384392) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 7453277330577507614758) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 98966515908636) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 6272613637970259607564) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 8781560010671462629438) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 1144006672785391656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 1144046255204073544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410617757850) (lf 855765299369590804) (lf 120410617757850) (lf 120410617757850)) (lf 3211583)) (node (node (lf 2080595991) (lf 12080431156) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 139646433427558) (lf 13624729795) (lf 13624729795)) (node (lf 13355992209000575549482) (lf 855768597904474138) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3506539))) (node (node (node (lf 9740205152082650513412) (lf 15301927012) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96768366002312) (lf 12483084346) (lf 96768366002312) (lf 96768366002312)) (node (lf 114362968260804) (lf 6494019600652427411464) (lf 114362968260804) (lf 114362968260804)) (node (lf 7986798679) (lf 972888581327110182) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 1080949679992668188) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 14630568026) (lf 97318524526761) (lf 97318524526761)) (node (lf 46734814781461) (lf 7453232280287582666764) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277083) (lf 1071975471858434118) (lf 3277083) (lf 3277083))) (node (node (lf 14563844233) (lf 9371783753541599313964) (lf 14563844233) (lf 14563844233)) (node (lf 11585104751532957909034) (lf 963886875335639124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 909809593067274262) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 1297054836638056464) (lf 8412670159695316156468) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111747289283) (lf 909811794976522266) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897071) (lf 6494019613846566944800) (lf 62129856897071) (lf 62129856897071)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 102266795671606) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 104461457145918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144045712696787118) (lf 909818389160312868) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 112710479126669) (lf 981901276328181844) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913990596238000266) (lf 9371954898024021098554) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 891787499318853640) (lf 16040714443) (lf 16040714443)) (node (lf 17114775790) (lf 8781505959779352690736) (lf 17114775790) (lf 17114775790))) (node (node (lf 7748434236364146507923) (lf 774711502937882664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 15704457322) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 972886380558991372) (lf 135804250415303) (lf 135804250415303)) (lf 3309863)) (node (node (lf 120409073868947) (lf 954857687056285740) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 8634103164865969160278) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 7453376400973216923670) (lf 15369789603) (lf 15369789603)) (lf 3473755))) (node (node (node (lf 1089541) (lf 12080021515) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 7453115184498247565320) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 909835981346619428) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 131949449314311) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 16107044936) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 6493929530858903093260) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 7453367415764194721854) (lf 3178761) (lf 3178761))) (node (node (lf 14295474325) (lf 11275272232) (lf 14295474325) (lf 14295474325)) (node (lf 3691405335) (lf 1080983764853276744) (lf 3691405335) (lf 3691405335)) (node (lf 1794139) (lf 6125039689778361270292) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 10805813403) (lf 7896026217641687826484) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196298398) (lf 1026943868396666976) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13208400242012121219110) (lf 909811792090529818) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381))) (node (node (node (lf 73735) (lf 1138760) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 1026920778652483638) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456714) (lf 7674566185375712411656) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991349) (lf 7453340380972290916390) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 9371783744745506291740) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 131955623329876) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 7305631306099873546252) (lf 6107586627) (lf 6107586627)) (node (lf 3195157) (lf 118760007254078) (lf 3195157) (lf 3195157))) (node (node (lf 14429708439) (lf 8412526040109193527340) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220062870) (lf 963882478497087564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701915) (lf 972886381095862292) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 6375596055) (lf 139650057355316) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 909801899371872264) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 972886381498515482) (lf 131407411962027) (lf 131407411962027)) (lf 3342703))) (node (node (node (lf 756683911430455428) (lf 1138790) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831877675) (lf 102262635036730) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968211596) (lf 7231916385199915925512) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114783927) (lf 118758396641318) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 954848890963263516) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 139652607492186) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650685190164) (lf 972870987395973132) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3473693) (lf 118761215213648) (lf 3473693) (lf 3473693))) (node (node (lf 118757994446996) (lf 119858310889516) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819325083) (lf 981901275053113428) (lf 12819325083) (lf 12819325083)) (node (lf 1585320401457250336) (lf 7305658333195195957270) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440973)) (node (node (lf 1297089471455658000) (lf 8412679166894570913844) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 117111747289221) (lf 108859906113572) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291503) (lf 972874287273082912) (lf 69826438291503) (lf 69826438291503)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 1053928084040663068) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 8412553067204515938358) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 936857582399258694) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 202317723467824) (lf 909820588183601188) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6346382602072256233604) (lf 117656804851798) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1053944575440011322) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 909801897828368392) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204243271870) (lf 7453376415266868084784) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46732801187861) (lf 819747499211669544) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 17046683768) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8781559983183671934988) (lf 135804116066455) (lf 135804116066455)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 981879284820557868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732696719070832476190) (lf 1144031961552830550) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1876069) (lf 972888580253368342) (lf 1876069) (lf 1876069)) (lf 3244383))) (node (node (node (lf 4630585349) (lf 98965375615028) (lf 4630585349) (lf 4630585349)) (node (lf 96218610196643) (lf 918834386387435574) (lf 96218610196643) (lf 96218610196643)) (node (lf 99739700883462732043010058) (lf 7453151213295266594824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007667) (lf 118760812396580) (lf 1007667) (lf 1007667))) (node (node (lf 1302667) (lf 139647037456504) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 117661435084876) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 6125012663782550487052) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293449) (lf 7453376422963449479230) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 954855488033030184) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986405415) (lf 128649974825032) (lf 7986405415) (lf 7986405415)) (node (lf 12765696389844703002698) (lf 972865490374623252) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277113)) (node (node (lf 10805813389) (lf 837768494790950964) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 1080987063925211232) (lf 5033730115) (lf 5033730115)) (node (lf 16175112361) (lf 972868789312208922) (lf 16175112361) (lf 16175112361)) (lf 3408231))) (node (node (node (lf 1122439) (lf 14227767307) (lf 1122439) (lf 1122439)) (node (lf 3288670245) (lf 1080963974181027894) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104516) (lf 891787497707962376) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 7305793449980110340134) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 792710503452672012) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 891820484667686980) (lf 3211543) (lf 3211543))) (node (node (lf 10805764245) (lf 7527091331768779194412) (lf 10805764245) (lf 10805764245)) (node (lf 8120623145) (lf 1026932873280389196) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701903) (lf 118757188681748) (lf 69825498701903) (lf 69825498701903)) (lf 3162439)) (node (node (lf 12819112095) (lf 1053941275965325364) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128323) (lf 855760903269236748) (lf 46734412128323) (lf 46734412128323)) (node (lf 130857655943338) (lf 909811793433018394) (lf 130857655943338) (lf 130857655943338)) (lf 3506545))) (node (node (node (lf 614411) (lf 983047) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 8265096210403906191418) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 972874285662470152) (lf 6376005711) (lf 6376005711)) (node (lf 1040507) (lf 972874287944171562) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 8634058096983858167836) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 131956428636256) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118761551708356) (lf 972874285930905612) (lf 118761551708356) (lf 118761551708356)) (lf 3211553)) (node (node (lf 1269787) (lf 128654404042796) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1026937271326900308) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101264032) (lf 6494019608349008805910) (lf 15101264032) (lf 15101264032)) (lf 3391829)) (node (node (lf 10805813393) (lf 8412724202890844700724) (lf 10805813393) (lf 10805813393)) (node (lf 954875284410613892) (lf 909818392046288934) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203907735787) (lf 7305793446681575456800) (lf 140203907735787) (lf 140203907735787)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 11275395112) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 117659958689846) (lf 55528357404677) (lf 55528357404677)) (node (lf 963883583311200390) (lf 14496522334) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16174948529) (lf 891809487940616228) (lf 16174948529) (lf 16174948529))) (node (node (lf 7527046286980775231620) (lf 119856096542810) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 13690830920) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418185) (lf 666609713080860684) (lf 62127843418185) (lf 62127843418185)) (node (lf 3219847) (lf 7674755358550294872112) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645083369476) (lf 116559507521576) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187621) (lf 1026937269984591944) (lf 3557187621) (lf 3557187621)) (node (lf 9076770979996205891734) (lf 972859992816402452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457325)) (node (node (lf 18143888236557) (lf 8634103141776224976940) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 1008926171352268890) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604253569890156580) (lf 720660605190799386) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 8265096208204882935862) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410282221763) (lf 972859992011096072) (lf 120410282221763) (lf 120410282221763)) (node (lf 111830139851395718072385586) (lf 14496284708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433735) (lf 756690507358601244) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 13691191372) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 7453178237092054122508) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3260685) (lf 8781541996272953114686) (lf 3260685) (lf 3260685))) (node (node (lf 10256632915856606773254) (lf 981877085797302312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 1080992560946430024) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7453277320681902964756) (lf 120410684874907) (lf 120410684874907)) (lf 3440955)) (node (node (lf 2214846491) (lf 117659824472116) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 9371999957110039068772) (lf 13356277955) (lf 13356277955)) (node (lf 1966248) (lf 972874286870429722) (lf 1966248) (lf 1966248)) (lf 3359083))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 116560715481146) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 7010510420318724866056) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 972886382303821862) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 128653330300956) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 131955757547606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 118756651335692) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 118760409907268) (lf 3326231) (lf 3326231))) (node (node (lf 14563942551) (lf 7822257251347178405932) (lf 14563942551) (lf 14563942551)) (node (lf 171531867439144) (lf 1080976068808933452) (lf 171531867439144) (lf 171531867439144)) (node (lf 69825364418591) (lf 693636812295585814) (lf 69825364418591) (lf 69825364418591)) (lf 3408201)) (node (node (lf 855771900802187414) (lf 8633995059783214399540) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55531042054213) (lf 118756652048396) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 765699900402073632) (lf 62129856929895) (lf 62129856929895)) (lf 3473779))) (node (node (node (lf 1663115) (lf 17046757502) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 8265105217603160948794) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 7674701293364533772296) (lf 7449731147) (lf 7449731147)) (node (lf 25502367860) (lf 8781505956480817807402) (lf 25502367860) (lf 25502367860))) (node (node (lf 10134659219) (lf 1026906485001322524) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 128658162139236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 7674701295563557027852) (lf 1761367) (lf 1761367)) (lf 3178789)) (node (node (lf 85231410240267290920763402) (lf 1080958476085690412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532061) (lf 1053958869091172436) (lf 1532061) (lf 1532061)) (node (lf 1859683) (lf 972874286601994262) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 1008894837821505680) (lf 9371972909123995729972) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026937276964839556) (lf 909820591472197674) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203907735727) (lf 7674737335355692335136) (lf 140203907735727) (lf 140203907735727)) (lf 3473789))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 9371999930721760002100) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 909831586588475454) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317913600174) (lf 118757993988128) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81000834017446539126980612) (lf 9329115208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 8634058113476532584506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 882780300064096264) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529086) (lf 7231979457584931782704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161207443) (lf 1144000075715772444) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 16107044966) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248573974) (lf 7453367388276404027404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211559)) (node (node (lf 120409073885339) (lf 8043735273822407524396) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 9371927891819419615318) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 855766398881218582) (lf 6913024067) (lf 6913024067)) (lf 3359067))) (node (node (node (lf 1597587) (lf 94567329103916) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 128655075131446) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1477224663142154308) (lf 630578717038575624) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 958515) (lf 118760006991908) (lf 958515) (lf 958515))) (node (node (lf 385055) (lf 9329115238) (lf 385055) (lf 385055)) (node (lf 96768634470540) (lf 15301640264) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709085573325) (lf 972858892767887372) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 118759067729968) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 11275124776) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148162708) (lf 117654589980744) (lf 12148162708) (lf 12148162708)) (node (lf 15101272279) (lf 7453178241490100633620) (lf 15101272279) (lf 15101272279)) (lf 3309873)) (node (node (lf 1279038238836817932) (lf 1080958476622889004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833759) (lf 9371999951612480929882) (lf 140200551833759) (lf 140200551833759)) (node (lf 56631493189671) (lf 972865490777276442) (lf 56631493189671) (lf 56631493189671)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 1053944576715079738) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 981884782378696758) (lf 1384489) (lf 1384489)) (node (lf 129207314768067) (lf 7231844327605877866504) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 972874287675736102) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 810733702887145500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 6493974566855176880140) (lf 5704933443) (lf 5704933443)) (node (lf 3260687) (lf 972891881472655422) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 1053934679835361320) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161190) (lf 139646433427528) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410617757850) (lf 8781505944386189901844) (lf 120410617757850) (lf 120410617757850)) (lf 3244351)) (node (node (lf 4228112411) (lf 128654940913716) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1080992561483350122) (lf 14161600707) (lf 14161600707)) (node (lf 13355992209000575352874) (lf 8781505947684724785178) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3244399))) (node (node (node (lf 9740205152083120300038) (lf 15301959780) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 7305676339897124077576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 909818390502785062) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 85769960620060) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 128657491050586) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650685304900) (lf 972868788372684812) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3293467) (lf 972891882277961802) (lf 3293467) (lf 3293467))) (node (node (lf 14563942537) (lf 11543314476) (lf 14563942537) (lf 14563942537)) (node (lf 11585104751532957909018) (lf 963886876543598676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 118757322424342) (lf 53332689952801) (lf 53332689952801)) (lf 3244363)) (node (node (lf 10625756950164884652048) (lf 954862083894837300) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 909811795379175450) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324327) (lf 7453250305681208459296) (lf 69826438324327) (lf 69826438324327)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 756690508633669660) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 7527109351664846848054) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1071961172771455038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 118758396182564) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 116557293224020) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 1026922977675739194) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 8781541966586139164680) (lf 16040714439) (lf 16040714439)) (node (lf 140204243271870) (lf 7305793455477668479024) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 139653681234026) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 7674755338759085572108) (lf 119311441649815) (lf 119311441649815)) (lf 3326247)) (node (node (lf 6862900449933387776138) (lf 8043744281021662281772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216705583) (lf 1026938370838528086) (lf 69823216705583) (lf 69823216705583)) (node (lf 15772442819) (lf 972886381230080022) (lf 15772442819) (lf 15772442819)) (lf 3490139))) (node (node (node (lf 872488965) (lf 12080734260) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 954863182198407222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174317131) (lf 972854494452875272) (lf 58829174317131) (lf 58829174317131)) (node (lf 974899) (lf 118760543928356) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 131949449314315) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 983112) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 7453160222693544607756) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 7674728344649111994430) (lf 3211529) (lf 3211529))) (node (node (lf 12147925125) (lf 139649252048936) (lf 12147925125) (lf 12147925125)) (node (lf 4228309031) (lf 119854821228616) (lf 4228309031) (lf 4228309031)) (node (lf 52232909905995) (lf 7010483405318030360596) (lf 52232909905995) (lf 52232909905995)) (lf 3522869)) (node (node (lf 10537361557) (lf 819754096281436212) (lf 10537361557) (lf 10537361557)) (node (lf 1144019321196232862) (lf 123153356210272) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13208400238163494748198) (lf 118757590859802) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506533))) (node (node (node (lf 188423) (lf 13691347020) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 100063612026934) (lf 3288670247) (lf 3288670247)) (node (lf 8634058123378647646346) (lf 972865489569316872) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958565) (lf 7674701309857208188966) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 10469572636) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 14228062292) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 7453205258689818394636) (lf 14430150867) (lf 14430150867)) (node (lf 3227925) (lf 1071975471321563198) (lf 3227925) (lf 3227925))) (node (node (lf 14429905047) (lf 8633886968994110799916) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 8855419052257054507084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001999) (lf 7674755343157132083220) (lf 53332690001999) (lf 53332690001999)) (lf 3547567)) (node (node (lf 6375858207) (lf 918833285130944564) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 909801899774525448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 891797394923503642) (lf 131407411765419) (lf 131407411765419)) (lf 3375473))) (node (node (node (lf 106507) (lf 15704580202) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 1144016568389795898) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 7305703361494888349704) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 1071975469710950438) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027071633) (lf 8265105201110486532124) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 125359358771296) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 7305703363693911605260) (lf 119311307530437) (lf 119311307530437)) (node (lf 3490077) (lf 1071975472529522768) (lf 3490077) (lf 3490077))) (node (node (lf 118757323341960) (lf 123156845821996) (lf 118757323341960) (lf 118757323341960)) (node (lf 12550758555) (lf 1008922871609426004) (lf 12550758555) (lf 12550758555)) (node (lf 193520556703776) (lf 7453232285785140805654) (lf 193520556703776) (lf 193520556703776)) (lf 3457357)) (node (node (lf 10805829789) (lf 963869284357554228) (lf 10805829789) (lf 10805829789)) (node (lf 125907840311429) (lf 114357464334372) (lf 125907840311429) (lf 125907840311429)) (node (lf 110620845065368920025317422) (lf 7453340377673756033056) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 85771236081692) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 12214403126) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263053914246) (lf 118760544362566) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175194321) (lf 936842186350477348) (lf 16175194321) (lf 16175194321))) (node (node (lf 7526974222789667537028) (lf 117655797940235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 9371999934020294885434) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 8781559980984648679432) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 7674737344151785357360) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 102265856147496) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 981896874993221704) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 118756651810828) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260715)) (node (node (lf 8043618172539877081226) (lf 9371927868729675431980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732696719070564040734) (lf 1053959968602800214) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 55531981545509) (lf 909809594409762838) (lf 55531981545509) (lf 55531981545509)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 12214255623) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707747) (lf 918834387595395126) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291179273090748661770) (lf 675614713312362504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 111056983244836) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 139647305891960) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 125358016593996) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 6272586616372495335436) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 7674737351848366751806) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283269) (lf 9371900844932887904296) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 131948912361544) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 909808493555646484) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309881)) (node (node (lf 10537312397) (lf 12080185396) (lf 10537312397) (lf 10537312397)) (node (lf 5570617411) (lf 1144037459111116896) (lf 5570617411) (lf 5570617411)) (node (lf 1966308) (lf 7453250302382673575962) (lf 1966308) (lf 1966308)) (lf 3424615))) (node (node (node (lf 1237127) (lf 14228217940) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 1144014369366933558) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104460) (lf 909801896485879816) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523817079) (lf 7453367402570055188518) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 119857237147676) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688749) (lf 125358687682646) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 891789696731217932) (lf 14698602707) (lf 14698602707)) (node (lf 3227927) (lf 8781541999571487998020) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 8412535047308448284716) (lf 10134659209) (lf 10134659209)) (node (lf 8120606761) (lf 112158239932492) (lf 8120606761) (lf 8120606761)) (node (lf 52232909938767) (lf 7010456384819777716246) (lf 52232909938767) (lf 52232909938767)) (lf 3227975)) (node (node (lf 10671579287) (lf 98964100153396) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 909804098395127820) (lf 55531042021443) (lf 55531042021443)) (node (lf 129207784521898) (lf 8781559990880253329434) (lf 129207784521898) (lf 129207784521898)) (lf 3359091))) (node (node (node (lf 1155211) (lf 1106040) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 8634031091878768312378) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 7231979435594699227144) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 7231979454286396899370) (lf 1007723) (lf 1007723))) (node (node (lf 1812111379) (lf 981870488727535644) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 15033368672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551708308) (lf 792710506539778060) (lf 118761551708308) (lf 118761551708308)) (lf 3244321)) (node (node (lf 32437673631771) (lf 11543707692) (lf 32437673631771) (lf 32437673631771)) (node (lf 855786745484361882) (lf 1053958868151615572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101198496) (lf 7453250300183650320406) (lf 15101198496) (lf 15101198496)) (lf 3424597)) (node (node (lf 15100813469) (lf 1008905280631341108) (lf 15100813469) (lf 15100813469)) (node (lf 1026932878448541828) (lf 909818392448942118) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192090831) (lf 7453367399271520305184) (lf 132507192090831) (lf 132507192090831)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 11274616843) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 119858981978166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 130856380227694) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507124760752) (lf 909823886718533668) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 139275) (lf 123154631278688) (lf 139275) (lf 139275)) (node (lf 11879686315) (lf 14227767368) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192781) (lf 6124985642184786214924) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227907) (lf 972888581998198832) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 117659019165736) (lf 10537312403) (lf 10537312403)) (node (lf 3557187605) (lf 116555078336584) (lf 3557187605) (lf 3557187605)) (node (lf 1108004270018969750) (lf 693635708891643924) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178801)) (node (node (lf 15944730714125) (lf 1026915281094344748) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 1026940569861783642) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603345245796859940) (lf 6125039693076896153626) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 100064618807350) (lf 9463472261) (lf 9463472261)) (node (lf 783718705347707014) (lf 954863183406465078) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 129206375243971) (lf 5903651732698609958920) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 7453250308979743342630) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 94568469331996) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 139651667968076) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 972862191302819852) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3293453) (lf 7674755366246876266558) (lf 3293453) (lf 3293453))) (node (node (lf 10256777031044682629126) (lf 9371927866530652176424) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 128650914381896) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698561738) (lf 7231979442191768993812) (lf 14698561738) (lf 14698561738)) (lf 3473723)) (node (node (lf 2214846487) (lf 119858847760436) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1080989262948466788) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 7231979445490303877146) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 9740061023700435124228) (lf 14630871130) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879653543) (lf 119859250413626) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 7305658325498614562824) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 891803991993270310) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 131951865233436) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 14362280022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 76972122472460) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 1071964470836445252) (lf 3162395) (lf 3162395))) (node (node (lf 14563860617) (lf 8043618180232095678508) (lf 14563860617) (lf 14563860617)) (node (lf 1531963) (lf 1144026463994839116) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 7453205264187376533526) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424585)) (node (node (lf 1318945) (lf 918833288083767348) (lf 1318945) (lf 1318945)) (node (lf 46734143692805) (lf 891795197846405142) (lf 46734143692805) (lf 46734143692805)) (node (lf 69826572574827) (lf 909815090625413152) (lf 69826572574827) (lf 69826572574827)) (lf 3506547))) (node (node (node (lf 1155085) (lf 17046790270) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 8855401027962940342330) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 972881982243979272) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 7453367404769078444074) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 85769960865820) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 131956697071716) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 972881982512414732) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 94566053642284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482925) (lf 9371999948313946046548) (lf 1482925) (lf 1482925)) (node (lf 6913040483) (lf 7305766419586253045782) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 1335331) (lf 1053941275965571124) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 909823889604427824) (lf 1630279) (lf 1630279)) (node (lf 140203773485263) (lf 8781541979780278698016) (lf 140203773485263) (lf 140203773485263)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p32831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae40e38d7718d209447cc50638dca09da830c4d70a8940162fa86928dcb40143724fc7855e096c06a902d1f8e1d2e3cc874a9f3303547cc4747857201440e3902d0e8e3e1282cc24f20b1417e7268e8918f6360415680d504a241760e2905b86663e623a3c7090fc61d1a82cc25318e1415e82a8543143d415619783311add414e0e58f98931f15444c750518fe21b7a827c48908d1413607a813ca097009c00983f89f5f03d47d7504981d201b602a806ca08f03fc015504583a6031a821c14702193e967d282769e1b01ec78640a981ba11d405446c78d8e02a2811c051204541060788487018d40fe3aa86ac9e8b01347a2503d85663e123b2c7f30ec9113603e844c85df0bbc0634fb781523edc09f445180fa114281dc0590582031a0a2c1c700e203e419c8144a07309dc003817c8b83170478750378bba2d0281ac02f010d3d1612882e11e8a3e12362c0a90d8a1ac403146a5809a00cc10186a504ed40ce026813e8d831b040545027a04e02a23ecc7f90fb218f2818c61d05f540be026824d0066017a816c361072540ae35887229f3301347e387990e1a08bc00380031f313f1e02686b50db63f1a814c0a9072e409e36387498f921d22350c6a103d5409614882f2a04703e40e2807306c20ce40be900f20433eec371501f8f321c6280ec1db068d40660e3807120311d4e3f187528eb71d343ad501b8c320bea80cc39302fa1d2c3cc86e68d871b0c05446cd8d9a046280bcfdf03c9404e02680cb2025405605782f2a027020c03090118d621aea807c0f9027909c61b08270a01b13242a48536a0170b0c1d7500980e609c2803c1d9069d1cee3fc873aa00b1f2438b50038e321e6435f5001822a2b2a352c719001a1e643524fff858208f27fec67d0fce1fe43fb46ab8d561dea7fdc8070f131fe43c44ff99f761c523f4c7eb0fd11b2636480a89fef1e143d2880c8eeb1fe43ba4f438e223d0c16e4ff584720d1a7f9c4ad0c3d1a2633085510d113fc6182838d06cd3fbe0708fb0900720144018f708d9b1b343f986ae9fdb12240634feb8642087a7f4c0df0d311f4605780b50fa13f9e02886c70e1602a42f582329fcb09cc7d2c0a91f4a1c4a7f1c7f10e213f863f187089fbf1bdc358c7e30d613f6e02882511fb5051602780a91f6e05127eec71f05c11ce640287389fb700c402f46b98fe61ae2787c63d0cfa3c3c3eb4fd98d123f5e33e8f0f10053f5678087a69fa7166c7c8c63d1f221e9a7e8c07300a208147e582730e0e1d663f987128d4f01447e542df819e0a6416f469980ee00fc04a40058e0a1c3434c86a70d5a1d640024fcf8d8a02a2002c00500c51d5e3f187569f9b1c9c16f4fcb840a08c27e4c0f91f693f1e02f800102793f1604182dd0d723f0e3f987209f8301f47dfc485018d3ef67db80a89f6b3ed40544fbb8fc61b5a7dcc0d91f053ede36b87e30d893ed63638fb39e8204f2393c6a70e4d0016002840e9f6301dc0d987d09f5f013c1908359027a1cc4369c7f10da51a76027869c9f03017c0548f810d593eb63e486e49f2b3e543824fab838a04f27d4c7f10e093e9e3f986e08eab1fc43aa4fa58fe61b0a7d1c6f303cd3e8603982ab01b23e727cfc051049e08bc0f287050fe21bca7cec1e501521a867c086f2832701e40c9469d81f202a436086c30d8a1a6434e86a10de61b8436b81e702fe152409f4f9b8db21f243854f99827a017c7cbc6d31f2b1fc43564f938fe61b327c8c8050fad3e1e03d8f869f1f080c7c6c3210076087a7c5c6a70e193e2640387bf8ff21efa7c3c2c905153e16102822e9f070b74054871f1f031fc436047d1808a0252354c6a90fa13dfe32b86871efb3c0c3394f7b80863c721d6c49308c9065e03c819687570eb406083aa9ef3030c1d74f7789423d2a104c2090416192a355c6ab0fdd3dd60a7834a9ee719643394f718cae3d8a7accf590e711ca63fc87289edf11042344f6d81de07f27b4c665080e14022b6c67d0ada3da43fb4f6b8ad21dd47b4c7f90f3d3d9e26785251ecb04b427b4f638cea1a227b0c4071dc91f6e3ed863c9ebf12c430f46eb8dd61dde3f587768e831e3c3d287409ebb1dcc3c3c8050f0d3d6e3c38f59900a1f927abc0ed05e53d5628087730eff20143bf472b8fd61caa144c20f05960a227a9c2c9050d3d4616382889e9f0fac2324f4d888211927a5c673097f15a43f487eb0f4112d625a80b3097d3d2632884c309cd3d1e009802707e93d163828f438fe21c7a7a0c7c90db13cfe05c80bf00553cf6327859f1e7719f43d587eb0ff5146628c8f3980b6122c20b441580b6122c20a4f3786f62a6279ac10309c13cce31f86450a353cc61bd8a809e5f2edc3358b888f231fc43c84f2d815a02ec0fe4f2b92ee0dec5344f29818207f2793c0ed05f13c96162860a8a3f147c32085189e473c8428c4f1980fa0efc78c4f21890e3c7e02d83bd082d3c7602a80eb00d93c6e02a8487082d3c6622e848508913c5e24384149e2b19e42188f138a6a3c4633e87871e1f20143fa4f0d85960a2a785c207050d171e33c84310b8d3c263f387a98ff21ea2783c67d0e3a1f4c3fe4f058cf210c429d4f038fca3c0640288029dff042c0c84efd89a613540154efb840e0b1c1224ef98cf2152426485349def126c77946738c9a19ca77ac49d09422d4a779c407084d) (ReplayFast.packedGroup 6 0xc8a276c65109d913ae32884ea89d31944274427780e609da342c6750d090d9633d83648a7719e429d45378cf214da1b4c67b06d10d9e33d836689cf194427346878cea1a1a13ac07304e9167e327859e8b33193c2cc459b8c9e166a3dbc7eb0fb51eae3f587b68f071fac3c1475f8fd61d7a3d2c7eb0f551dae3fc87f48e9f1fe43b546e98ff21ba234fc7e30d3d1cce3f187328e031f8c38046cf8fc61b3a360c7f10d811a5e3f886968e871d3c3a1472f8e9e1cba378c74f0de11e8e3d287a28f1f1e943c747858f4a1e123bdc7a50ef51dc63d287708ec71e943b146ef8f4a1bba1ddc7d307751f0e3e987c28f731f4c3dc476f8fa61dba3b0c7d30ec11eb63e987ac8d47201435147bd900a1ef23d9c8050f651d363a687cc8f371d343cd47998f321f2a39bc7990e6d1c0e3cc87028f2f1f243cb47358f921cd237cc7c90df11a6e3f9869a8dff1fcc37f467d900219f23fbc7ff0cf91fd63fb867c8fc31fd433e47df8ffa19f23eec7fb0cf918f63f0863c8faf1f7c31e47518fba18f2351c7d70c790eee3a883ba801b1a8c006469f8d3e003234dc69b00191a5e34b800c9e87034c0268f429f570d840e382b507253e7e02681bd01aa0944018819b1e853e56028903c9f0b03e40278faa9ea706f47ca4f5180b23ffa78bc67920191a2633a8688851301ec1444f0b80f63d4277fc07b1ea53bee02d8f16889301f4224409d80ee027204cc077013108f602c823c889701f4225444f80fa113a122c0590489090602c8240847f016411f424380b2090a147c07b051d0a1e03d8286851701ec1454e8980f63c2a146c07b0519105e02d841682a7015c0a9409780ee025a04ac0770129026e03b809a980f01e477f419180f206420c7c079031d065603c81948833016c20c441b80b6106a20ac3c508291c4602c8efa8d330b447f645578aae1a647268e890e2237bc6e08e79180e30147cf8c7b0dbe1c166a081591d811b7e12880d9037a081403882ad00a203dc0cd80311fb61ab43f886970dbe1c140068f851f293e7e74487111bde03646e081bd1cf2081403882ad02ae35040cd81e50df21f2438b8f9e8e2337040aa8d411cf208140388e89055a056c63d80d51fb61ab43f887111f3f09cc1498e249f0b05fc7e58f850b0e13341b186671e1d3d0e80b805e8e8b3d0c1394709986a067c61646998d321d146dd8e451ce601c41b082b9040a1c227cac07101ee066c0be47458d32155c3a28db71c7e31a40e38f951bce3e7c816cd3b1f8705647414fb38b1e00aa7cfc0d50336405c7ed4f959c7e094406a8051055e055469d832f1fb61ab43f8870520d51c763e9871c8e8b1a642ab87451f2a3ecc6218f9f1a4e05646e94fb3840a01cc15783610e1309dc38a87e30e113e561578c611b66378406a81c706c23e5469c81591cc93e7e06a820500e60abc7ed86ad0fe21c4413982931b593e560cd870c8e8b01cc15786990aae1d1410281551f661f8c38a827706c2310c69387471f2a3e7a7d9c2af0e131c247cfc051065e41647c2474781aa3f6a3a2c2af0d32155c6308db3009a03541b081551a72096c018805f0d5a1fc438890268d331a646dd8e451ce60ae4389c071040a0d8413b87130fe61d140e3832f20591a662ab86990e8e056c6f380d91b6e071c157832f02ae34ec0cd905f1f3d1d1e1578073040a056c7d98747197a369414a82730e261fcc390824f1f85403e807819d03363292807cccf033e34ca7e1c2af0e313ece1028051055e1d1c6d281c101b20cbc8344747840a01cc02882af06c209dc38a87e30e120cbc807471981b20b72373c32f0e8d1b6603981c706c2418c0be4699855e38fc6d98073038e0d840ad8de101b21a646728295033a09d438c87990d7e1b9c836469981b20d840e382af01be1b64148869903321c3637081e48deb159c73346e180e61be437a87c90fe61c5c37090388db30abc1b080d9038e01cc13a87130fe61bd40ab81e5033634e2350cfc30e25155e2ab86a11c9a3a2473c8d811b8203e40e282ad00a20ccc1278f851f661c2a350c6a11b7639147398d7b00e2071c1b082b9040a0ce483246a18d421c3436c82af00e6081483390531ab141b6041800102f9419e102807300a20abc19c906d067208140398051055e0d848338276a0db32f414a827320cf419c38a470d855e38fc6d98d6f19ca01cc0e3836101f20a5413a87190f321b9c0be819d033e37840b08d388d431a8438686d99b6e35dc19c8f990db21f243858051055e093c835c22f20bf080470a470d855e417c6ac81cb06721c3483580d91b4941ae19c81cb040a0144157870d1b4a41a67d890678fc61c248074fb180e6037c37b871503ca09cc0cc82910d311c36102807300a2037c1278f850e1a1c243cc87e30db61c5409e827301ea0a447d88d26a0bf081403982af20a70d8413b87150fc61c2402882af20aa403e1278f849f33071c0288339201d1a863508db28daf059c73246a19ade013c0e38e3f06c20abc81387150fc61b5c82a900e8aaf155c82f8dc0815302a42b386a08aaf3e647228e3f18c236cc6b790550aad409e03982771f8f080c7064557838e3f1a1ccc5590aae409c1cc4f99a0aa0ae47cc8c431b76356406a825120a53e6615c8071038e3e641b0820520cb09dc38987f30e8a40b27cccf991ce5107602d841c9f33)) (q (ReplayFast.packedGroup 6 0x35ec1028071056601446008bff1c3e032405280d701963a7467880770d323a8c8548e950b521f4c35382910e0e1c3c7f787590e9a34f413b85ef0be603dc01883630d360ee41db8ea10c2a1a0485ec6a90ea142a6243841b0a1f143c74f4e1f840a0acc8548cf1005e017c3568fe304e60a5c70f50a983b6015c10282b300a23a84070807700e2072485e846f090642a285ec6c30d821d64356827300be0a440188fef1a7942ee018805ea173120c750469983b6015c34c50a58dbe391485286df1ce639146dd906f1af6057c74f50b788de120485450a58496387a806c2971fb53ce601d8bd986420462402d03507f11b7e80686df1b6e2f646f38f3918d20ab412780d920ba2012851c46321453ce66db8de7055a093c79c90b31aee057c7415079a15e0d9279cc1bd01b21b6c36987270de60b740f28291033206747f48cea97b3403436f824f1b6e0ab479c80d517b231a2400c6db1f16200279cd00d0dbe36dc79c824f18d20ab482e90399aee0574741503387761d42809c5890bad39fe0388051005a0114023805f1a76385473f86af01ee08041908f930dfe1a6c08e8ff187ae08927cfc08302321b3c35d4f39a01a1b7c1278db7055a2f665ec8f39038a1d1279cc1611a7603dc400870b1e8204f43a24bd986661d160ad8d768dbf403410286df052a033c039824f0e891b7e80686df17b2036412790391b593b9e38a83331e712f6636f8da5201a093c5ec8c43206636b25ecc1611a4e093c7f88dac8dbf40342ab90791dce093c5ec8bd721023e7c61686df194a05646884f9f849e42040ed81bd03be3e7c7d0c157201d3e7e12780d9055a01447d081e50dee1bec3798fe10e4e1a9c17085e31a2a0b4484e4ee7a0f240342ab9013216e09440de80d9040a01cc8198f9f21721d14148909501ca3b9c8528d6502b23ba2773cd9302b23b9a84ac04521293f7e7ef81e6a17309448374f9f84a240cc7cf8d36a14b03642b390a4a16f093c0de906f1876015c0ed90b7033630d40ac8c92a14b42940f55083a1063e5285bc24f00ee036415680511f42079423786f70df63f8439386a705c2178c64b82d1018e039464a84751921421677584831dd1404e83c900d210a42dc127901302ae0a4c6b250b7a01a093c837900ca16b3eec859c3331f094216806824f2109417e14b905ea13f0c0c1b2440b840a014402f86ad0da63ea436086970fc61a9c23783b109fa102c84f500da01a38fa748c0e505660814028802d006a3a442318099052209cc3e987150eb21ac43618f2100ce101474a50b1806206f403880d70566014402f86ad21561b02857c7390fc142b601483f6a15711d475050a9818e0b44751463d8e8618f2842d079201a404c149908502be38d2809c0d9202540862a7854b027e40840bf50a788ea3252852c0af01620aac84e86f2a11b42341d45079a01a093c83c50a385220262850c6ad213b081484e509f883a342a84ecfa91fc6426e117906704ed42661489095836e0252372c17d0dca09da83cd09520f240cc6ef5095a0f242548065097891e3c7a84ad033212741bc6b2815d1c69424679c8714a11f0eac1d4866b211b0b44346508782aa329283cd00d20f2312c6ef906f1fe2357c0ab8d32a0f340348439078a11717c464b5079a0f241f461a508782c2421c8065089a0de364a843c15b210b41bc6b28ff11a35420e385873506b142068378caea0ff00dc0cf8082a0fb05548378c3aa0f741bc6af50799fe2315a83bc1b5012941d614881b51fd141ce79d859ca0e3346c837c33320db3e547cd8f84a02708140398744a01b404c806506b8f0a1f5a834c0df00d9419e194835f07513d0e0de819b00623d0a832c3bd07ed418e072905388c60262816c203006640b2806d00d20a5417e01c82030106400c13950539bc2036481c8e0ca09b0a440cc8fe8a07301cc1499038a0833e141a88118a07b058c732503984061d1281ac3c30782192a7cbc05f1f2e3e12806d00d18c2096c8068c611c1a40ce06a82ab00660a4c101902d84e61c54358805ea02f19ac346500da01a404e12a8e0ca01b058469c8ff11c193ffe33f85f11cd13fc615582931fcf00ec7edc203064209cc10f87010e293f667eb86849fa3067c1a64fcb8fee3f163d185688fff0ab412480cf00720a643ff4f7f8ee21fda7a2c4c507b2139a79ccfe11f2920167cf902d1aed200682f822e8e0b1c146c04393872609da1a6c0f70db10d161a2864306990e4e38b8749072502a606e80a88733073c1cc469d83921a723a2c2ab0e891ffe0378fc48ffb19d47ec47fb85763f9a352c0730d491fe61568f44800b014c00247f5878a3ce236cc2b50db109c60398270828b0ae40a247f380de404a3f8c1bf20991fae02d90408fc706fc81947db80de40d23e9c2b31fa11f3633d8ff08f9719d47bf4063809a018a02fc04d00bd0196026806480c301340304067809a019a2e4c6770b91171633b85c48b8719dc2e145398cf214e229ac6790a691676327859c82fb01c40be422f80a208ba043c06f010d0226037808884e701cc139417f80e205fa207c053081d020e0378082886f01d421b440d80a61032208c05308210606038818084670144119423180a208c209fc04f027d050602781408287013c0a1413d809e04f221ac0750869021603780848f93127c22a43238ca6) (ReplayFast.packedGroup 6 0x3ee03082b3040a01cc02880fb0a1e0adc36f81810566417c71282051fa2408c5ec815717e91b7e03f82b3040a06748078c4b1bde0d8413b87151f763e640ab8d5e8a1f0814386850f18f63f4481186de8a1f0acc82f8e25040a3f44811850e8e1b01fc1598205033e152c63d870906c209dc38a8fbb1f32055461d454b8a9605846a0454b856608141b082770e2a3eec7cc850f82b6058468d40fb80c20acc102807300a203ec28782b70e1a060663d8c4b06c21b8413b81e70e2e1d647d686c30302152c64a470d98c233ec3868cce98c30edc01f8bf784c601b25fac70d1a652f663868d5e8a1f03ec03082050a1e31ec36c902301ee1b7e61d81551869143e07d80610a1e33ec81186de8a1f06d428747e3a0de1d26123806c872b3eec0ad81448727081436c902301ee056c68d40fb876e0184159820500e6014407d87e3056e0e4c63d836104ee1c5c3ac87490d8611bc64a84750906324464b861b0c1619fc1ca4393856608141c98199056608147f4829104e61c547dd8bd91bde066c6a0815702892f660cc8fe9052200fc0368205056609cc38a8fe1048e1fce1978f948fc703ec0cc80610566081403980510a1e31ec6168361038e01dc13b87150eb23eec3618f9908de30ec371c0572089143e03082b3040a143c67d836104ee1c547dd8f990dbf056c657450f856608147f4829104e61c547dd8fe102b605147cc90551aca0f5e1258f94828b42cc6c040fb833201841db814501f630b41ccc2a504d103ee159820501f60e4e67d900f06c209dc38a8fbb1f32055c65740fb833203ea15bc1c7037a37ba134c1991fd202546258045033630d20a2c3b7058a0acc102807300a2051463d8c97192a0d840e384831f4905161db82c5056601cc028815b068a03ec67d8d151a2632bc1b0905520ae120c1cc814481f73fa401f82e500d9029e1b081c7065e0e4a030c3b717ea36cc5fb8e3f0a1e31841eb8ce5005e032c37182c30dbe029c6f081bd0fc60adc05980f11cc62f6403087f30d5a1acc13490510df205f40c081e701f6159c7894bd9884a108c72b8f1f1cb50ade15b8e69037a032c0178bf717ea35ec35686af0d66414435c86f90106079c148826905f205f40c087e10c3603ec3c38e630ace14d2053c3b71b6638fc2878c6107ae339437186df0586032c01780ed17b21f8c05382b71cd235ec35686af20a21ae4041826902fa03e40aa8d6e8fc738fc28783d70fc633925ecc0ed1b66318436f82c3019600bc69c80f70fc6029c15b8e6917b235ee02f824720351f8e6d987e318c12f6635686af20a21ae40be826901051f8e36f80cb0fc51b8e2878c6107ae33940658e3f1c9a0ad437187e3a0be383237ac0c5096d1b8e6d983d719ca1b7e0ce819f0dbe37821ebc50f18c20f5c12c8e0c87af0edc07180770a1e31846d98e3f07ae378406986e317b2393416186f50066383237ac0d3037a0134038805f0d5a1acc35886d320a21be40f386f51ade03e43f1817f0a92399a37ac05703b6031c2378fcf056e39a434c86f51cc52f6600386ad00be000400186d8800f0d8415a90511fc6387c00382768dc7038c0cc819b1a720114352c2a501290f5e1db80e30a1e318471f8db31bd61a9472682c303aa383401983d70146035c73186e3036635ec69c46e38dc607f21ebc05f0d5e3e4c1eb81b31a7203dc5ec46a58d4a06cc69c80f71f8e1b6270fc361038e05f26f5c3b701c6143c6308e3f1b66066470686a51c9a07540fe83d701ae398c371c5711cc90f5e0198203009a017c1eb86dfa07a34e21ebc6af0dfe3e4c356807101ee0c8434b821f044a047414883d70dc51a966308e0d0066038c15a8361204e1c5435880650dbe409c38a87010066080c07b83211fb61a94112829107a61b8e04a80471cad143e1db8e3f01d2143c6f58ce51b661b8c6f0819d019a1c3472682c31c1a0334123905f056e406c734470d856a0d8438646e399ca091c0748e3f02c234e407b8037033e387c72682c303aa0bcc17d82910c1e056c6b781c51c8a1aec37187c7010605f405180a501a20d7c73183af0c363ffa722c0f70d9e3eec8204e1f9f8e3f426f5c50f048e0edc36bc0e9007e01b235ec6bd0da31be40f2450f876e36cc71f86d71bc2143c3688e4c9b7706dc7f44d7b9fb60a4430e82f88da338346dd8deb1af6080c07b803b06423ce436586d120a21c0c7a98269043d37ae1618d7b01d200ec7ed829104c60bca6ddc19b1af734e40b28e648a1f0ad41b0850f19ca0674066870c8a1f0d8415a8d7b0a1e34e40ab8d6f20aa03e480c450f8a1e38326bdc361056a066c8138d391a7b1c5c0ab874920aa3eaa386c1bd0e1933c601b900c98e317dc0634c01a0ea3f6a36fcd390aaf0a947f7450f84060ad407b803b0db241347ed43b78dbe36ec0388e731c8a0acc0288557214a31c482c906f1af6076c1db8deb037a034c2878cf1005e067402f86ad0d5e1acc36086b90df24274237808503ce02c42298565092a12dc74e450f8a1e039474e90b11a7a056474f450f80ee034c0de81db00ae01c415980510a1e3a5485b86c10d5a017c0338e9108463a72287c07701a606f403882b300a2143c74e8e910d32017c75186ad21721b02287c0d3037a076c03882b300a242c48558d3d0d9203f47c58f950652143c0a94bff81fa054a1dbce7320de))) (q (q (ReplayFast.packedGroup 6 0x9cc71986b71c71001e0008007076e01840bb8dc104a632f4017805f0d5a3ea43f941779b8205dc12981e7056f1ab48178dac83cf0acc1028fa91fc63e541c5827682ef37040bb8da504a6038c1598205065e3e54383870b1f161d6437c86b504e6079402f8291033200b404a41779b820acc1028253065e3e543838f8b0eb21ad4139805f052200c47f78d26810b19ac3484007800201841db800701c603b40428def04a641bc7a18704810b0adc159820506c209dc1298034800f00040308253000d019e6578fd11a35001e00080610566081403381c7000e33ec017805f0d5a3f8c13982971c49001e0e382b7056608140038fef1a8203dc018805f0d5a1abc7f18f9304ee05dc79c8e2480cf0edc030800105ee0acc102807300a2143c01a82770cf60d841b18c0519f600bc02f86ad0d5e1acc7d486c10d723e4c37c8f950d4e11bc33380671a8205546f7819d010a079c2298565092a3afc30e84ba80cf41442044035856601cc02887150eb21ac47f086c300be019c353846f006a00bc2028d071e3e342a287c3b700c2000417b82b30a1e001c3648def1e8642546a046c980ee015c159807300a2074c7f78d410062017c35686c108de031c1628ec509063b0a287c2b3040a01cc028836104ee1c543ac86b11fc21b0c817805f00ce1a9c2378035080a38ac78f8e2c881303dc0cf869702fe021408d8587081213341ea903285ef0acc10282f71b020d8413b87150d6240bc6b242f785664172003c291205a3892000c061076e00040038c430a1e0bdc6ac81db01d20b0c159820504c60bcc14882730e2a3f847ca83290d7b0dec1d4469d8bfe1a3217bc2f70a1f092c6d642f785ee07346ea42f7856601cc02882f70a1e36941998f950e163e2c7a086f90d92050c0f3854f1ba9143e07480550586075407d846f018e01dc65e83330a1d0bde074819905ee32f435e81d51b4a068469380410d391af60cc82f7197a03a402a82c301f611bc06380110d3b0ccc38b8dac85ef0acc1028fe905223b9c139400785860acc102807300a2001c05780e901da03c46258c91037a0bdc12390a70d861b243ac879904ee09cc1af8291075e0bd433f860f0c32422a17bc1bd214e03ea003c2c3056608140398051000e1a7462581bd05ee091c17982fb0522186430e8273192e324435bc75908ee1b0a17bc0070d3a312c15982f71876076c02b82c30d6e30b40ce905f18ad1ade0de86b68d3b001c17b83979876057464942f785860acc102807300a20714859906f0daa3d0412387590d8e09cc14882f70c32187464b84771921001e16182b3000e01fc37083970d3a417c3a581570d7a06f46ef46bd8566417c1238ddf1a6e00dc35e902501051d2e6ef81bd03b60154161874a8d3b01fc7d043978dc20acc1cb87e320be359407c82b300e6377c71b90b30d3a40843698fa28ff741bc6b247e380fe06748078d5f00821f8a370c15b05860acc10286e1048e0584179829104e61c5480f8fbb0d7e41fc3f8d0b31a351b86159826920be00346b24269833e05848384007800e09a43708399000e1b8466781bd03b601541618fa10e970eec0ab81b904c6203a37dc5f50ba91b860ed805505860acc102807300a201dc063846f0dc2091c2f881bd0d92407c81282728dc31b840de81c91c051b8602a81db05861ade03b83ba84d309a4840839984963362134c397073209a426385f1056601cc35b869d01f240840f390b50ded1ade1258e368be3092c6ef426985660814134829104e61c547dd90b3098f092c6b24399872e0b0c159820500e601441cc906f1abe365c2638fcf0d921b1c7f0901f0f321be47ca827704e6079c194835f0522159c1d582f9211219fc307861b0be23662263cd970586120c23a8d992112186c1ebc2a505f10eee063846f01f50e5e0de81c51abd001e0ad800683030df41d740fb8566081403980511f9e1b247f0901f2135001e0ea82c30566001c0cc800d195e06cc68d8d6501ee092c79c909d0d9500360ea82c3056608140e280f90dca0d7c1d4832920da00347c2400783aa0b0c1598161000e32bc68d8fe91aca0a441258fe6800f0acc1028051038a001c84090b3001b091c36a82f30eb20a44139400780aa01cc03b8fe9018e0a442378fe480030184159820500e601441db800d01d2038c07680f1188631ec6258c2d056e32441b0819d0dc21b9413b800703ce00043ac86b70d861254042400d80c20acc102807300a20edc07d8dc1188606046d281c107ae32f40068d5907760cbc0f286fb0de61be43a586c1072e11bc33f87fb1bae186479243bb8342055c693400d87ae32f40c08da503822f9c5f282b3040a01cc028833917ea349c01b81a10fe203d436a86db1e82003435c8f931f161b1c042811b04660f54263858708120eec3ef4bf582ca374a38bc2b3040a0a5c13987151fc21d247ca43d7830236940e082b3040a3ec47f083d71b590466159820500a21fc401d80f50daa1b6c7c987591f16046413982151f290f5e19783d68303060438b8bd9065e06cc6938199039603d409e86d51f263ce46d6418183021c5e65e871717b3056c6ac47178672072c287c50f0dbf0584693450f856608140398051006e03d409e86d50db63d0434d8f8b0d8e0ec4119846f0812105c6e54181856608147f48dad0522092c139832f2121) (ReplayFast.packedGroup 6 0x1a643f58e051bf616a435387d30e0e0a4434d83b31bee011c82941198586035c10280a30192075484e86ad0d961bf408c803100ca079c84982c303aa028c84e803101ee1b2c02e826903323ce2134c1d5058601dc05180c903fa15c40b782f7094e102c04d41e781ee38cc01a83211fb6066408e822505220f7404a80471db104660ea82c300ee353c3f5906f1a6e352c68d80330d3201946a884210b5235243e980472145022681a83f480cf000400680d701a60184102809f014601440338def1a6638041b080f7006209dc38a86b11fc21a7c1d88ddf049a01943538403014e37ea033c00d00c2094c000800d01ae027c051806100ce02241c9815d1d81022604480f7006204648378d8082330814028836104ee1c543588fbb1fc21a7c0328f990d4e0ec42018d8d014f121c20b40899a820d6468d4067840a11bc75f400d8002028403083b7001a310c0338dc10586029c65e80d1019a37446d2811b0dbe02241998bd8814f029401f80a31a4e029c1348da501b637440338dc11b5a349c01d80770586028c0648fdb05223fa40f3819905ee35641998118814f36b401d824b1801019e03380a7197a03340b08da4814f029403340899f2a1c2c7a0815b1ab203d409e40679a4e36b419783210496420a006c00100c20edc03382c3001a0e2c0448c2d01a2324408d800d0716022461680cd20fa312a044c08902c2029a044c16102ae02221cac4cf09e90e2e00680a50776011403b82c3019241bc61d81db02aa312c06d8c910d321fac64b8c8906c716a484c87d284d303243a440a5854a36ea006c2c3040a028405180a5001a30d43848c2d01ee034406686e51922312c1af81d507520ebc194867f072e3f847ca811b848e0ada006c205013e02840518051001a403c1c580f70dca19ec1b180a7023603345eb8cd9007600d436590511f521a5c0bf8f950d4e133433385871e1d046e6678cf11bbd029e2f880cd0731022684080cd20f500360ad82c3040a027c05180c900a2029c12382f3052209cc38a901f0d9e3eec35f87f101ee09a4068819f006e003408d869f0112364c1ea8f7b1b1509a68598cae814f028c064908104d2003468d8cf11ac902961618205014a028405180c900ee029c5e68bcf186a03dc1ca840918961b9406d836319220eec8378c3b03b61a643f58c97192a32242d486a70e0e1c3c7d3875b0e9a05fc2f985590a621a0420883b91e1d0e5e05280a301921c543e3827305220be4307861b21150e5662b824b20de0e5a1a6c7b70f1614d20f3c03f0586026425482f8814f00fc0648bf680cf0004030806703ce029c1ca834d185a033462540a780ce018410280010146029c02280c9069a1d2483781571b010d3610280a306c234f413b41e780ce0184102800101460584053c0a718f5019e03082050002027c05180c903ce0d3403384950e2635046f780f701b63afc712824b007e0814028803b1fb63ce414886cb01321a5c23183b11d5a3c6c1d98eb4892b0e2c07b86d9072b33ec0668dee871734cc0668ca480cf018410280010146079c1a6838b02b6019a1c9c20508dd019e0338d8120de092c712438b840a0e4c1ca871520ea09ca1a6cc7b069a30d2033c2052046019a0f3c1e7071612540cd85f0892b092c69b438b83ce0664386838b02b60eee1258c56871708141dd838b040a3fa414882730e2a3eec0a28f99098d0e2e67d838b195d0eee1028c7b18760e2e1b08f991ff209da0f3c1e7040a11bc1dd41e7892a066438681e702b60e2a24ac20518f611be1b0832f212209da1c5c7fb0716420401d8fe908170a447ed4409986a066c62543bb9a82066c6f7438b98f630ec1acc33920d9079e2a58c34800f17ec346400180020edc030800703ce34ec6db825306b233ac017805f0d5a1b4c8598fc31aed0d660f38d3b036e094c6db80e31cfe1a920f3cdb704a600c402f86af1f26079c01a8e1483cf094c018805f0d5e1bfc0cc819f19d6038c73f80951c2a0a441008fea800f000403083b7000e03ec1618c6901d236dc0f38ceb04c60bcc1ac838311750d660cf819d1a7605846f342fb891e105a0f3c1e70dae31a20f3c26318d1001e0008061000e03ee1258e14800f000473c8c691b6e01840038e14806b03dc79c4007865e0ae4100822f0e163d0439a8f9906b235dc19081571a75000603083b70002001c01a80fb197a094c0f342b781e240c20f3c02f17ce2f941c382b3040a017c3568fa91fc63e5413b8177860a42bc1b340fb84a600d407d82b703760b0c159909c81f7038c03b82c3056e0acc03980511f521b047ca846f06660bdc6ac403584a600d40e48e3703760b0c15990a1205d00d612980fb05f60814159803504e60b0c0bb86ad03ce076c84e41e783ce1fea17dc0fb05860acc0ea909d0d5a017c0178031210e42020f3c2b300e600cc14b8caf199e03e42054177a05e017c0178cd881f703ec12982c300ee038c159805100e605dc35686c108de0bdc1028fe304e60a4413b835f1f521b4c7ca832905f6079c7a187f083cf0b0c0f383a885f741746af42f780ae076c06341e7836e1f420bbc253205e038c03b82c30ff6015c0ed83ba81f70b0c15981d501f61ab484e824d02ed03ee0ea80e300ee0b0c817817701f611bc06380570ff505de07182b3040a01cc028824705e60bec148861d0c32)) (q (ReplayFast.packedGroup 6 0x375e3288305071a32e26eac3871971374e24e86109ba315fc3278f0e9b97127c7e54dc997f615aa6e0c4cf0cd6146a6ccc07d00f6404c03b8023002236626ddc7d71b6f1dec2734db389d236b63bd87d69b4b176c3434da18bb60e1c3474d9987f211aa6cbc5230d9501d603a8fdc993b34ac0ce8c9c8aaf155c33e4d9380fa01dc25684689b1b01f403c85429b1710c42e14d8784da17126c0c4310a6935ee26284e89adf01f403c8d6e9aef1cbc3be4d6f89a215126b2c4cf0a4a13da6afc02f00bd35763ef86a90c211cfe3e1873e9ab31f7c6a8c7ad0b31353e3e185c48807100c2e24d3d9fae1a1a69dc5270ae9333e03e807b0df532e633d8cce994301dc03c8ca1197134be69d8843016a02dc03b80791a5e05640ae8d3d0752353c40981791971353e41e8843016a007c0a98d2f016e0ea4288838d0d2221fa69ec01f016a054c69e885e9a5f02d400f81531a7a353c42f4cc99a86067c67f4ca1994234bc0cf8cc89a9f02d469d8843016e0ea441e881300f205e46a78dc2997332e46d04d4f816e008403c832f048a36d2366c0cb0d9a017a6a5c4bd08d135262a685369a83370c6f8819d19fd34f603e807920c134ee43d8381107a0d4c4174d398d5613a269bc07d00ee11a2699c6a90fbd349e26286a49a471a6c2734d1b8bea187a68ac64d0ce61f9c689c7a90ed618c42cd4cb99a46068465c4ca1833606746504d0f833e3342685c2c7040e08fa67dc047013133c631586370a0133960a784cf0a35336633a85e70ed6201c6444ccf84da41e265ec20d041e192a38bc7170706025a657c1b105460272652c05104021a5a5fac0f917e9325e3a68450992b033c06c8c2499230934100821e9913197c3434c7b81da31a60ea80c6891f123c20d4c6183aa3002401c8030fc930d602b8c3498af16042ce4c4b8c261aa43f64c438eee1f0261dcffb0a6d30d602d851e985b123c3464c058792105a600c2c307512ff6808808297f71e8c3fb4bf780f60b240634bf5809e3eda350c2ab05ba1a848044be78556080c149827297cb0314059823f002a01b25ecc1d7020a054a5ebc1bf1f7a050a5e7c1d906e60b241d443938726069a17ec78f101a1e343e185df0b8618ac34242f585fa02c417a4bcd84da177c73e480f9e063d8a400c4b90aed1fee1988d708fe715fc2cd47f1898613a23adc4c30eb51f8e2bf8fd28fa71e8c406475b8d1213a43bb88088e9b135c2a0474b81fe063a3a4c4d109e90ff63d287c087e70fcc00b83fc8e8b1f7c35486148e2f039404c4713808e11841df83f48e1f191c2d1470d8a9a15aa385c4d109ed1c263ba87a90b3218dc273470589a213e2376c6170ba11b960a786e18cde148236fc3070d4d1b6633783488daf3c1c14e46cf8fbe1f0c2e446cb899e13da364c307064d1b0e22085448d7f0fac2d146b7895a15ea353c66f029e0d22352c4e90d371dec3fb46818b12174231ec4410a7d186e3ba85510be31e7c2b4458787a213d22abc6f1034d152e16483ae8a63127c22b4135826a13e2287c58d0b1600aa263c4d10a7d12ee320853e85df0b9c17744958bfa17ec06381f108df12cc2bb41f98bfa031a0f8c1f903e2031a205c2d10c0d102632081d90d21100e3e187de87af1f84181873906d10f567fe867287770c0c1b443b98fd21f0209ec13d20aa0ccc72643b78b0217221ccc48d0c0d0e5e262853a87271dbc376407580ea11f4360438b80ee038406343638f721d421acc047012d0c262268451077e11b20e5c1cb038a0c220e5c1cb1aae07346e241cb8396071c0e78d5c861307240e38d8684ef035c06580d519e509a6207903f00c5079e01f809682fb0b1430d81458912181a09ed0551b01046e0eb8105031d046630c82f881f70424184818e819303a40218bf6814b135c29f409f81fe07440d5818e80cf063c0c9810b0a7d01962c88fb280c30b0c17c40358cda1a32006c3c9078e192a000c3b700c2000406480a3001a00d463480d301ae032c6f38e8119d636dc70a8065058618741eb4065849a080473c903906723e647cd822e806b0034000809f0142028c03083b700ca379c01a80cd014a33aa01acde71b6e2fec5fe80511a7603dc0cd8e15040200ec01a86cb20a23ea434b8f5302fe13341258201045e08c42c38305065e0cd431e836480cb05840308001001a019467580fb1b6e028405183b71a76067c03382c303aa385407b8201006a1b2c8288fa902fa419c1174067801a36dc00080a300c21d1473c833910023e62032c16100c2003407d8db71a76385401d8321036a08040ad8fe91aee0a44859821f0e061b6a006c0010142028c03083b7001a034c06b80cb00ce36946e88cbd00ca155c693406584a601dc0188119058607543f5909d1b961ab403284211b92374c30e84630ae212d208ccdc1023235640ae8dd282330ce407a8f951f3604f2033c001001a032c06b80d3014601841db8067199e343c08c8cfb0586046c840815d1a210466129839280cf000400680d701a6032403083b700ee019c022825302320b0c2ab8e0120f6076c34c87eb1c0a0d8c6fd411980ce000400680d300c20814051811908de37ba08cc2051fde0a4413987151f763f847ca815520aa0512033c001001a01841db806704a60b0c03b80d701a6081404f80a30192014408c8d331c0203dc018907b03b6) (q (ReplayFast.packedGroup 6 0xf34877c3bf0b4543b61fa85a2a10f2b3c84389ba8f631ebc3d8872f0ef6439e8738322a1d70d5c49150e98bce2712873c63b09d543960728096a1c71dec27650e18cb62b8286fc709204943761e68592a1b70d5448750d986ae246a822c4852089435e26f818d0a81435671989d0a1a7121422550d18e5a1cbc3bd867d0c6613aa867c39f219b19b434850cb8d3613b2864c5511b91122e1e2848b0895431e7638eb9083e3ac2862c8d907ba233a861cad1204e2b3a860c4c91e1d42fe33b858121733cec2cd50b785a2187a85ac9cd204e272a73cc6770b0239e2859c6170d19042e1e5810b1e7e1142858c45d090a13d426984d108a142ae0aa851ea15319ac32550a78fce1e2477c50a58c3e0bb42dd50a3890a15ca1dcc3b91bdd428633085590ff94276228848508d9426e0919042a08f01f427a84f7077e411a09ac3ed02694266326864f13f5425604f8574a12721dc1a988388e831d041b4509183b20eba2f8c7890be1422e1ab8920a1130d5c497508786a6286a841c353143d02fe00e80bea1031364015507f83de031a83ec62b0ce502fe05f8450a0f30f342284fe5873e1da2367c77b0f5d188e24682cb20f1172636786230c4a17243c6853a8d9f1f8436787871fc941ee3368346a0f30a3c01484508a2f149c28b50778c8a18fc28b41d78bc21f2a082c1d7020a064283ac63b09d141c61e885a2a0df0f745a0506b988613a2750cea108a141a62bf8d58a0cf1a6c275505f89422fea82ec65f0bc21a1282dc39d06912cde2ef85e7166d3fae15c8fea96c315342a88b60a0b313146fd5057898a37ec7adcf5b1c4941562738501083e15a2829c02b062e414626d864a9ebb13141cb8f5d09cd3d865918b791ec22d9a826c3dd0e121f9a822c48d0c3d3e667cc8170a083101c2d5503f87ba3d2281ec3d1092611b259ec77b0fde389259acb35167940e62ef87caa06f0fbc2d150338f6e1f02818c64d0ca227a2817c5e1191140b60e880c697af013c5eb46cf8cee1b3a813c6750ed640963f38e2487730ee47b95023924a0d5c580502186ae24a280fc7e70ce54036327900ca0372c0480cc3531445403e10382c7051d3d862f38f60a01b19dc2c086ce87af19ec1eb45578ca204542ab5009961a3ffe1a98a269ffb09942dc4ffb859618227c4c6750cee281a069c0d31f1117be23e85ee9ff3094c82e4feb84a6416a70ac3db1c2933962928ce48ff303543fc4f8580723e1217ec5df05f932460198c9098f70b0c63d4271856a09c2150c0e30541325606a8c948e2f039438b47db81961f6a2e6c03f20d10a262e682889d130b1c7444fe7889a112c26883bf09f13f9631b853a9fc3061c2a14fdf893e15a27eec6530cf61f7a14ec21b05393f6e0c38f7c9fa70c3c1a34fd18ee21f527e3c2170fe53e5616080e31f293f1607090769f871fbc7b94fbd868a20fa7dbc64906953e665ff81728467039404d400b891a0b2c2e78606800b002c0024205840a08ca687c66b09ae145a664ccc91b8532fe65f8d0f1b4d2ff6332865b0cc22f1259dcb35206e2cea59ac5e10bbe2cd20f3c02f17f9037e06f81e69efb13442a04f0b8cae3df43424e43840e3c2a5fec0cb17fa017a128ce4304a23e627d9c0d300bd3ec61d7803507511c1e2c7843f0ba1181601880d500bd180e30180c50c0908be100822f044a1bfc38342a185423eb602380949f5709547c6872105b93ea635d870104453e9626284e69f471f9c2628fa097f72fec2b74fa18eea139a7cec4e10c9532fe0d0819b197d3e6e0e684ff027d3e661268e1c9f2b0a94179434f8cde0d3a626c64509f1312626784f8988f311c626841f18913e267ef805e9f0b0a640434f538abe1e6c36e4f038d5619ca672c66f19c91c8637f87209bf319b47814df59bea108c6fc4f438fce1dd42764da38c8a18fc28e4ccd8afe166265dc02f1f0130fe29f8190986730cc6d1819f199930ce0d0819b197530c631d862f0a01309632b8684984711042e84bf5838a2fd2610cc23186630840ce8c309847308c612819f187d308e0d0819b184509a610d859e8017002c00182689e73043c0ef81689c87382c12b8e429e4b015464d4e5f868a0d2c18783ae9b23016c02c80571b220ccc72f4f079ec63f144064f0380b2015c1cf830f069d3b9e02c8057060e0d2a76cc66520d63da2118c4c31ed215a43bf879c800b001411847678c8a192410847538ea61d9a761cf3f082d3afe2308eb5877e1122756c1c11f391e6607b819f02fd1da6336868e8bdf10dc2f787990ed13a8e1be80949d431364159c3cd0c9508ce15982329d3b01241fb4e9587e2168a748c1af0e953a0629385729cff12342e583cd089537062918d970aea05546e04e798fbe1f0c2e1478d8f861e32739c30908d139a602c823f0042031a733c7e70f521662731c0810dd5396e2678e578cde192a726c3dd1c8b16042cc4e3f829e19bc71cc4d70a7e38de3fa85209c670f6c2cc4e2d89a215c42a0809f0e1538ae0ea8bf685fb153417e86370c5a170c7c4868485fb153417e8dfa9c4b195c33944e58c6e13942ce4e1f888211aa70ac57f0b321154706c7710f5d38160408e038fbe1dbc22d4e018cde145a6fdc54d0a6937de7bf87c89bdf17742c285c28dd706a437584ea9bd714a43854de7808e02726f0c77f0a05377e33385851e1d) (ReplayFast.packedGroup 6 0x3dcc57d4e9d89ea1c2c1df8e9c93ff10b44e1864d1cf2176c88490b492ab14a42b9494d87a2043c27c476d8f821eac2d640bf817e1db44aa80bf0eda194c86144bf897e389247cc30f06ed1db605f89ba83471eb47e340bf8eda16cc0d189ff034602fc4d2876d06f615dc47c894c9c9b0f747268db79b6e1eba47cc0070caa433c328835f11f2406c83790a792ae3caa837c6770ca20f5247cc6770ca223e282bc4c51d03130c5c248f9800e19543b587e70ce6272a05fc0bf034627fa1d1c37b220102fe88281a30eda23e41bd80bf000e19ac74040bfa19e194421680bf0bb6442a05fc451077e02fc03e869307420e8c06384b10c3e038c2364e81a19e031405980c3208a0bcc1be8263163307f42958f9891f3068c3b6844d089e009c00b9045219e030c003866b02a602cc062837b05e6098c295816f06fa04e247ad0a70ce522fe1f083dd16311db60d189ff0eda22fc47a81a3161e269457388f91202240e0fb857691f313144d285771c4a1f9c3ba84e703ee431247ac8bf0eda068c216837d11f223d448190571201349e1f08d22933b0f7427348bf834627fc3b6837b117e26724d2c48513492ef61ee8d22933b10b432890f913f6267473c494d88a2253418449ff86f6438a4fec5e70cbe1a124fac4c51a450c7e18f8f0e93e31f743d2831f09ca3c3a4f2c3dd155d1db60d1837b21c61db24eec7dd0e561e942cdc3230c72166a4d2c4ad08991db63b681a306f6277408a89a50cea19448688d27174926963288ba7177a269433c821b0fba1cac3bb906f21cd1db61bd81a321c627941bd876d022a19dc32881a313e219dc3288d27173d27c63ee87a512ae27fa4f6c0e1012927960d1876d06f6279487189ec93cb19dc32889e493db19448138b02929b005c7e2476d8cee19443b686770ca2068c216894d06f61f843c390e313e227f426290590a6a27d42ac84ad1d0227b2871c3cd21fe11424a6c6770ca210b4227837b079a253251dc7a50fe51a8e26186a2945f438c3d743378aa21a120d1c1a32212176c19b91111596433c2168a2f15922a7c56085850cce4452517c42d147e28ec51785850cca445620385c30f821eac2d5503383160e8c804c54111ab1904348433783460cdc2d9d009138d0cde88886512212176c1be90cf085a19dc19b85b311aa236c46484c30cd2161481945b3a22244242ed90cf022a16cc88a83531611445618086770ca2161433385c30f821edc1a9906b89862b7a2d9ca25143a1614261906a866f444488485db219e10b433b8651138a26ac4de89b70b0a199c26184070b861f043c187ab0f6e141419b85b2a2271fb43dc85aaa22319ac3a6910f86da1a42804d0cf201140ce18090330b8541ae83585c2a21b0c0433386a2a21739e480d51098d261a34320836d0a81441633b8651139643a64e2876b0fce3dca82ac5850bce41020d1c1a3159e260656889298c9a409a378c65312ad068e1be81a30ca210b446e88e30cee1f7c3e189808aaf1e8c3c2877b0cc2130c2a890548347155c37884ad0aee15cc21c90e900fa07cc0ae81df220a04540d1886f161a031c1ab8fff12520e6c11c8344a20b194485a50e9816203b486ac60d0c3d1bc686a8b15085a19d43288b0d0fbe1f0c87e8b088347194433b867d0fee1bc43bd91090345435687c811513aa194458786770fee0d4c3bd8a2d0fe22b8486a90e8a1f3194487bd027139943a626b87f51c01435671f852a9a47194469148bf86fa43543288957117d43561be88d8a1a327545875075a0ea0c8a7c4c4d7157719bc0a7851a940f12b42bb49ff9c9a25fa4fcc175070e0dda4f2c7dd0f4a3934882896693bb281450389d58ca2409a4e7c4ad0ae5267650585e7140525c617882e9018d253e87489cc8edb1f743d28e4d136d155e1bd855722021db44a78955a19e286c1a98ace929f0dec88089bb0edb0df43b688dd06fa236487c88d08edb0dec3b6894f022a10b455d897515fa02044ce494f86f6155c3b690cf085a253c33b86510fee1dc44aa90f91579255655b8971010211641ec8aa6929f0d4c4aa910520311db621689cf13ba253c4fc89ff07c202042bf845921ee1db22abc55715960dec880855706f627524ecc4930bb6187a4eac9d513d2194c4ec898c93ab27544b5864d13b3255c56349d58c9a19dc4ec89e50b0243543ee455786fa155c46e837d0aae19dc328842d0fbe1f0c4718981a1fa236a2abc37b22020dec2ab89d5085a26024cec65104360f84868845906461dbc31a87de85670f2c15949818ca2260455d8081161e19d43fb877108b20f8457e4981822a19444c0899d134a0f8433a90ca93ab19442168f8913ba253c04087f70ee211641ec89d48aaf0dec8808556a2071f7c3e190fc8aaf440c1bd8556a20f05d42a049558ca225522abd107022a194433b87f70ef6441455b80810aae44260ba8541098213a2882c65112af086c85f495592ae44144aa51078ca225a44b8910587c23562881c37b139e44061e6844b21ff031405990450b6a0bca87ec5850bce170a6acc5810cee356287dc08108b1276e1f0859893a703c4179494d93b6253404087f70ee211641ec89d2939f270c4e790f987c2160433b86511ab143de3d28598939f19dc4e186510fba1e9472689cea1ab1e9486a50f5891a031a879c0810fee43c63b88458879b))))) (q (q (q (ReplayFast.packedGroup 6 0xd448b791c513c6266c1e885cd13ce242c17d81b10a8625b42a685130a56142c8d8490b9336187a289ceed19363b8c8d484231215054603b804722de47141e880a50cde25b4325854d09b600ac108823b0a16054428f86d91ef2105a0a8c0770a260544897450b898219d428589930db2203e32b8e25070e203a8e2c311238945be02c80bd2341418e1068383133633ec657c96f0c3d266e02390628a231444285864a932f45bc4ba4993934626844b18951131a161432f83030ca636ea0a4c14902d125be05880b30c1908362d08383008e173434085d70bb6185c2fc8d0b050e08344b786bf070206dc7e28351237a19bc2bb852b02e525be143820d0052342c02385cd19f60fd405780e1075e0e0465781b713c60d441a38e5b0c8205cc2a2852912de3c2c4bb496f9326263c4b749939336265c2a48992a38b0c4c01551c3871a245a8e0c2cf047d46fe534838d145546f61a590eb068d46ee24d856e96c715445c24b6196c22d8a875c2c903b60eba4a7c94f138d422654a85e71521279e87589c0800b3bc471e8ea71dd23b8c7368c9b1dda11f42d4824901aa00124f1c9cd21122c524f0c66f09b60c4c32549d189da27844e889e713c646e626485591ed1049677e802b024a13da26cc14f1576147c26c8416a36f2ac455f83d915a146d60a78344a36719241a351b18dca14aa1ebc65307ad46be5288672a35b2c545858ad115da3e8e7d18f72a357127477951a99c7a09547534b6396c615645b551a794ba0e3450d518595d6153457b41018202040c325507f8cae46120fac1f520fd46960ea83aea3470d5c49550eba1d62bda89ac49b2269468602b80bb233f0ebc1a2519d937e15644de519b93560e344d84351a1b60d4258bc4a1165a2c5a89ac3d91db50d461a889caa1b744d486d519989ba112a8cbce2521c219ca002c4230009465632f8b92a327268410d8a02a3230ef420c518f8b02170a7ffcfff138d463632d83d496ff19d433b8b7e95a713142618ad29897177c6258e24a3030f848c0518b8a4e46260fb8574a08317748205187842e3cf28aad1550fc13fde3308ff70d09461633086631489460e7c887f2a3030f7458d4495892a1a328bfc4c509922d9a782c4af094e031a3c6c78d1e09406680c89c293ff193c4ff517d87ca13e27fbcff70a0545ee31d85369f070abc06e8f829bc337843f25179939a0d4c51646a38d461e9a8bbc3010cc61eda7bac66f1ee9420e84189bea2eb1dfc3f247d78cd20c043eb51738d8e1e5c2af4f63892611a261dc6610992156461d8f62a2e31d8c3d74f1589923c525fdc49f17f5263e2a6898ea2231534888516f8bce25ca8b6c5810b89353e3ef85811a9d45ae21c8542a2d312341598450a2cf0e5c3c685c2a2cb00a4270516389d61b3c722516184361fca85fc64f217d457e24e8454a2bb030c25b47d58faa15a28adc4d921510eb621683ac8be317c429a515985b2184a8abc4d90c9545563c385368c37186c7a4478b8f16454e3bb8fa48fab1e8c3ea515187b2348a8a7c4311bdd45362d687cf8f661f3a8a5c6750cee2f22781c65b1e063d228a4c3d91e91451e33b876aa28b176c3465143898a10c48a0c3d90936139c22a913f8ede1de21a7c14f069d44f600a802907e944ee3168d22974f19dc5d34d49898a35227e1c77b1f85436e86d89aa947f197432c8a3ea27316342d14f2382aa3c8a89bd13506a328ac1a8892ca26b0d5c1a989129ec314ac5c18f6116f944ce1ab891c9a9701dc03e80ab0172352a898c4c31a4544be046871308c612440634a518cae197432c8a50a25b16142ee85c4935b197432d89aca25719741ea5129825a13e2893c4cf215144960358168862f0c5418b802aa247163410851218cba196c50e511f870e1a4288ec6790cee2e9278ac5491e292b9e33c867715cd427684e846aa2370efc22551198bbe309288bc3150b1a192a17ec43105f944562a485f11df13f260278fc8965b127c24d8b2ca2231544569510f891212f2510caf706a62882885c5511e152e9e33a8679174d442633c89f488af127c0408456a20b02045e9510184363cf287fc3bf089d43e628087830f1543de32c83d4a1c7011404a45b3895a255205fc0bf0b6602fc8718b0ea1d30ba413250e3938e194c8138b0ca14f132429a49ff843627fa7edc643000d02fe7ed89cb017e3f6c1bd90e31602194c1af90a6a1cf038c30f50d1808a038c04a50c58ab215345c450c38cee0f527edcfdb0c9a02fc33b842d218a0dec87190c3138543167ed864d21ed42d624d85689e133c2433943d58c9a0f527edcfdb216a193433b842d21871f7473c87e90bb61a3432a8672a16b0dec8614fdb817e0dec7ed90cf21c640627edd0e31d3b24a458149ff8fba255e39587a5064625342ce43a389a23a7205fc957074627fc4e580bf13fe255c21684d10ca615045848fdb221e18fc35f4fdb8cee440c58a49ff92ae02fc4ff8fdb0cee19343ee87e9216a3dcc46d50b580fa19dc21c90c50c9a1fdc37787dd0fd20fac26884f9021e15040c58175034e01fc23684b1125242d488490cf0bfa424c06350c58c9a43a285acf73161525a61bd896893ff0e8c4abc37b13fe272c85a865312ae25da85acb0113ff0dec4ff90b50c9a10b473c85db2212430e32689570c9a409c4bc50b58cee19343ee87e920df) (ReplayFast.packedGroup 6 0x424a407c05900ae20ac1a988390cda0d14407887ca3df10b42e851ed82f23c5a725c30306cd36261988e4a9ad7016c02c80571b1235ac2d48d7e912b22d42a888949ae7016402b8331065e35ca8f5c13902dd47a608a84eca3cf016402b91e58c8e18fc1a551e382d204cc2954d399a7219ca8f0c5f50d01477e3ba8f48934b31342d14309934a0c22311c5cf0c453e160678f84951719d45454a978cea2a5a84cc6532131377e33b8dde8153070c0544fb5809e3ed208cc2c502312fd60388bf4a3bb193c3b54d138c9e344a8edc04907e93fb60778feca3b314a427b41f98bf607e28ebc4390a7d200e4018e24a3ab01dc03e846aa3a701e403e8544a3a31fd40538464a36f42441a4498fa38a263a8c4c1470695455e0a78abb0c921b62002c5b50009288651089c0a283191c31f8348a18b163482cc237042140f60fb81b902e605a42938bd89fef195c7fb5027898a13aa5b1c585161100161c18004832f134426a81968be343145b18b9c869f16341a743cd861e3dd21e5c66f22ad00161c083cb000a0d442f883eb08d60f3489483eb08da1904322864909a2427430b837d0ba6342c8de45f187963dfc1e589e30be23d9c4f3867513962abc55e8adf0ca6126c7ebc5511f9517c62f889e71eff07dc6c3c5290ae917c67b38d870be2389424d87ef0f4615a42a8905087970e041e54d87936e0d5c48c43cb8796361c25689029b0f0f2c4f19027159e07dc8c48527155e2c248a08adf1e921de43b08ef30f17124c2bb45f1a1b226e21e5c35113c600144f391d1159e0f2c2f8878b15d63f5c2a88e3f15bd1e2e2a68fd68be346dc216844115d613142a6878b207a17c23c5c78b20b10f2e8e889e30cea40c41e5837d161a1f7c3e18b0912ee29a42f385851b0d0f2e8e88acf13ce40c45578abd22820df47bf842d0795422e84589bea3a3278c813d031204d473e2fc91a90c3d47362fc85d2853709b414d51cb8e9a06b42ba51c9a26641128e3c12d1bd5470e2038b9aa2832b3c55783d915792a5e33d8677152d2a2e33c867b151543be1f484d309f1418e31783669faf19d45868acf161227f43288fd69eff126c8a084550c663dfa73acadf0aa22bda70cc5a300923862710c07d20c5386687790ec99bb337473a8cf5052e388266eccdd05260a646764cdd99ba0a5470c51b78d02185c23451b1815602dc17942bf857e0a2a72bc4d71cad46b61e6844aa267031489951a9857e0b142e9519d857e0a1a8cac26d06c94576057915ca02b030480a5185932e45fe16182f2a26702cc179512f8b1243ae30c85d2a19707640cb5063877e00aa1e5c6810b123afc1a7c015005243b20dbc3d9166106d61a7895083630f2c22441518c8a168a002c151000a168c322912882a30df41c09031000a173403b89e306a245bc0da85a30c8a15f4323858b0b1a16240d881b71d8605a40a3802b012205444f186750a82418a0a8c6751dda195c71281510fce15048ce8ad306ae1f641818916a0c740c455e8aeb155e272c5348b09159e0f64181865f098a36ea818c65320613fde5fe91949d87053c7ba86d91d2f0b3411f4e9389fe2fd2740c4470d011fe664d8e851d4e1fe47364c73a36e46b24e8cc731d26108474b494f89be14fc2a0844b030a3cfa4a0d17f1d022db2106c1830a8105467128f0b0fca253c780902106ae27f4493400586fa001209ec9311282126c4994099886204f2002c1510522266c023800501c6026417983eb07ce02f416082c3070206dc7e28577008e173403b8351238a08340b94005870200124b6c3bd1d8500160a8829113360014289c0470a2500160a8829112da00141a8411fa386244a002c5a102a20a444cd804700ee00141f583e919f602b40588997238a396c08f9013195d047e4f389e3098e342c14583450d0204ec2ed811f230a2bac56f84c91fed047e8888f0a800b0544148899b000a3a24809811f059a0ebc06190d4823f05441488005023e0f444f1867513a2418c567906b1a45418e71287e70eea3bb427384c320a326f47bcc357123d3bb689989ba93a301dc0238059238a1a9a1a0ce8b1c4e0a4c73d411f80520f9c11f80b119f500162d081510522011c2e68077000a265c04c83e713a245bc8e28eed042200ac7b08341023e05ba7b0c34b020e192a776c54b21d607540b849d18522011c4cb809907ce01dc295866f029e0d2c8b791c4932f02c405783ae800b16840a882911336011c2e68077132e27441f3808d1dda10644f189e7068a45bc8e283470c823d840028211028e00aa002c28b05520b2c002853f22213d8603b86810bee17e40a580c69ddb01dc337916f238a0d1a4e8c151132e0a4402383d10b9a33ec1fa80b101c200a41de83c1050e404c4b789e30cea27448da81731ec2043c502c651219527464f186570ce61f9c3f287750efe46d40b9810f0a7e13b489989d0932f46d4295434f936a09b4502420d869e14aa0a8c383008e0834071809908c20bcc15f9013058a0f9c1f5899b0b420e040d88fc50aee05424c7c66f20a10546230854313c60d444f38151131e14ac4cb8ef09d7f175c2fc8286841b0e0c106896d8e26118467d80b312da3afa4c9c5290af525b6268890b83621502106c3810419142e185830d0055083610685a10706266c02390630d7e0f9c28585139f8a15da285c077008e)) (q (ReplayFast.packedGroup 6 0xc1c0978326a4f718b431486a4a4f30de41d75277860e3dd293ac2a706f6188c2345273893a357287ac07d00b20b3c87a52719e3215ca937c6410c920d22936c4070b611db687e85850ed949ae5438425191549a62c485b6a4031a0490085d0a447001c91180c68daf020436b52678bba184213fc27f0bad49960158591050a498e22085d6a4c3119492fc46b24bb039404a46858be21a1292dc6470c7e0d1a634c2d118d14966301860b091a175a67dc46119f5495e2b385608447117425c4063849a0804019806304461c0e38186b4a4ab016c0638023082d48e6104823e97cb01b45f29238a4a716242d15251859a09122e7c5cf1a613a4e23f8e92a49f1504228437786f6390c1bb440f8b52103a926c3c505f5492e65e828ea493030c05784bca3fb03548fe524781ae1b12922c0ed0dc51cd61ae87350e493f3e02a80e9018d0ad603982b51f9d3bee0068efa80c7035c031524382960d2288dc45d2235490627b8f650e95321600380c6950f2a1c64284231db52a1e20f8421193125e633b8a868a1b288c1c68a628a131434284864a92b7254c4ad838d12f148fe8df8b149ac715fc2d74cad9ac60a5c1498cac9ac732a414a8d62a47b11d45fa523b959e238408a89ca950f19e433d8a86a473005c20b40f581ea3ed2919c6d50eb209c28f5c14f0a5539e602281389b3b012409c4d2b808601b268fc3bf07f10426084818e99d7086c4bc4cc38ca63812660c4310102344265fc01123d5204e409882490e302d405581fc908f19ec33b8846908748d432291d29027204c438885f109e210c65bc26d00fa01dc03d8079010233ac65b843102f2211a653ccbf194d328e1f591d4908b19e433d8844993b0dfc1794c338c9e39e2615c08108b5309e64e8d1e915333046ce819f1a55229626485369147067c661489f9866328a44dd2331136309c1498c2a91370a5414b8c52911302dc05a83a885fb229444f88a31152226c17e8888a46f01ec03c839f11f148d603e807b0bad48ce6148c5105323192918c7f5014e11a2626c3eb189a1afa917c4dd0a7d3c267848e44a45b01ec03e9012a023163435f47dba0221f6a7bccf7915bd050607a81409f233e442cc522b88c60d62914c24504c9489e0f98574a44b098c0b75223896607ec2bd52218606487e13683689a7b198c33a838d1a79407e384901ea15b0054856521d808a027290dc3eb09e9263e4c7802aa43311047f050df87b2437a90bc4d70361485621392138f3a3e92815c973160a09b453246c7809a035415586c684af47f412b902aa1371344187818d21353d2e2678e008ea7153461244378cb615247a543e3876a10dc3a983e2a423012427a4f559e92130c7aa520f871a0c141b24d8189923602906c14f02dd482e07f81030a81482625684649fdb01ec1658fec996b06840cd8cb4a36719048d95207961629941c68a249a6b1a443014d3185960a3a696c4870835172633b85c89a4b15cc07785749a4319443b54ca39a4a328a64fcd21193d329e6538d29033a34d2692cd31033a3492690cd21033a34b27d4c03905323ea47c251fd806647f2202c6f90e49014e02984050d8104fe07c813ea40b32f4143437383b20dcc0335203852a0aac16e520187860fda8ffccbd1dfd40ae81582dca3fb095c02f51fb815e030c25c51f9820e054a88dc485223547de216853ea3eb063c8f8c01323e147ce18283668d43080c14986a0a3e3009c1fb4d898052009c18c9034858f0ccc6c4423d840e0b1c11e4243859e090a851d0a30a7d286650c83531371479e0a78170a343130c59e84e89a2b193c68a862b0c5242e2836c6450a813fee32486430a350d8e1b185aa9f7f19d469e4fbd8c9215027cbc46d097a10ec2354f838bb61f2a792d0450bee174272fc475039e3e0a405c7b910150ee61d683b89b2322542a04d73888e14fa6a7c76b0f69321e3278d4e916b074403c80ef1f7d22560e8818e8d8b013436248858412090240cc07b00ee0a9c40c420f85160a1c10785d090c3173c7fd445f81ca121422f8097002e112241fc5890ba51d6e43b875b10562164407886100b2015c32d8353107237e41a291e7069621041c38649109620fc439867309421f9c3f6873b0f121aa4725909f02ea099c44a888510dd225630885dd10d122162eb842d1df2221241fc80f0eb620ac1a9805900ae20e41a58df910820bfc1a2838723ce194c05e801b107e0e0c4118287111e32e4437488f8bea174a41fc861101e1d6c415885906a60d5c02c805710720d2c324884b068a0e1c6fc8841017600640c7883f0a9222162a0885c907f207432d85b50ce6219443487e70fda1f94203857f0e761ee43bf85070b5e392c836909e8f3b1dd43ae475b8eb6203c41580bd00b2015c1a9883923e246823adc8591e4a02ec4078861017a016402b879d112a1d6c72f883e8eb722d4330810f00aa36443ad888f09e622146b98f070846107c643475b916a35cc3ad48959f2e21823cec86100b2015c02a816903be22d444a856b0f3a3c0434483871ae63ef28f8c30f06953e5e2a8887c9e4b015c02a816f10fa218400c800f23e204e442c85511e4a015c6cd80591cda01540b88253066606ac0d98dd91a2e032c0178f96a3e302ec056805700aa04b40fe8170901f21dc415880f10c247c442c855110fa19b484951f18cde) (q (ReplayFast.packedGroup 6 0x1e5c7dd8073027e31fc0ad8d8480a7149c2ba81750aca13f414880531d9a07242068d850a3e04fc05386dd1d821e6c2adc53308f6157a206ccff02aa056c6648c7f04b6079a029c0850a4e489c2ba8d250a3213f41bf82910d06033c8ab8053081a0f140aa815b07624b3412d853303ce067c6aa440d855e04fc36d872706a2091c16e43c585aa366a1d8cc9b05ab14cc96640538a4e033c15781c705aa489c61a85751a4a01c40ba851909fa0dfc1bd8291078a056c67687f5090a3f0464b83b106a210449669207048e0b74391871f0eae1ac46af8c9b1916156c029840c992f325c13d82a699db3ba46498411259a096c673c55b00bd0f16293851909fa0dfc28f80a71b2a10449668bf50ab63ba2053c3c5014d1b9e038853308f645cc5fa804d18791a0e68b8c3522ae0d4420892cd048e1a0c2998d191a223fb487a8ced0dce339a202c0d905ba10140f552d59e8e36728dfc2e506a13c6e0658d5e9c6f03bc2ba4c098eea35ea28cc5190a4e0dec28c83830e9a046c05292d50ae6147c1e28f1b02dd146697b84e306f60e0c9698e370cde0eac26b837f082228841a886750a4a359427a853f02620efc216851925c64bec3269099237e16d455784b50936302297dc37f25c60f441a88df7197616d41fb52f79c6e19bc32a837b07064b4c1bf82912062104433a87e10e724bec3a6817525ee4bf497fc9b10f9a26aa97ec3531c96283297bc7e10e724bdc7258f2aa5f70dfc1bd84110cea0f548df4e3789ae38dc2a052f98a960a9a97bc9af141626d497ad0af0f994bce55792f186a6285a28cc37f0a32421a71bc4d706f60e0c29f811b1c6d1e7e690879f0ca20f6424d8a050ade068470146ab95720f747b986ab23d14bbe56485e715954bb65d78bb313fa2eda86cc9b921b22af296cd06d0b45408e81189c2980b135c80b874d25b214fc246811b180a1b82812c7cd0e764092975c5b516014b8626b92e0a5d3128425f52e7851e0a9a28cc38306f610f42928518a5cb097c80782a6a5c7286455e52e18a3214fa96fc5b506a1146626b874d0236146296ec711048a0b3c41f52dba14645e273fce7f0a7d35de6bb8322a5b3135c3a6866b0d2242a40ec81089e730f6424d842b237613b402e8f38a5af236408a8ac6a0df23645638aa707b247a43bd87ef20dd14362868b02a5ab42543a652d38e9a19ac08d8e38a5a317d480b524b8c86192492552cf8992156428051758cb613242a4867322ea140295ad07f0cd2295a6c0c4c921f23602947c5f1175548be06180c501720c5c8e283a8a407048c098802a81df03bc95a43378cc20cda21ec43d245d358e06792028d8f19646b1407380e61b1a4a7c025129d14f633a853ca51b0154947522b867e4a327a5c5251e953fde16191a490c3123443041b38cfe3fda04bc1b3012d45de3358006a1c303949154dbb8ca236ea7b0c3131ec1253e009894e8a7b194c8bb43598cae4382085c53d021503860708358a59b420c5754c3f899e3d9c61f41bf837e07aa09fc1c5027d088e2428222a4d707645fb4fb78c823eda543ca8724d63b4a965c63f0c8e003280fc3e1203d4b260998d64a58f19343ee83d50f4a18ac719507d8f5a1fbc83e859ca58b44ec1ea45358b6a3e021d6c569075a14d28b8d1711ded4afe2a892bea5870f5433986311ccd4b060ba8544a3f319443524bffa3f22ffc27b52bf871a1ff26f0cde10ce53d962948f64a57b0d1c1a48105820a0dda95dc17922a93c8e2948f22a5731d2488d84c6a56f07640c952b5891231a2959c08518d2405a791cd97099e3c8c27a4f3b8c9e15fc79d8e329d47281c25681f303f607e434686930c3e19b41618ea307513f160238fc49d47281c256837b017e4824234804701c23a8a958c5270a3d4abe2bf85aaa4d749ac77051799a4a12e42b9502187e60fe402384689f3712847794f81961a40844e34cbb93922f96514835316211d563aa8bc30bce2f1a3aac5df0bc22f02208d179162908b65e28bcb0bba2f2202fc06f009a032c65d4009819600bc02f86ad0da61d54037804d039a11fc7cd84ff1f0200240a1822d08210976075825d17c94ab6568811511c54aae2a1853f03b2190434a4d75818e17fc2a1853f00ce19043228fe50d2a2f3c2ec4b1d8c9e194458e4cad8bae1744165860a995735d46568caa9e4715cc7918574a5530a1410852a786060c8a3c6c34906960b3491c45c388621e342e152a58cf60c143ec472989ae18f22cdc21b0f521ca42cd4da58afa18ac6d285d2a547498c32286c2a5430f74502529f83720df40cb529d80ca175a94dc5491f9545ee268863c9ee33dc4403873b0f1245ec1b352998a7e06526bac07f195a358414c8d7481a706fc069529780922012708c299052a384294ac0e101354a4e02388049fab3f5472252918cf61daa947c0e71c5542368468690a51b076c16683a8a48f0e3455846a181b20d861b086a085730ae41269246a25b09b489650818fba18c42cc410382064202889c579090e147a872c40722263dca5a7c13309ee1cfe32483268b8b171439f8364832303fc0c84b2d808a439204bc0e1008a025a006c00d08312c5e58b8b2d169d4a2e2f88bb6a51300a4143828d05961c1a943c4410df54a162c89262a507127c30852818bea1a3a82dc14b061e416a638c5f918e149fe1f684f8a4fb) (ReplayFast.packedGroup 6 0x3394564411398121f9a088c37b14ca0dec28c80530222297452f8fc31af504461bd801906a6339450640df899e35942928f4b24060ef427a401980020dfc1c18019105e037a00cc00f0032015402b8f2d02d205c4292813881bf0dfc1bd89b101be000428c837f00a6044c51092cd02f206948438d7b0ee61e1c0888d490cd610420d2c0df06fe146408992cd02f20e0c1bd84cf1aca048c29284f5032a26ac4e28f730fce1cec8f992ff065e10446da866b04123624901411399ca14641bf89bf000219bc06f805302f204461bf89c1137635ec3b9877b0f0e1ce43f78d49139a1a441c390630ce5037e1bf83831189014e1c1837f0222231406f819b03be014c3378113000214641bf8111021e27044df89bb029e05a40d289cd1eb635220d2c37f136e20bc41589c1138a3dcc3f387ed0fde1dd43c487610f463e941cb8f3907a210b44dc84650d221a3407583a703f2443a06fc11106fe14644df80011382037c0bc8113137626dc13a87e70fde1ba43c487a3034a0e5c8dd856f00fe10b47b189b884df0754042421f8dfe087a029c05306fe04444d54113821e3592088c10f1aca037c000851907060b5416e8ac51586234c0898111076209bc3168053143619bc1da81790cf61934725838706c23c4429c426f899a18b41c188d302f2214442a83030cf61934216852f078a2b2c21983b51c960da41378dc90d3e07840f182b4878b404c13383bb076b3d6433943b187060b740298a1b0cde037c28c8ac311a605e40008ac507621f9c7b98ac887631cec3c48e4b0a6e0e1c1b0c54d0d222b4216ec38305aa037c181867b0c9a146408a88d7098a236c32c8f730fce1dd43ec8fa50afa41c216ac51907060b54271811525ae235c26281150642233c4ce83dd0ef21dec83e42d5821e359456383211a2909762fa868c81bf0dec1c1837f01bd014e1bd837f0706014c06fc10f119626c408a8d6514b9014e000851907060dfc12e80df065204544e089bf05aa10441c6854d00a50b560bc8085070e47cc39e87e904eb3dcc4e2425d8652043c1bf8d65210d095e33586910aea08160ea908c839701dc15341c9875e0b0c85b41c7890e15ca0dfcca1102d05fe1bd900b25f105060138017027103e65168355125d037e1a988c480a705e47b8404da4de0b347db40018a4e15cc1bd8519070600fc0c9852706fe3c8c0008be917d601346d78053211e4b348438085098a104435287e106421ce497f40538a4e34ec0a78c350a3e3fec7999157090e3dd44f08c7b04ba32fa026c00106f614641c1803f0326149c2b28dbd009a014c15782ab055a0ac46e18db91b6a376c03d80591c6d014e0a78d5b065213f41488053188a03e406f80a101b2369c0b08daf1f5e34a206fc0df05b903e612a8dae81bf1c8c3928fbb0df205040df8d2902c2369a039c4db15750136293837b007e00042b2908f06f614641c181931b7a370c157837f009a0d441238dc3052201cc6d3815b02c2072c6ad8d2906623ebc6d7407383821012026c37b0a320e0c0c98291009a0aa46de8c4500a7035412b8dae809b0dec1c181931b7a311406a82910752370c6d782af04ad00fe29392268003149c28c838306fe34942ba8c35244e00040268085007e053c0ad807300a63a9c7458e9f18ea073c22f8fc106a24b342088cf50552091c67340738a4e00fc0a780010a320dfc02982d51d4d014e2938575007e053c1bd8d2f244e3494791805320ee01cc37184ab0a320dfc2db85a3014f0f449669109210d01ce1bf91be80a70dfc8df87ea807f01340008527244e3494791856509fa0e0c1bf82910a3e121c053803f053e0a9402982a905ca0b9c06f80731ef611ac8bc40df86c23b02039c1750396071c341820300e604fc6cd8cb1187a032c37340738daa1b743ac879b04e2156c76640538a4e147c2438c35018e004400f8139244a0ada026c0010a4e30d42ba8d250aca13f41bd80730a3e3ccc24380a71c56175c01f8ff702fa405a01fcea71d3e014c6be40018a4e489c61a85751a4a05d4791856509fa0dec02680731ff6147c799803f090e029c7748d951c56072409f8e830db61b747c5879b211e0ca41e580df075e0b341688e650002421477582050bce158206fc2fb202d01ce0a78d2f0d32405c1d5403f986a146427e837f1ff6147c2438e2b038e00fc6cd81c90a6611ec2ad87930f2e3e9c0398c3d02c234741e287991eea32c4166838a807f13f461a851f090e38ac0e382ab1e6610b42eb851907060dfc14881c5027e1b5436e8f410eb21bfc3cd855b01be03e45fa8073019e326c68b8161007e01b46aa82471f1e1a0a07cc47d08663bc413a80ef02f2205206fc13f0daa3e9c0e280f902fe037c23e8ef101de004400f888d106204e408a8d5481bf04fc36a87651e8207141558bf500e6033c64d8d1701be43842298edd076a10d20e3ce851af2014e0e4855e809b149c2ba85650a3213f41c1837f0522014c22f82a3081a071c02683610d060ec4742855f1af11a0e71e8d670abf14cc23d8f53027d0ec627e820304e21c547dd813f1b3614cc8ab92cc86c33a0c71a8d95040648cc09f404d89fa053c0aa815b009a324c7418e3504b603541b0404d855e071c1d8804d01aa157c6aa8e851c7a080c7d5455f80e214cc23d9172881b3b347608e7b039214cc23d855f0f2a)))) (q (q (ReplayFast.packedGroup 6 0x11641f283bf0b6e17d4900484b88b20ce42b084d109f20cac1bc83ed008e0dec4258b1b13ae2ccc4bf821b17a602041be88e690970ce4268856109f211641e88aa7155218c47338f7290830194325445988b218a43398aae88b3158419c84d123b22a9400787e70e9e0ce46b784d10ac213e41f8832b21de20ac22c828521ae00aa22cc00f06560ce46b78561105643bc26884f907e2162418b864b0cda0de41be83eb07a2404c447842d06f64b8c3e4845912fa02044724065801e01922b0c339065604c42b08839801e13442948d250a82208c85184f5098e15cc823863f2572117425c8285111d158600783391ade20ac2ad84d1065615842a2836f0bad1586007832b067235bc099882b0ab604c4268842d0882111c9018317050a192c44785d30cda176c2db913907a22abc65d8a21143215843e4482b8cee2aaa411c00f1b1a03bc346481d8a4a1c2a408c32b073e285c557835306f226da407c37906551d6e2228d74867319e4551432d8a5630746058bf9182e2f8427f833914610cae33d8a58858f19e4789427187ca13d20f6c039052e080c041900304e107a62c29040817b18a43198d388177130c8fc40ad8a924aea050c1ed014207a202dc4211bf90166367859880af181c34640558c9213e200ec6790fb9006e2bf8d50801f006c415805900ae015443b9093068a3edc1c3801d00b6216432d86730fce1cec3ba800f1bf2210472581750a8221740bc881103ee3d940b48853021e35ea007c877003620ac849805700b20d141c3800f10e621f40eb886880b7015c02c8fb700b61b9200ec01b1056424c02b80591f6e016c372875a8037003c2de800f017a02b402c805504ca0dfc17c400f817a02ec02d805700aa212c434832d1072424c415837910820ea400d887d071a003c61c8d7f1ad6185c2118d82801f21dc4258869065a424c415883906aa20741bc8841003621f41c680bb017a0ea402d805900aa007400782c70666101c62e88590b6a10847288e490a4a0fe200dc32d107221a4849882b06f2210418280bb017a0ea4195805900ae006c34792810bb621bc147858506fe208c13685c506620cbc6b4432d865602f405d805900ae0d2c1a2830f075e1a3402c805706560d2c18788410cf602f41a280bb075e3b9c415838705fe3edc43b88690cb2212c326805b0bb617d443785210b0a216420385ab06c61ed4264873b10ba441c725432b90d20cac407832d017602b402b8055070207f48f18170865b21dc32a866b10fa19d41ea432b865621642938c34865721dc31f805900ae0cac336834510fa45bc1c387cb0bb6179c437836b0ba50cae425840710ee195402d805900ae20e41aa881d065639745f98d6d0b6a14a41968864865721dc1aa881d1096101c02d805706660cac5ef8d8f0b6a14a4432c86510a615fc4c7c3dd123f130c6dd48fb9846191431e47998f323612479c4d1180d23be6d883331aad236e2e885d70596481246bc0e702ce34ac27d48d3a22e414a465c3a7010923161cf928087fb39141fe918e8343068461348a991e623bc2ac88fa911b01e481641a1915206840cd8cb290ab26dc48c8357155d21460388fc8902b05e461d47eb816a49e228ec66f0a3a368c32483ca8f4f193c3288b7481a3034406d8cd08f3b3bf427c43cb8796263a3cdc0711d251e6676684ff1d711e5e50e8adf06aa247a3cac19302191df618383488ecb132456147638c961d6626f84dd00551c7e5118b0106aa249238ac8bb11920d544704533819e00de01b85328dd30d5451446e784b23eca371c58919591b762788f3481df1a442ba80ef0ae51b566ce85a28d63030c22446a580d607ec079469f8966187a34cc0af01623ec4349406398362fe45e88bf1093a018a341c77523d1170e33a867b153515867e892828abf164413e85d286e33a247c38346821307641b881088ab7163c2c892028a7302fc2634537867e494228dc4d70a3514ce07b819f1f3d14be07884bc845b1d54116451987c228bc4ed44e388d23eb423244cd8992121e0bc85c288fb3d243ce842688f716146dd445f8afe38ca21ac27d0b224162219c06b04c9103613e8210880b486c32286be878b13242a48ed8876b101c33287a70f5e1ecc3b192af13b23bca1d8c31320850da62ed8336856b09f410cc591042100663bd8d7a800300640008af70a320064575801907622c4410c85b500320da456782b519ca44da10cc019160200641d88b1107060da447082911e5605e4567867900322c242bf84cf056a0a4479583030ca61fdc3ef87dd07ae1bbc3d6895704ce166410c83d1125a13e4176810f054e01fc0d343b180320da456784cf161219e415a865307622c0483483d10a4a13d21d8c383003223841488f2b02f22c2433c82b50ca62abc25083d71aba099c2ed85dd107e2c321b4c2b500320e0c1bf829106d10e5e2bf83dd1b750da627186531e5648ec13a43618cf219ec4d942dd8c9e4a4216ac64f1ab10ad61bf8019139509d6262867b0d4906962508d5c82230e0c47040538546168c38985d6803314641c180530032044446b88db1ee61f9c1a98775119233946bd88d282231464088867b034a05e487b8ae4834b044428c81a515ca19ec87b41a58032014c08883530606193494887e70ce638947b98655161628940d28743223e0d9a0d2c77d1af6) (ReplayFast.packedGroup 6 0x28d6316865d0cb228fc51a8d27149536f651283531389122e26b874d0a7e046c245851e9b733e947a48b869b6b07ec0634db18c6e1672408c3051021363e31f8d8e9b5f05d40d3410982121a426d6c3e9061630f26d3c525099e09c46d1cb271ac92fd65fa81832119366e31984e6983f0c1460f4d9586f20eaa092c3e9024928a66b6866d1a3214a451449618cf619dc4b04d8f8c8a39fc3464d7f874e490a6bcc83f202617fc22448bb9176245c0bc89209aef19b43634a678cf619dc5334d758c8e1e326b9c14f256135b61d285fd0ed135ae090850e9ad31d6429f4d5790ee355a6b3d1f721f9357e0b185729ab705cc7bd857a9ab3162c2c68c3c929319dc4a44d57964e47624f0c58913c1345e68b8dd9033a381a6aacd0b2382174a6a8c5f71d6935268ae8f6c9a7344445784d3188da34a625884a9018d347605980c303f9346633683a70d21344621891029a1f19ec6914cf5822a47e2676c4cb1f69339e3858f7d2416046c44a817099a3083c2ea4cbf8e0a47d47be4cb189a2192a650cc710055326e8ef8806992f05741a54c2582960d121cecb6118490e6e1cd839d018d30f609b8c3c9917322c649c4f709ea0f945934c8b89a621dc59383ed09f511be23780c6990b11949498468825307d4094816898f707cc0b84c71a42213da0cacf570af503fe07f819498d307ec4ec4c3d824e00aa5fbc3132311296626181151aee13a248cca1706aa2462467caaf08b22ac45fb8a1714b2233c8124b4f8a522d3a61dc121064d2a8e29389ce8a47148c1ca48cf82ea00b44678179154646343a68aa097ef0e045fb4c398a9a1ff261ac17925e9309e50b924714b1307e136874097d332f41464be1885a4b023a0c431099205e43a0853a97bf08e416943fd8c9a00b41fe4aa584da45b2363cd350d1d11665538aaf0c9e116401686c7136e0d4c3b58a170fce0c3c1cf86a717c120e66f5813110711b1e1bc8459954e193c52c8be9119e2f7c22c802d155e307c55282dd0fee1f843da87e70f1e1ce461389b706a6285c3638aa31f122f82363c17923da392c55083871e9646d41ff82290d8e2aa2613c64f005a1fdc3c781330e162a8c8f692c91541307e553864f14b22fa44678bdf08b200b460e8aa302f21f8439c8b4f136e2fdc725866d223d03be077868c983b134438590950a812f7e22c802d0a4a2f7c5574c0b82661b221dbc26d076d302617282eb018d301e2bb91fb2119300e0588f2897f31a4c0ea8fb097ef2fcc5574bf5a1961a422b6c5490ad92fce50b8353136d2fae4be834a97d32a9c22c8f67155e00b45f091dd0fcd2f86339865b15412f7e8c68aa087470e8c2634bd39e1a3e1c34a40d3805e034a3cec0e30135003e007879c911b003c446451d801e14723b1c00f0ec51d66007875881df003c07743cb801e0f2a2adc00f0ab5234e00788d281bf003c06f4b27801e480a58ec00f245d2aee00792b29557003c9354a31801e3a8a4b8c00f12e128be007929c8207003c0814a29801e488a511c00f18e1276e0078fc093b3003c63449bf801e3212287c00f0a1d22d600788b483f3003c0fc41f5801e07d24d9c00f1c4104960078124892b003c24a450b801e142a4d5c00f1e0925f600791c4862f003c18b48e5801e38aa43ec00f17ed0bbe00782ee8717003c1c541f1801e07c2063c00f018d00ae007802a90ef003c77e4873861e0e7c353486f8a8246642a1475b801e17d46678441250e1d6c43492ab04f60bbc7af8d7490d317d422092871846083c31f82c92501219611990e701351d6e00780c50166030c3ad44bb89761a3242cc00f0cda1a441d38494909717d434685cb200a1904336888f179e1502415c57f0cca460a408c26d0b89203e03385428f8f208c8bc8641214518ae1f0901f0c5618b46db85988eaf043c36446c58c86191c18592811dfe223a2f9c3871c9515862c28dac88b32c740168aaf07fb1f743f483fc881f0a3c69882c90d1d0ff67b98aa887671f843fb91090f0e1e8c1e883ac86eb10c41fe4373804a45920d8c6410d3a06c219cc57f21810cb6045846886570dbc2a242bb813a379c02284f88573379c92942afa352038c17c41cf8c7a4864322806e805b00b433a8ab080df110493183730a8500b633b8aab1096162422c86770c5219d42b0802d0bea223c96886810a56105460f8c170b6a12046858bf9057616a42f98b39164e2c7c3e386730eae1f9c207877507663d22016c80f1096162419c832b005a135c68790a90fea151c1ba9012805b203c4088c0b183a212c2c4833900de307c6118483005901be4088561065900b619c884b0656435c929880f183a073c2b0922d08b212d489e8c1b10a600b4023804317e22f745e885bd00de032c12386c505720abc5fc825f18050cb6300848f06560ce486b884b08b240cc867869102a61904196863d048a44f4929480f8ac21164295866b10b11586007884b245a162422c83390656203c2b0837d2066433c86b882b0daa149c0a988110d2618042ff80c703f644942de485d96464604599485990221a42429c00f0eb235cc015484b86720cac2e585610b6d20ae41186410c7a4b6a2e5c6450c7e14fc2e5868c8ac317d4349836b86d6223a22cc33909a2158427c8d6f065620ac22c884b10a6003c1fb86c3031a4992429c33909a2158427c882b1096)) (q (ReplayFast.packedGroup 6 0x32fc7f3508182a605a283ed25325ba3404627804320c746a41324ecb86f20dfc76583270c8e190c324830d0616313c8d485b725ba3404816c06904c93b2e1bc83ab205a31e6512923f144a12d4301822d1d962d165a28c78a05b0de41bf81330b6e1624929804907ea44f41df902c88271fd47fb83c9082632b2829c74b0ffd336606280b31f5e0be41038264979b2df45c18cd916f122de73b8e23052e33e2304c60900f60eac4558827109222dc458923f1799375e54889a117822f146eb8a4ea08f2df45bc85e7170541068448a9a88473af4765842319053d9616a8bc09ec72df47b18a7a844319247b240038442000c11344e58fbe281469187ad09c940e62c78bcba5122f2a816ccad018a313a812c0b10166182a75fc58f1d7d3f6616282f89d9301ac0b94ebb80d637160fd8170976319d47ec4b95972a2ec21e7c447079d351691f8df914a232067a1867291d723ac53a4bd599023aec2118ec8964337148128b74917f289491f8bd48f4b193c3ee90bf1e7a1e9445f8b2098af05e4476461b8942186a5eaca8f149a2eec1828d4492cb1fcc62b8bc0919b19d433d8bd5119a29cc0408964a04b0f641ee8b549b8b0f6c1ee8b4a9a8b2a3c65c899e9a03494c4d988da981b2dac6068dc51a8a34040cf88f1120e428447b41bf90e206fa80fc0bd0c413f0e06080af1f85400e322923510ed1ffe7138cff1ca23a2c6a087fe9d8f2f145d7855117253ae67638c7f08463ae2755ceab18fd3ffe32790b89fef105c17d87f5018a334250bc32f142d3afe75f85d09fdb26cc75f92009fa3030405782f89f9331fc2108eb88233030405782870ba6091408c82649f870be49144f238ba63a241324ef5a0ae47e2757c447098d1a76335869c9a7319e433d8a8899332ecc2a88b9698d710f46c6802a989f0a1c7d744cd91da2db453d8b4b099a2d9a622ca8b140a2d9c5c188ed16da360453d4bcb887e175a5d1c49f0e892e5669c8ba30a922e525d8cd3917612dae2f8928b251e15245cd4a3d8e8a2a6452a8d3d179523be331822b0ed923ae51e8b6b11d605e44774c2f9a960192610c64d1e452d1677a8b5d09362ed20d0c1a11841251e333822b1f8507b65a2894681a3311463f8c99185e31ac62c8c4f01a206740f64eab9d8e1094758441f9d56107c21084251d6d3aae7578c7708463aaa7e1c4310ed93f0675a8cac9f3f10942118e8e98eb3e7c12a8c751d4a108c74c4fbb8516084263ccb431636127c59848a38166138a0d0c1a1049a228a20fcc79083e31f259bc415091e1a02121c23d048620fa59acb3716693ed692989b320253ece77a8b5d170244d45da47038e0632427d7d2590ba53eb616582869f57174c2ea807d00c93e9e34586709f3f316471d84231c5d3e3e02483f88ff71fec127825318e91fee631825b1c8d0cbe3fd8333065e36123fdc7fb1ca13e2e24783ce9f132df48a58a049ee31c0c1124c6d8b0a17741b14b3b98da107c6374b3796762cda7b6c6930ce13d9632383ce968b24cc218893c8f671ecc3b94b37966e2d127b1c26d13191f563ea86148ac31fc426186510cd20c142b04f5f858a181a7aec3d91c092d0632887df0f5a0f742cc86371a452cd659a8b409eb712747a54f59893a3d4e1ec847c8a3315fc28c4f4b87b23d06203847c8a3719bc293814f0a35396e287897d1cb53ce668c866d219e1a34407848d089621bc796c027031d3cae21e897c9d9b196432d8ad89ab7196c6ad46218c420f52512cecd144a289a794ca2507023ffa791c76b0fce46ba789c3d121e52fd68d6886f0a7e19045fa4f11859e1a3a626cca3189a1afc09181310a1d1c3e3878326944b3b3433b83d50cb2289251ac64d0fba1fa450acf731b79284651a83d480ab01541934a0f942228543158a0e9d9b3c447664e838fce1fa43d48e829e2319741bc8d9794ce0f52569cd9715a53c361ec802c9d9b3b347ff43958a4a0e52782c5271d813bf60bc8f5c89170de42454ef185de187a775c30d0616168c1f383ef00553ba65e786929dcf25c430f4edd815602dc17c4d5b8b0a4392569c52909f63b7446b8d5a8ecb2b4c3b24edd8a5213dc0b9816f09aa07cc0a94e5f87ce142a625c3e90a152dde2c292a49693177c62590392232397c3084b2196ee2d2422f8b209db312849334ecd8cee44aa761c4591649356635f8ca31ab23132760c66b01dd3a9e32d92b49ccf1984967447588ea399a084c64302113a8e256846c8dbb0f0436e46e780661b9a616c66b1859253e013894e8f4f19343d34e9389a645f2742c67b2575100e33b84029d07193c8404e7f8cf24a6a3b6c5e70ed91886310927a990f19dc6434e678386495a0cbc1972481391632c85ae9c6f194c8864e359b7a2c222c1c3071d8507a633281e887a70f4c2c185989c572b2c3f88ada9c43131c22580c30e963df2084c649021215021fdd03500920fea137c085211e09bc703d1fb0aed32fe0618cbe9bfb192c81a84f123b50246048804a9bf3469c56842578a4e095a6edc15704c91fae05b87ea9bb319248be830b187a49fc2854d9fa2420f523b2c765158108161028690983b30744bc4d818992156495d492b804e112a374c6e91255349e33b80ba996b15246c04c9f822a1fc24a4c6751291102e042840b202d292e0b980fd02e128fe0c585449147327c65a88a31b3d) (q (ReplayFast.packedGroup 6 0x185c30e80ca838f308459040cb84ca1c442e985d50c8e163c105807d064e1124090812f10a500fe1c0837907560dfc0048149007e2a8c0df84130a4e032c7f488cd07e61e9c467826104c6071c512848b164233e47118e87053225644d48963118630d44ca41c790c2071c19386490c86145a20bccf91c463a1c6df8d3f053214ca0e3c52707563fa40b090528197233c307824707e608cc02f8861038e289420b8b210052008c67c8c77051a25c478d80cb1cee3a1c35a82ab052a3f3223cc16502c21adc59083f31d6105260df800906fe0de42da88cf0f4e104c0a48508841f0f74666414986f20dfc004820f0292046619386490c86191c185830d179648d446d802b087601a408c897104ca1c448e682448827104c467420f801216d41bc837f037e043c23c88cf0f4e14240df8379041e05940b0837f07023fa40878479025e0c940a483ab0076387c07f826104c61ffa107c0090b6a0de41bf8009037e043c23c812f02420c940a483ab119e1e9c1078509944a2a5c391420f90c200ec02f91d50a1214aa0a4c1bf00120de41bf83810b6a233c20981491fd22044302800902920c9c186806b00d20de41bf85b5037e233c20983f30756083c0a4815f037e14ac1bc837f0012218432486430a4105261bc838106fe002430285b5037e233c20983f307561cfc0a4817302de017c68e8c031a92491443090d482930e041bf8379075600240df86050b6a0fcc4678413046614ac4088861083e352430b861d0292012c13287111f5518161c081bf00120de41d5837f021e0484097809d0b6a0fcc46787a70c0a05940358479119a21c4107c861218e12dc05c80c5090a17dc1078a2e8c0b0e041bf812f013a043c0df800906f20eac1f988cf0f4e11e4466860500be2184438ca25117e2c8400d48618fea3fdc0148ebe8c0b0de41c0837f037e043c23c88cf07e604bc04e8121064a00241d5852b1022142403d807d0c0a1752408c3ab119a1e9c5128723917e2d045e6450980ca142420f86170c3a3c8a0dfcb4f0e4604cc1bc8381064e0eac3238dd9246a289491f81be8f3b3764193473f9a5e21c40b44723801204cc2da8d6506fe0e041bc8723215a47c439f8b4f0f3a19c419386471fda236c4308043102205a2430cd1d112a3df475a48118232054a3ced1f11bce0eac5128cbf247e3032391c13300a90bee25692090fea107a119c79d0466027430f841f002e0bea10fc21f0d5d006e3ef801b1ec9181630c860504ca0b3c10582448c0b185c20f8eab0a12123a23ccdf9203e48fa145d1a905f1002614583790012309c1bf8861144a2cfc59a8b3912fe28cc536858510211086793826485170de400488cf24a6289455740d7838e106a02fcfc91d6100ee4028a5107e50026004837907560dfc1c0831b048e10844308a250c0608b491f8e290b6e165402f83271a8e1924321803b17d239f410182250e021bfc39186af01ae3fa41318d031ac63a3206bc603045a303c54b8c832176181406b8a3c84d70fc4625405f8c0608b4714837f07020de418d8247021e0124644805f044f05840b2857480bf180c2db8595045a0f4464180331b063b1445190e11e42340c75e84791f123b3c2b88ed11be6070c373805f0d5e0aa437f828b044a089c1358e7c9147108c1de841711460fd26c1c7f52236108a644c4f31d9d21861bf83790b6e162443083270c92190c185830d20f921862db858900120dfc1bc88610d02404c65690251fb23a242448c8904c9218602483250b6e360c004837f06f20efc1fa845d10c232260b08c8890c316246eb88610ba6081c14082651e4e15da430c86124b208d41084dd78b124b748318c4e9b0749a42db923519fb0fc41f4850b0c1304cc193442186f20eac1bf860919fa2894301822d247e3acc2db85a32272191c2c5828d064e39f47b183d908423af48e88abc8843108464181651d9d18261bc837f00aa04dc0938cfd0c1235162db850f0b4533f692985b68c13289405b80b90c1132260b2857a98fb4344236450d8ed61d72209c50d1bf248fc20983dd18f318a49614c2f823615025eaca8f04da267a528c3f90c7e2f2a50bd00309f1002663c8d4b00120c9c3238eeb0b6d23ae1f78e5e8827104c286400986f20eac004908511d62894301852b045a48fc76748eba10a00240878c791a96114c1bc83ab06fe0e04090812f00ca23ac5ea8fe902ae01ac0b28f9707a246445e5802b1f1e16546a28a51142d2f5663c837f00124214097812111d6352c03282651fa246a40a98f270a5605c2209cb411bf10026842837907560dfc0048a25152e180c116923f181e2f343f08dd71e02322458a4009a10a002401685b724a6043c1e88a0518422b3a004cc791a9642141bc837f082616dc92983ef07ce0e0408783d11a8a0484015858911d6165422983ab001229460ff82471c4e29447f4826319fe3ea47454a519d7233642978264801331e4842837906fe104c2db925307de0e0408783d11a8a04844758d4b07ce00ac2c483250a22059466c8265195a43447e8852f08821d2c00448eb8e2230ba004ca8b0756091c12f8bd514a200242508a0511d5002663e8d8319fa3adc0048e4e94a32c4452886730fce1dd42768acca10b31e4765cd590b6d30be6178fab059e3eba63cc37907563b2c63c4c0d8a7e4a646064cbfa1fe) (ReplayFast.packedGroup 6 0x97c41f901308ba118428f8155029a03cc87a402f8cd616d41328fd12119000e33584fd0cfe091c293816302b205948468fd124921f44132871101a6000c01c802f186e314c62a8c4118b63254155879a805f09dc0178f1b0d5a1abc36986b9010e32ac14a813f1b5500e666a8cdb1966337c6548c95055648f2001c0030dfa1c047f1819d0d760a5c01c8087014609ca001c225000600cc44d419d9fc61e445f38cf319ee11d466340d3884237746d48e1719a631446b08e1b0ace0674069442188423ea46f28c9118c910866628c911851032e51283f924a6163c1f7922d07ce142c1938121021e35642c480090196108461188c28843448451283ef245a2cd41e885890842117423084410c46084412f85730ce633743f387750f1213b44c2895d1182261c8f68988884317fc30085b5245a404c3888cbf015e01ac0a98420997f138c0639227097910862108170819728941fc92530b1e0fbc91683e70a160c9c0908d590b120024295816302b201bc07f8c770196174422e857699231b9c0198f708197180434580cb0aed163e1bc858e991309ac8934c77a06a3e72625c6490c86236c1df81090892030c846458f87f228942c49253245a00241c0858f0cd6311c0818dad09e242a2081c0490b1248b489e8f4702063402623c66b064e192496988db0d3a3ad22c7c3f9144a494c9168cfd07f228949298009227a3d1c2c7832700923ed461ac9b318430a1c30086808b1f28941fc9253227a4b747a385b50b1219243218d010092010c7e1826502a646a4793816887f30de42c792c907f123360158237184121c60088baa87f3163c4669277046e0fe4364872182420f221fcc8cd060e0fe4390858f24ee08dc438927d0cde16dc8bb88cb1d4220145d582391a521192613d0e91f75163e2c781330d922332610c61d04c9303e68c81f88233303c08c842385e2108a607c09501c6108a606c1fb0aed163e46683f90b1e2e2e54b835907a9163e22c8b8b0b1e1f9a5c5c6731ee618b432d8b9116ca39345c54721919a302c3904a87891a203a390ca8707f2148654b8720879319bc183927d0dbe053c3f583cb020600ac1e48520980b1fac3ac8a3c950f2334364838107f22a1c6028c0c89b3149c26c4c0d821e300e4bc8be98c9a18163fb83d50ef618b432c8604950f233418386c9070216dc336800d08b20fcc5f4834b0f4a05640ab861d150d2fa6336800d08b20fcc1308be90cda42cc5284be98a562a1c30b8d490ed20cfc0b84bcda56e0d125e5c7eb24b52c6e51185d2821b0c1c36f9277029e2c6c11c812109b604341bc9090879f1d641e74a779fd211a2451c3070696407445148d584be187a1fcc8cd0d9223540908b1b14ed00ee01d862307f2119201dc61f21a200ec2364bab80460fe48ea4b3580ca2f2c0154b1ba4fa0c1c36f92770fd608dc03283ca94ef23541bc85b7119a0c1c364927d02420d642238a5f95160f52528cd5f0aed1ffe7448eff233a376c1a24447908601943ff86410a7e111c222802b046e08441408a3d068a055c0a5897104c928f6848854092c700ac2238a2e91ab16dc46687578d9219b49408ccf0bea0de4183927d026604847d587571d1247fc0148f7510961382466c8cd0b6e00249688a24919f4b4400448cd8b6e002451283791096230e2458d9e917f112434980c31f6122de2bb852a91470c1c1a386c906f2402c3d24871887a164c72b42bf9fa20afc805925b0421218633683a51fe9204616882c90ba51ffe3b18237237a08423d2cddb06951d5e032802b056617442eb8601050d1c8639083d48e7f196c32c8b8a8e473b341ea47219252196458543b98772499a1f1c4a107c518162748ac88a2f145c1cc458f8c9a1dac33d867714ee1d5c05e4399a19a346401a83a50732203a299c7590c79145e33683071a3200d46c685cb101e1d8c00590588a1304242ba8823064e190404f8540891719e433d8a5e88f31d2c04f8e0680df172c31e806f11a9109613381752545108e4b7869e882f19d433c8baa88272cfc2f38b3885f7193c834405b988e37d4212805a85bf13d4638906484c72cfc58d8431165d08ce2c482111f69089e2ed88fa837f1fd484b85d08293031412240cb8ae207744d5403f9f662c8476d4009801216d40048149037e0dfc1c0803f1fd201a403580cb023312b42368d1f09c5032e01f826304c20dfc1c08fe906f200240df81490826233c30783ab048e0fcc0658a25164211e467c8e231c923a1c69f8201055a0a647c6872105bd032e0df83f3007e098c1bf83811fd200240a483790826233c1d5831b10c2046430b8227064e191c185830d0ba60a1c060818f082e032c46741c782c215d208cc3ab218e059c2bb40cb875623340e3403f8012052401f867106f20e041bf81bf0826233c1d580cb095a0464119861f12de138c822860d059e43a2119c1bf0012052401f867106f20eac46783810826032c17d823323220f442568119144a2a5c30c83270846192418690470aee22542a090571a4504661bf837910c2107c08c8233864a4a5a065c37907020dfc00481bf08261e9c46783ab0636091c1f98233119a032c5128b21117e33e463b8f1b0d5e1ae437f848b1d0e3d943d28f3b1f09122e12f82bf1c46392445b8c9081970de41d5837f001206fc0a48413119e0fcc430841f0956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b43f888f088f32d9c5b691ed16e111d653d87f11501110e2db800d00063564185810f025e0484221806f084210246a5850f0d62168a204c121025e14246c681630a1e15dc2d1845d0a7e203c2048542888700346ac8003061604bc09084430b464754287444381fe043c1e89191061a34e43ee8777159e415c275430d8ca229ec5bc8b6716da2c8c2038c5717c50c2e00683270e1e1924321864706160c341f383ef1a0211d2205cef5159d0aae32390370a15022612e8bd2801b0e041bc800c807f14fc22580c30e96150201cc63f0c82204451e400d855600fc0068009060e395c26b866f114608e48368a3d02361b62006c03908f204840878003081600fc00482ab011209cc1bf927d013a0c1c31382370472390c6028443001a0d24266811b20da1d8c3258b0d112213048b144439c8608e411b85b7013a170c320853f23a610b420a802b099a110c30688d5092609cc3d388c08c4f00fc00480030556102c0448273007216dc3d3837f24fa027445186410a7e10b420a86270d7730bc1a246278b8628f416482d10586133430f84931181163e0ab8344811349f418383270242230c2b3808889e32d9c5bc8407164513365aa88fd133e2e3c5dc8889166602042038ce8855700fc0048479033a0aaa209c8a3046e1c82155c003007200fc20982ab09e22c02209c5b5007e0024001840b00720dfc35d8479021e104c1e885a324fa35aa209c22d15163bd42668f8885572c04545864f0b1e1dac0d987b505560f6c5ab8b5920aa2d32155c1b308260aaa2c7cb5f168e3cec5e244f19516006e327801a84e72c8442e4039807e00241bf8479021e102c01c827288f300fc08144498c9e41ca205c03f0266040a155cb33168e2cac597864f044b15645d84127846e08e462741038d92002201fc37f007e4b4c01f810300064b442da84590dfa1722081c003044a040c210812711c22af457b8acf0f3e2aba093c03f25a6000c0818421024e163c2e4412780061aec26782ab024e04dc2878c890b450aae193826b09f1040e01f82ab0b6e19ac2c492530206311a155c03f00064b4c15584591a722c045848f3b15790aae2c49253245a3222112c03f044a0aac137c40b185a35ca112c79104de00fe1bf8225007e000c2da845916021084224403f844a189c0998121025e11e4278866d060e000c01f80891186168c35d850e89e311e400182250c4e04cc090812f021e00fc278879b11874b642d180790a1d1e6e21086b187a218165028ace8acf190431f85a30a7e44f44d944f18ace13c223cc627044a000c23c8f390d7619b41838121026604bc0448d4488f3000c112862708f21462145c65120ae419a112c37f0c4e04bc302879b0c0a212c3028627024204cc097800308f200fc2c49253051644f41e092dd1a02190c112447988f21504320860a8c0b189c0998121025e1ac4461866d0c09230e313812f0266048435885b704ba17d431f85d11f56025434948c18fee41a43b8845516ad1ac692986b1227a30d2313c6c90c4d17265aa8bbb151e23f45cf888902f210c42e4489b8cda34640038971018e12cc352488997aa2eea313c62702120c9a3ffc48d0d191bf64bc8448899b2de42c284cc8c4f1bf4313479b9096145a37ec37f0dfa19b412e8791807216da1e7c3cf005500fe1f984590a5612d401f46fd8e821bf42db474186fe1c0636283268dfb0dfc2c4925318960c9a369ce210566131a363c1d90c2e1a4a35dc8ab102e2124413888b196e2272313c37f000614622b3c9790ace3bd43138b7d16da2d9c5a58a7b11da3d8c3a046b1a4a6188e6bc83bf2025182e1028c0684e7000c139460584ba16da2c7c44908b1159e88e8ef50fc22db45be8b4b16f21ef48a74521848a4944788451f9256225228cc97711c228ac55e8adf14d22bac60f8b0c89e32f1c5ae8a551732269c4828ba9183e2a6223ac02b11121b1a04bc097165a15ea224c64f0fbe1eb455e8e3308be16045e044218cf619dc54a43f993460b544cf43c983aa1a42155c40b010a030c84742a195d609d4567428ba3b6494a144ceff05121a5213bd0cb0d2509ce5808b09157a14645674225a4a608cc8ed913d077e30820ffc017002a18042ff82870892175a051cee90a81025677f82c9075200a4358400386fe0254051800306f21b245c5819d824249dc11b83c881a72a5c1ea409587f2034c00186c9033a168c89c91d50b1649f4090802a808b4274022925d012a11940599078833b0fe42da83f900061b2405180d306f20c1c09083e7009235641c0813f0b4219b4325839909c104fe364812124ee08dc79f840a81a7028c1bc852101460fe4001837901a61b2433685b50d8e0e9c74892d912f244e42d1810f07021934302858b102630f2069c003060e0fe433690350d9201241fa84f10197168432540a387f2000c364830707020de491692530b1216d402480391ab20f9c04386410caa19b40908b35046e084414080a302ae0d1451e8a5e81470a0466c860b1846297a043c0490c96040459a82371eea1e9410884e105160a840788f6e80731b24929804906f204cc090913d0ffe3ed2017c4f10c95000e1bc838107f2289491692530b1e0f9c1f7850b08a616240df85b50b7e00242ca831b064e048459a81ff01961ca407f8003005e055c28f402f944a16240df802f0e22) (ReplayFast.packedGroup 6 0x68c4c6437189ae25e4087913907a2300c302402186fe0084081434b940e21ba144c3d91ea9067632d8de08043021c01d8d6d060e0a8433680030d92043c09984090512342c11f8373004208241a79139000e06742608d2907a23c7c29583711fd23f3c66e861f0bb60d2c4bb4371807619b400180871ada08fc10484c11a160dc4915869088a31dd4715437180761b24099852b021e021c6b6800302e23fbc7ab8cdd0c3e25842ed834b0a56114463a897e869725d41a584eb0ef61fbc7b989728697262c4bd8d5b13090a2601d86c9024204cc93e866d060e000c1a5815902ae0a240ce83710ac2143c1088762851300ec336830700061b64287858d0512158603b91b10ff61582204c03b0d9204cc0438d6d0006182411f837308120d3a304c03b060e1b24336834b02b205542ba45b99ab2204a1b9c6c9026619b400185b924561a3c8e08373041116e618380030efa1e341b98e968b1f082c28780b7047d159e28787628ac3337440c45199b26204a28bcab915922aa4572914315e103ce30c80f28a17142c3254513811e26fa285c21110ed13369168442896f26ac1d286908493094462f824918dd00ee1bc803a81e7185c07981f8890f2d545cf8431177511e621d80c688eb0484097802a88a3348c49a41ed926a243445e893303da250c04083e11a0d111e55e8b0d08622baa221c6010bfe031a209c305243d0f0e65c8da1080500ee1c0841300764b24335837f144a2b3c1e1897714d228ac3288305088609b45b184028887176c6ea868e8827021c968803a881f32f4207440b80061ba2192c42d20250c3610b8ffe84eb1614243403b86fe00ea056ca1d23da283204ac095148a199452740958cce19a45c9403b800616ec01d80950c8e190c2d183ef07ce142c05a908c812b00ec32386490006025404385a3057e14fc1df8274812b000c36285bc8077000c0568609012a00ec18682818f4e2c044968a69159e19ec140430d944a21a41868355141e19ec508430d924a2474315891a807700ec04ac609015a0254193810f010e0674512842114562c2456f8a69159e1584586419d90d20772056c0030b760c340438095033a0c9451280ac878728945864325800616242fa825724a6117429591cf0c3e40547ab80c91f3106760ce8086861b021c001819d1ab216ea04ac103064e0254001830b8b7a12b45284095864e0484099812f012a0afc6c788c30ace37f204ac589010e212c12b8095111d0a061408976833b067415fca250a310a065158b0915be29a418286670afe1a8c7e342578bea1bec2e8863f011107762fa8589107e1a040ee844504ad09d68e4844a84af02c425b91ce83bb0d3c143419d8bea04fe12e863f111e174404ac0952009046606082868207000c2dd40ff8cf219ec4af40ad9a722bac56788e115be29a457b87650ca202b2051c0a3107d021e00185bc8077000c2dc401b93a23e7c59d400386f2000a006c9ab08d1002626b90a880070e0400d8003001219bc20986c88007040c087803b033a021c00d800906fe0c1c00185c3001a03fc3d381190fba1f843bb878708ea1334090812f03ba31ac11b88a30c7e084409f8c2683bb3bd423c411986fe0034097811881ff16d4043403b820606740068087003600241bf8307000616d43d38121025e111c5d580ff166a019401482370422228c140803b0caa12b492e88cd1a5214ac5b5815702c2077468b83870ffa241a0cec133020504368e18b46810f040c00d8009033a16dc00d80090206000c043837f060e0034086843d024204bc12b887b0055095e11b858d057e0844132813f9f0e163a086c01b021a040c08780030b86102a086cecb0019021e00d8009021a16dc00d810302660034004830706fe000c9298589166e48b41e883e7010e190431e810f01fe0c3462241038206006e1bf801a808b17d46678d291dcd006e12b801b060e19b4006813f0266011421e800704ea048409782a1175625c401582370f49011609f801b0cda095c006875702660c1c1b88275024204bc02242a18cda35fa022c66d060e2eac402804500560acc92f8c84808b00a411b8045042109d62da813e84af1b2400dc13f04ae4b4c4678275000616d45808acf1a7211641ee801a84eb4b2412bc257021e000c09f800d054221a421082750b6a2b3c22c92a11601095e12b8275001a0a8421e852b064e192432191d30a1601a41028172854309d409f80030b6a2b3c0019057160234e45de845884eb003409982751ade1e7213ac003001a356409f81330e0234e402a83d100362c0212bc00d027e12b412b810914a20c9a12bc4ad14a212b43a0825724123a8c13a801713da15da13ac451140e03142fd8bf884af16d45a784ad04ae0efc289846884af40842288fdb064d04fe1bf800d0006110c9648257060e38fc93b927d046e3a24364810f024204fc3d382a11122212413a889c85430f2c0158b3521ba0f0c930413fa4ee08dc93e83071f6a04fc2c5915a84af110c9698003001a110c964830b021e095c3d382a1000629a212bc121025e043c9648257064a000c69c8d4b0a1e168c85483d10982145c3288ace8a2f1f743bb84eb159d0c2e18585b68887110c93e85170d6204cc221866d024216dc001927d060e1b6443d850e8db331dc2d146b18d92110a313c3dd08b1142633d8a68899b)) (q (ReplayFast.packedGroup 6 0x414401d89e2849309441248c548e0319146ba46fd87e20fa472d46fb898e1c2c3a483bf1c411ba61f484f48a671344299417382e647ac0b446d38b462694322864702b21e32362c16904ca0cec6fe46b1829e05bc700804312d9034e7bd80d28d47053c2938f328c1709840b74533832e15021b8ca8314de2a4c5398ef71519018e031838300c63ca41b8805524a60f4486d8a19144216d465d830714290dc60318f290a66018c02a922d24a6436c0fb8f7f227a3d1c1be837103fe15dc429899b0092010c81e46058cf219ec509458f8fce1dd452d830714ea3d2453e41259d2a04922b0ca791e9229fa1b8d25306fa16241b88f47227a313c06291a90dc609fe13f89b28a67018c1c18f2924a60014425858e83bb494c002858f06fa0772183c7ed0d521f9c3a78306888b0f4477b4409a27e43ea1b9c64d0ed624a433b8b5a86e3162438892dd046a3eba155c31706e509fe0218264846712d433c867b18362c5c54240a7888209fc65680c3101d018e512858924a6018c053903707d60f4491680550ac20626931827d0a6503860f9857681471f6c78d406380aa1024053837b144a16240c480e124a644f402a8f47063200240538291245a165496e80a3107e404c4478fb50bfe1c4c2de8043054e0bac6048223046614ac6de8cbb1432018c87b423383e62002051c05525be289492980e1227a01540c480a30a5612d46de8cbb14320aac51040a38c16190429f85cf01450626512805524a603841e8856081c301541a88055144a494c1e885b5014e1814070837b25a60dc2070c5b509a2162474a9253245a04242a084c70146111400580e1054e097c60481890465038638b80e10aed18262fa88bf0d01181602a80a706f636f424590f68b9307cc0fd8a22814f029c2da805521b5065630e91a90329163e2da85f503450cae4b189b30eb20caa2a5c17302de074c0a9452f9a56039c0b640a7814e0154512925307a236f48438f7321ee1f9c3198fa0814f029c02a8a2524a648b41f483f1062e0e12219c441184632b4812848909c5029e053805508110afe2738980814f0afc512925307a2162402a80a70b1e16f42b0854b0882308c93184690bfe1c4429784330979163e05382bf00aa289492983d10b12163c1b8d12106e1163e85484d70ac1029e15f8a2524a60f4402a80a700de15866de90871f464b322a5d2530b123fa4157846104ca1c4480940a78a96015451282bf24a61f1c053454b944a494c15f83d100aa149c32691210ce61f9c3ba908708eb366c3b541ffa4a6162489e8f47005e18040ff82871f690afe02a82bf081324a420843fb84023ea21b9c64b1962400c7e08285018a3eba15fca250b12494c35f83d100aa449c89082bf06e319cc3f387ed0e9e1aa45128a2119762864183c7c925060a062168280857f0afc512925307e20fa42c486bf245a14a43e38d79050a355a15fc05507090aae24f8c1b21ed0a062ed868084d7046c803874a80ab0dfc1c08054826f052c2a5405586f20152069c0c9195e34aa02ac02101a62a5c02a86c9021e04dc5f440d380aa1b2493e812100420aac00185a30b7a034c0878281060e294413592770dbe342c1c38f83107d09ae00185a30b7a0a041e8826b026e14ac1b8844114ee0afa1b8ce250fca3c043f38775000613b45b0839d1c7a176c125883f1a1639b2183c0550006008415585a30d920f4409b830706e249dc72b8d0b202610b44718ad114d63bf45764371821e00841ac86730fce1dd42768ad081a7015409b8307004244f46fe8fed0caa034a1b3d1330c3d026e04d896f10c90afe61192630c32342c3fd42ab8b1a162c00186c924fa048423a858f179509ae1359253055509ae13582ab8042000c155865712920f52155c0030042252487b894484d70f4402a81370b1209ac1e8813700aa1b2408780031c4a1f9c3ba84ed12390a0622e86170d0109ae1838021000624dc4a28f730fce1dd47d28f49127e395c49d41a38d02027430f91331d6904de6058054813b185c78c868080ab0de402a8017144a494c1e8903905563564010800301f200fc1938657021e320202ad22d1449005e00b802100aa000c96489d5007d015600180f8802f005c04e813703460154010923f0f4e170c17f8649000619f43a18797214229a41b381750a822baa02ac1a3026e027400b8649004248fc83f85c300061c5438f87970c9e04cc3fe91d900aa17c42a883d10a7e2d4c4cc842d21e5068e04e81a30042170c00b864700061e5c56785a307a244c2105d19d225d07b65a580811319068e00b864704d6168a09bc09d00422c5204ec021000624a407c403b967a3d2200bcc3b002d00be41f8681050e031475a4017864e0084338802f0076005c0018281021e0084001879701f2468401fc91d06aa286a00bc0210ce200bc193803b013a0d3c2b380170092054401f409d804219c419385891bfa494a01dc13719620194369402f82060c9c0108671005e00ec15f402f826e143c01785a28077162436c402187020de401d8021010e45dc0a79277259235b418382a10cda000c2c18d0b1cd21e3410586c909ae223c7508371013a12c4642409d800600ec0438021259249dc8bb8583060e053c336878d0d920dfc685820b111e135c7508371021e130400a809d07f61e9c4bc8c0303da17248fc87df16f2) (ReplayFast.packedGroup 6 0xde441e80168f371e6c86d83791042005e1bf80168f37000c971872325e2000c9718723136d1e464de835314391df633a87dc8edb03041648b1a8ec7086c882474184363452391d2c707b631e2094c92902521c3c7418ec30ce618a496346fd8a520e8a371c3dd1e051b862648e848da719d470246bb8bba357225cc0eb097104a62ca81288b1f164495445838006160a2b3c4fd1d4d09c626982708ac319dc688446f80f211ba29bc67922a90d3633c834c8a6b193c7c845179b2628c2277c661257d1036327882a80a7162402943c58cf20f121b8c66b1c7107160e2885085570314371427f82c2235a128c65f0ed907fe32d90e483bb3cb486941b184ce0a72094c3e107b63b0a093c30f073e0df465892bc80c70f64387403980720e0c09380391ece04b4766806324a61c141b94063824e00e47b38ecd00c60df46cb406387a204a409380391ece018c1be8f7f03ba04b487783f1245a25f42c4866d10c2192c15582370361077676686730fda1d841b841298b7a049c01c8f671d9a018c002837d0d4e365a093c12724a600e4031812906fa299c1ea86591d9a38fc28b41298252049c929803900c607dc128827f024e494c2068b8a8253049c929803900c600141be834f0b6a168c6b6823f0c8e3dd4094412780720e0c09383d100720df453383d50cb21c3c56441bf936635a2094ca670e45049e094803903ba10342c483d100c613bc09381bf03fd13be76686730fce1dd41ea867b0b1e1582094c039081a48b40318f47227a13bc2de85350cda34640ff868d219a18042ff84431206214c03580f1025214dc132453580c600e4277840d0b12049a277c6a7000910361be8038874b0e9411c91b4855713bc336834705423ec42ff844303ea3b220a2c68d028a15da13fc035219a15dc1d281448467007457441278b7a44f47a38127189e03148d4827f195904166e9915f0077176c8f740398076018c01c840d19ca3b346cb80978cda0c3c1cf92371fa60d242b38104807300e404b803b00c6193491692530b121bf41f883e91d9a25f433987e7055619b4658864b0c4613bc43b828504661daa155c039012e018c01d86fd1d9a19cc3f6876124a60fa41f883d10b7a162491682ab06e30f54494867b06e10aae4be82ab04fa1904593802b2136410c7e080c506de3eba04bc03b00c6339429480970a6a1b82304c92706ae271229ac0970072018c3a78063012e00ec206cce507973b34195c3d5125219dc5874097807648b492983e907e2355c031897d007216f402a8589081a09f41c240398076018c02a8ce5065600e45c5809715ce16d48c69050812f19b46b786fb0b6a032c36940398656015401d806319ca025c766922d24a616242da83f107d241444be86730fca3c0401c83cb1ada18221e5c9e70ce61f9478087e70f1241444f183370bb617442168ef9211500e64f3858909a232c4336803913c60cdc2ed883f1a161aea195c0630076339419580550a690da633b87228657018c187809700aa00ec6728ecd245a494c2da83f107d2414433987e51e020cac3a0828520062c9c015836f20850cae4f383f1245a426c2b3832b0cda0a144f18369107d025e031803b19ca015429483cb012e1b8660e872288a320bc1ab8820812f025c1c243cb80aa018c01d8ce50ec611441f883e90dc20f2a228c3f107d21b846b7883908a1159e18785668e9f0e7c6bb415182a213d2065c3f107d213bc336897d0195159e268909b1962445c2b3858b07e21d5a37ed22d24a6278437e445187e20fa43a78d57017e143c2da80d308a11d8e2d186450a5213d23abcb270e091d3e0c68f7c88a30c3c29484d11efa32c48518a3f06de084411d83431b8a39a2206c237081909f611b92a8812f494c1f483f1245a355c294827d08a21d0404b8dea8e8316242eb8d51107d1b869168d570a520a1441f86170b9215ea01dc05500761b84390cecd04dd1c5e8d189c88e27430c7c0470f8c9a11d43f386730c5244ea01dc6e11d9a00ec1bd870f07aa19ec52e470f8dc23b3492983d10e1d11d63ba84748e1f19cc3f387750c9a11d2370c00100751b162ed8fe48d4f19b412e4451907e186415341bf829e135c0df86e0879b4ab44e642bf981e405a137c3d50ce619dc3f389c70eea23748008e2a80770afc01d805500c60f3413786a71c7e14ac76683d50ce619dc5f887e7138e0c8422846a795ce0f5432c85178a2e2c12137cf3904de0f2a1e6c2bf007601541e685359d9a0f5433b8534879b018c3368055029e16d47768f810e0219dc2d183d125890f2e766837395ce0f5215fc03b00c60afc337814f1c722e9c1ea865718e50afe15f83590ce61f9c1ea83731e1a2dfa128c6a30b4505ae0a7852702dd00ee03180550d4e05ac01d41b18b1248b414387630c4505ae1cf838480771a9c0b5925307a216240318055037e44f401d85b5057e053c0d8814f0cde3dd472b825f04c23f0468e86c4807716246aa803b029e3dd40d8c6490dc1068e0d885d082d701541c286a724a6015496a83d100c60e7c0b582bf079a149c130920c82d7018c929805525aa44f418785bd02d61a9c1cf825082d71624916814f1cae0f2c29381a3008617240b546a780aa0e14031830f24a60f4435390cd057f0d6433987e70eea0afc31983d48e170a0c58d4251a4a60f4402a803b9dda))) (q (q (ReplayFast.packedGroup 6 0x1ec7bf80171b263b7466e40bd8252000c07f81810e42218c42b862b109e01f403b870f07a2119c249885b0cb610dc05e826f1c3e20c20c0c129000603fc42b862b109e16543ca870910b606044398845168211620c0c14f016a02e405b80ab030249bc92a86e48e13196c33987e70e120f448ea479580fa01ec03c90612546216c1be843f94ce463207fc1291ade03fc3f386730cb6339442d40ff82e604a4327843f246e03fa3b6c64f0fc51d5e88089c68e93086c32789dc8b3f0df44d8459b8f52166c4a682688253167c094472182e6165439084591c7e21cc2458b410e9104a6094859502e63394390845910221d264dd874112d51c864948d1519d624a44f5881115611ade18887da825304a42cfc59502050abe2ed92ae841f099407182af00c2496a094c12902e63b3433987e70f521dd43cd859f041e27122cfc72107ba1adc2cf420f841e26ea390cac922c225aa35bc7210b3104a6094843d8b2a16ea094cecd0ce61f9c0b986b70c9e3a0c1e881290d8610fa094c6e30d6e04a40b98707046e10f43ab47078e921c140b282650c3a31f2371c5950b6d04a6383859502521b8a390c63704360c84275896a8e0f302c35b80168d87433c1c246b79d9a05cc096837d0ce61f9c07f870507a24b0a051c25901451a963bd899c8a5f14bc0b744b79a3219b425b44af895e023c17586a48c1b119c42745f7874e34a21a1c02b10ee0d0a21fc1850ed5108e3a98f2b10c20a84063404b80d2012a1a1c313028e048c150879482e716542dd8001070605ca110c9ab018e302404786a482e7000c11085950b6e005c438843f02e60d841e683430b2a0d847668423075e43d490483d10ce63c243f38adb0eea3d2456543cd895a0bb41a183af06f607241a2826502be056c35b43af8182030c30643438b92281a0b9c003044216542db8017087e3b341d782610656000c21f852b06f605cc320834302e205bc04f810f0d8606145f4417386f608e42958003087e05cc1898147149646941a44173800608dc11c859510e2091c14883cd1a5205cc2208c6b012611a20b9c2391a5208dc176800302e600ac049927511a905ce0a0870702e617dc1c59274879b3b342958453029605bc73c881307a90ebe1bd883d0c7e190400182210b2a16dc00b843f07963b3433987e70eea14ac4388839028e0d141c389970c7a1db41d78721021e0f343b2880309d22d8241ecbf700063b3411085950b6e005c21f8871065620e629582ed00060994035806902721c84511855f0e0e00aa390c14b02da07541a2443f8cda097439042b585da20aa110cecd0ce61f943bf80170b2a16dc41c883d056a098411c82370656012c1bd81928097024c09883ed0095064e43b82210c7e0d0c1f2802b164e0ec40b481d10c7a064a1f2c3e50e0e10fc7c5422190ee08841898147024646dc1d8422190ee00ac42083e50e0e10fc2478220856b3b3433987e50efe20f4176826500d601a4195837b10920c4415a484990ee324c0b2815f1d260d148f2802b0eda42441d8483d9ade213442d886d10be46e443f48399d9a19cc3f385950b6e193c336837b04ba20be533876a905735b43368265105201ac4df4829874e3092410c3af24dd204e5ee80a317a102f61ea8d15064202f23e4c39f1fa51e9e46f8add193e2b320e5c07b0395061633a867915d902263208645011101963228065030a1b0a3a9c4d123ad1816062843b19a210ec285c48908c9073e22081830a8502b63d380f9004202b432e86730fce2084512801723ba19e48bd9082815b005c41087a701f21f240e7837b0042288451287230f22196c33987e70f1245ec05641cf8f4e03e4010801712a618140e78cbb1042289468a821b1052142c3c889ad231a19cc96186790fda0f443a9450b899e14946b28da70cd631c42ad8285062a082428541cf804228940e792d1210619e46cf46058f4e03e40108821144a204c3028a348ea7420c354875290431e9c07c8021210e20662ca86270e1d1f263d380f90042005c512806f210619e43e48dc1231a1e423e4c017144a1e9c07c806f0042420c6cc8f050f921e42044c089111d03e607c80030821204e8bd801690230f7438747a78f4e38923e5c5c90c3d1e9e3f3867523b9102e2058cba8eb7089c3e547539e9a124c1138610815b287c05688c8879b2b441e687f115c10d8625690a4839f17d43ad8c230c7e073c94040ff8c9e1dac6898361043603fa01dc753007637ea310c3dd1f49005e01c8017156e00e400b862100423a722c7c3150b1d18863d386210072005c56b865b12522c0c1ea867b219e298a0d1c645034520162a888048f4f00e400b90188c431e9c0018621002e00e4605871e900b42d455347db846e3dd23d3c039002e188467290188c4300e400b87a700422c0c33a8003158e1c7c364810f0c411e9e01c801720de270a391c0010709005e00b87230d5700843d340178e46005c32689b9156a196c33987e71a2a4a4410d896914b5005e00b8ce50e4600e43ed845911a22acc35589b88fb71c8c4688ab313722a7455f811507ba3d0c71247c98cb61f1e33c83d48f4f24a455f46e395662ad43718a9c8227044c71247a5880e3b4a391c92900721e9439184588f4b1c8c558479f9a3219b4221868c8f3b0f84275479b955226dc8b08966802f1e6c12390db06aa) (ReplayFast.packedGroup 6 0x2f400181290afe000c05e80fe8253193c59c919307ba0562007c0bd001e27940a54059880e19947a487790f720abc346400f817a003c5678b0915be15fc02c8f4881ff03fc09485988297003c0a5420d84363ffa079c0f31db107d62618cf5070623fa0e3c4c3063e02ea0d3c6750bc235720c9c4c30cca36ea0b9c65f080e15447aa415f8882236a0acc4e50c6218cc6db859c829702f456741298c661a943d741278c9e281419084e4824719ec79b40f38f9e07a2049c4c30aa23da2035c273168a3b6a02dc66d0f91003e00786e30b66003c371852900b60244035823901260984079409189562552035c2ed0b2a048c048806a82470bb4132405b801e1b8c05e8595000628a437e805a81e7052c63d40939a4a031a048c529038d022e0b084b90af501ae29491d909f6134c81683f680b7105c094401b877e236a007c06b011602f42ca809119ca024c371800f08b20dec15a8237201e322c0b284f302c635b433682ed0c1e0a441238329054e023c4df80c3074e106c3b486170036016c06c873505c5003e04586e300d602440498ce5024604c400780bd01e62dac8a5864f161a2c243f08f0113fa2c52079c2ed1e560dec2688c6b046e09ac132863f02ae08441a282791479024e672855b0126134c1f2409199ca022c00786e300d602f40ac809106f6165422c864f024e05641bd84210b2a116433684d1000e1bec29f8e21081e106c0b284f30566044417f800305da043c123864f0fba1fdc39586ef13960c8c41582a7067601fc5968769083e069c0d4801b0bb62c343508c868123339405e837b0c9e452c3fb87a305da024426886fb0a7e059421680f3186640342ed8267054e099459688d482b3024c3538ce506f63abc048409382622c9c4be843480d7022c007859500d619b4371837b01263a4c025825d056a25f411b859319620d0a049c08b0dc60cf4007806b06f602f42ca84590c9e024c0ac8705024f057c1ed812682bf2d345a988e914e22d442a486e082b30f44093c42102b1024e6b6866d250217d41d38fb080d7022c0358e93024e057c38284f9213a1354049802b06f604da0afc3d1017a049c16a8b0c824f01ac749808b001e049c1f6897d06f610d419e8e9322f600ac43b833f047209840c941598c9e41a4584406b81160cf400780bd00d61c141bd80918c9e024420b864f0fc21e1c0b98f3b16562d1c4738b2f1b0229b2035c3d100d5049e27c8649009610d450b406b8c9e0dec2e187f720d21e8c0358bae81e72d640fa8af3216a2cfa045c00f0b2a03cc04586e30cda000c1c2830f073e4a047e98349024e08dc645859302b23a4a045c0f3001e000c05e8ce50dc6083c20b808b021e04c40af820d017e49841e880fe841b105c32787dd0e562dac10689cb06464a9c3178a9b20822ec20afc08b026203cc672855b02be09f4593887707c909f6187827c811702f4001808b161a25dc37889ca81171b8c079815f061e022c1d8864504fa21da1d8c20f09f20f4405e8417000602f407f408b87da49fc320864520b60ec4258808b08d90ec658d8a23050611e42e8415f801e057a19fc147179a0ec2107c0f30dc6003c001820f02623cac8bd8539067d0fe6871846a867f048c0988c6b046e09ac31f870709e614cc0608fba84d709ac7be420f89a203cc05e80030c9e1c141e8863d22961f7c3d68965041b272c10d8976821b04345e2415f80060e12079c00f017a03cc0af4173969a2d4c53888e923da2d42079c0030dc603cc353911d025103ce00186e302e648741c2866d061e0e7c8198769069205540ab80f283030b542ca820d07f105ce001859508b21b8c336812902e634e4462911c82e704a440e87051bce46444bb89cb04362fb40b9876311e2101c47f4173969a101c5ab415f801e02f40018173243a057c094c0ff025206020b9c0bd001e000c0b9820f067b1adc2678525189201cc358420f8c9e105c04881298c9e1f7c3d680ff0fe604a44c183db12fd024659c8091175d05ce38283d11bce03fc0afc675120e282c4d4876316bd03fe32780ff20d22682094c21b0b2e277c71989d6801f0e0c007409197422d5c5c9849b1cfd01ae5ab8ec7216a2ce2007c0bd0c9e16540b9812908b2003c4cc809100d62652048cf67132219e426485490fba1e0c7b489a0801f04a40b980bd06fa04b4749809112fa2184150866d067a44a427d800f046e1d9c7db8c9717a6057c94f8605008a083a19ec59500d634e41e8800301fd01ae0968e93012225f443082a10cda1d4c8bd8cb1018e164c035823704ca0bc42db4129825202f44bb4129817a05cc094837d01220cf409b8876812304b403483ed012104de11b8767236604dc7db433d882e000c09684f907a203fa094c12d000602f409441f599322f220b9c0bd12ee02f40b981f50cda1b8c1be8d3904ba000c7b3864f08ce27dc4ef89ef13e63c544e341f582e604b42ca870509a242b40fa85b6841b10843ab41f5841a19b46b68007018e07d44b8806b02d2099419e833f206a192c940859282e702f44bb8003017a05cc20b89cb08cf193c3ef87ad2202086c3f9818196720f6c5ab4173800604b4094c64f0e0a0f441be85c320d2440450140ffa202272a05ec1290b2a02f42288381181621c400b40bd82e604a405e80ff10ae1654438862b109d03fe03b8529104a)) (q (ReplayFast.packedGroup 6 0x2e4c5ab8a9109860f646874215842a2b7a1d9c4b712050d7636180a0855719ec8678a70842b2abc7ad8abc81430e9400c83f716222c2456f903101420dca106c41508320f1c29f40a18aca40c415581f7042a06641238329155e0d7458a84070e66178437b820d01422bac6ff81370c050aae5678b1511c2130c33a8cf4826f162422092630c7a0aac7f08137050d085620a8d2d04290e961fb85b5139600641d283ad8cda14a407743a580320fdc29484050ca60dce5578b09162a2c4455e867506e50e7e25b857686e7178493943718b1210ca18fcb3917262de48a48b5685b308b481885c314162e6c5e28b8315362f240868bfd09860c0c2c2836283cb1dfc28240978cf215246e5401b8a920c7a00cc01b00320ff202dc6730fda1aa41dc401b955e006600c81e505b2006c38b86090cb21a9c389401b80b616d402d82d90032079400d8097029e0dc41b98659160d025e35b8873074a0a1c4f090130d3a1fd421c92170dc9006e0f2801900b60b6456e865b073e006c1be809704dd0e7e00c81e515ba10fc00dc01903ca2b7432d86730fd2016c16c801b159a3c0c119c3d124a5006e326801b0465016e16c8019001e016c4398afb0cb20eb202dc00f03ca006457f82d90cda1cfc57d86730fda1ee41d6839f00b61da494082290bb649b42d6858517190eb600c86730fce003c0f28aff05b21934353882e85b30b641d689e285b30b642da81e516260eb6494801886af16247d74337924a0d5c4e14313866e155c97742d98032003c74e4215a322119200cc01915ed07862c284028033272c00c8e3f05b207940f0866d0032091c5888d6d000e106c4bb8f791612085420383130a5638ba189c66d048e134491c83ad1c1620a470e8253018e03a462a41e183c2272a0f1c66103c5078600c82d9048e0ecc1fb800503c219bc26b814f0f1a0c3c1c241e185b20ecc1fb8005048e23841948b090ca6278c7bc86610cea21e420381e083c727f4405905483c315443b58dc917621ff43c081e303c20af42f58f6919da141a00cc019139502362a484c91ed21e043c187890f42429c2b490b5085a124c4ef82db1e9e2b3a00cc1e505b20c4c1fb8247162235b44bb8aeb1612085420b88cb22ee21cc0638a6919ca2b3c00c92d11f02450c86c84b10119006691d92a700321cb220bc6531ef215242648f690f021e2478b90a702ea10b420b8a6906060f142c291e11f01105e336830f073e016c94083768627272c1d983f7000a105c1898aeb11c22b3c2628cf4879f01cc2d186d50a5d0c4e67283f705b2194c12389e31ef210f462690d8842312d4770401b89a219b42c4821119623a5459b8313061e25f400d83ce82bf16240af443d893604a21d7c3af21e90ece0f28b1086cb45445ae431f898a19e41d942db8a9213143328f69080e0c7c3c042d9925a0794588826b801e4baa0f2c1e5048e183c2de41e583ca09ac16c8af10cb224a457c887314c219ec1ea42d995aa196c1ea89290ce618c433d8af90fda29843dc805b15e208a42038e4484d72bdc0f2c365087a119c82889091252278c439826b0c9a12843a282d91aba0f5482f82d705b6243c40f881b090618b40e186c119ca1bcc7768cf503c9119e32684a10cb63ddc33985510fce1fb44f186a9252218443628916887b0d94496441f801e339456343e596ce2df40798b7886cb0d941f2440f845249b21b2c2e30cda1934250841f081e18a431786591d9a19f46ae8873074a1adc3a185db14ca0a1c34a883f070e40ac1b2440f894219cc3f686a90c22176c7f283d514ce103c245441f8c1e16da171c00f1d3a0b8c4948b0b0cb20f5471f818485c71934250860f06b2465c3f686a90c22176c171892907aa0cac5858ae1166e23ec20384b518290f9620f83e4887340e401583ef24a5107e4e58b090ca612841fb841f0ca6128421c8421086a357221cc653094225dc21c85091ab910e633f83290bb617942f1883f04ce103c3298d390cfa1d143a182db14d221d443c8aeb0776427c0bd9028886b1774586441f80b608a43628d5d0c2218c4314914c881f1624336883f1846494c34a91ff1dfe134489e43f7801e2c021f2c3e507db194c4e543e596122c541d8c4a1034d0a5e14b8e70875b093c12d8e0b18aa342c2e68e13052a335a18fc31f1ea90cf62a88557012608c440687810f06128c24b83370d121dd43d085ed0fe215ac08a8eac867734cc8ac42ff8aa20bfa171c4a105c62b8473f8aec863f1e0c1e887890f420eb217fc5690fa64172171c4a10cea069c5ca8fca85b31f547e582d90ca6243a159c58919623abc74a897c855f194c2b0427d87ce0fbc4be400f801e10f213cc1750be5049e1f0812684d719ec48b4237862210d2112c439101d0866059843b094e138a108c311046e32f410c420f8bbe2ec2106c661044906062ef8fd50d0d02360468e7280b30f7402c40bd87b645c422f400f801e02f443d40e58cda34646b680071136031c072838b0aed05662bf820c8297130c72641298cea3f5a035c4b507e614ac03540ff99360cda007c6e30006003c0a580ff0002165422c8873017a4b441ee818081ff003c000814b000602f432781290afe03fc1ee802d13ae2d1c4bf865f043619f43ee872f0eee41d432789f081ff02f400181290afe193c07f802d13ae25fc10d907281ff) (q (ReplayFast.packedGroup 6 0x48c07f836915b503fe01c925302020f445b483590ce61f9c07f87751f4a2e1a091c107011601cc29580170b6e091c1488e250fda1f943548f010246062409b888111062d2459441899c4a1f9478087ed0d522e444358893169104de71287ed0d522b6c76c8ad4824738943f28f010fce1dd401c82370b12494c81b83d107ce00ac0a3812309ce13b4260810f0c7a05bc1bd838304c20cfa091c03916ca178407f839c820f022c56f41018cda08dc2c49253206e09f41f381890c9600ac79a81070c163eda07fc2370b1218f481b8758811701cc29585b7011600e425a8b4501fe2d745c08bb517862d0c89a840723223b8207fc52b00722d1425a8c1b020203fc5ab8b3916f204361ec9130820314ac01c8b45096a306c8188b3724a63b841e884f10d363d22045c1010cb6022c039852b002e16dc123800f065204341e892530b4615f49658acd155a19cc1ef87e70fda1dd43dc83830f4e28044e381ff080e17a4717822f0b5d04367818acc8203022c039852b2062005c2db8b8114122ed45e18b430246130c332840702022f1c2c2810d0b464b2c09b8e2e821b101c1e8919103260c74717410197862d0c5c08589206e062416d8ba8811701cc086865b0ce61fb43b087e70eea022c29580170b6e04041c1826e8323101c0f48e2f0642271a080c2370b12494c81b83d107ce00ac7a4814702022dcc5928f9b16f505b62c49037031104360458073002e16dc08680ff17822de4501867703e903fe29590310cca03fc2d1857d25960614203816d182e2dc40e389f6830b40c401689d7038e2c8a0b6c6652062101c1f280f3182e38bc26189c7026f0c8418e8db281ff14ac1e89191024a101c07f8c1722622dc2092cb23098600b469140ff880e03fc1f2410d8a5608dc2c49253206e0f441f3802b028e0434080c66d0202182c5fb410d97062d1c5db810d01ff128423e408b80e6022c07f81b30ce61fbc3f28f01024a2bd41898aac824b022c2db81b300e6494c1e881250ce61f9c3ba8f4915990496045807301ff2e0450488ad115e2ed45e1833d1685022e04581b301fe044e33f832a81ff19fc2db808b0c0601cc3aa8b090a5603fc2d192cb1dca101c55740ff8a560f448c88ee509e2101c07f8b30811716dc92983d1036601cc04581130ce61f9c3ba8f4916de2c7c2a892e882272ce45bc861b175d022e00b85b724a60f4459b85890cfe01cc2f08383014e022c8cb910b1e161f9c4e08ac50d0622a2045c1b30a5617c43428ee3100e477c2784073802e16dc6268039168a01cc0458b99173627bc5c98653024a044c5cb41258cda08dc2c4925306f604dc74a83e9024a0acc1a1408b8b6e313401c8b110b6e313401c808b161104de0659252822719dc35d408b802e16dc626803900e6022c089866d168a12d409b85a107e20fa48c880cb12fa38ec7708dfd080e354c19089d6826f44e42d1858b164e2692089cb47176e03cc5e4408b807208dc2c492531d2a0f441f4887712fa0dec325866d168e2edc5058b5f15363bdc3b08fdc80e716dc626803900e62e6459589ef17122e4c32983b080e716dc6268039162219fc33a85b7189a00e45a2808b175e280c5ab8ec700e5022e17f8af680e7194c6e540698a9208c200cc6790ad9005e007801900d204dc293814f002e0cdc3518039080a01cc2de8ec10b4600141874017826e053c00c851b0a4e01a40078ebb01160afc00b81f7000a05b420f8ae31606043c08940179546005a045c019026e053c293818501160dc40c2c019026e149c03985b70d460d720b5c407051104de09b800f00d20cdc01c8019030a12b44818137030a0064256816b140d06162de8137826e16d40348019001e2a9c0c28ab703220dc600b8068830b04dc00c81850cda34646b6800711360e2c1cf418580d2003c58191970cea1f9c0078137003216cc6908ac6826f16dc034803900320dc41d980690b6e0dc47668185026e0caa0c2cecd030a0f521b8c06906e2005a1dcc5291aae21dc37443718b6e01a476686c306560f541b8818486ef14a420241919efe018c563406980d200640c883771a3219b424a85bc86ef01a41fb8191000a16f20c8c0190322346433683771ada001c06384b318190e968a483d908110dde03485bc8323006403483f703220d963378527029e339438083ce861f3674297419180d2006456f88e112ee06442de8855061e124c25690d91b0e2b3c1ec9149227e30aa187cadf140e264c86c8acf0986278c33a9150832301a400c83f713c619d447089770b7a0d9424984ad21b221540c890311eba2b3a0c8c1fb03e612ac0638571070a0c3c1cd83a5257206441bb8345236605548ec419191e606448ec43a58b121c2a1b2c01900d216f44bb816b21b223840ef8adf10aa255456783d92476130c731416b83f607cc1b2913322fe40ec0b5436583f6138c0f9861f208a276487a816b868a05742b940df81d234aa050c589069e43b42d180271fd901a61fb85b500320fdc05086b70a4e053c351807306ba01a4045c1f723ce05b4889808a80d3037c0a785270daa05ac034802b0a3a0ef42d1435d8d6e037c2938215241a479c0fb86d4842b01a401583e70b4502861fb85b513960e9400c80a1042a2e645a18b8109861b0c1be8a990cf60ecc1b2421581420e9400c835d07662b3c1be82151672) (ReplayFast.packedGroup 6 0xd6a02dc0170702016c00b803706fe029c90e802106f201542e1810f0006302c09781210a1e16f42d180a101260d3c70c90ed07a20f04146853f0516035e47684f11ec607b467440cb955e2b3c55e88e115be25dc22383a4814f005c01b805500b600840018d59025e048428785a306160f445578acf15ee2c2456f81731629024e696841b091e0d9a02dc6c9002d012e3fd87f900b6248a01bc103002f005c1c1800f006e012c811836501fe012c01b8093024604040c4866510aa101c00b80a70cda346400386a71ada0bbc0638f8103f61a7c2c28a070bb643642d587b32291029e07f8037009621540c4809302460404203801706f6029c50390d907b21e2c23e40a7806e07ec0f9804b13c604043328407014e43641ec914908fa1de424987b9039215cc82a815d1f0245041a28d0b1635029e01b89cf006e07cc00b804b095a07240fd89e3020219940ae9141068a342c58d8f8120aa1eec3c291b90226203c11283af1de1024e01b804b002e14a42de8a2906f615d42de85290202035c29481f3032e09fc42a8189080e024c2948ce68127278c0c481130ab202441778e9b191a373c12d88ba811b178426184070cca3d247aa847d0ef21dcc2ae84a50ec21ee4780877f085249b48178feb0a09016e888892e806f005c1c180170002016c07f808d0a56012c42a818913ce005c1488101080e024c3368d6d06f6029c00a8025005216341889139227a04e420c82a10db234a47708e2f1a9a063c8b584a30642373409b80371a19029e07f804b00b6062442a808d0202024c3368665080e048c29589e7002e029c06590d909363d4a065cd6d047e20a43368184814f130c1e880a71e9204943b9813b03c9024e09184c313ce278c04985570f021fbc3ba8f73247613a2046c04b00b621540c489e70202101c0a8866d038e00a42c683112272404420c8039019637f46588d4d1c5e044c190808c838f012c07f801702a20dec6b6866d00b621540c489e7047e2fdc414818f038e436424d86a71f0219dc8c68f7d0226111c88a41c787d606120c4d05115bd06162898d3082a3016c02589e710aa04044f18c4d21b200e456f8551216a078c3d08f810ebe111492940cb819614aa09bc311011e0a8c063823b2245049696a852e82473bb45674113a1162baa083c64d07d904063048b0881ff012c2de40ef880e4852053c3e704fa0fbc05340e589ea0fa459340a78056051c5fb8e970691022e3228e9510ed01ce2a68f6b1af5016e025800f066e0fda025c0170002012a026c04d1041012e02d85b500b6012c045800f15ae01cc05380e51605029e55b8aa71c4a1f9c3f287750efe4524563852907462b8c8dc8afa80e7022c007805b15ae005c0258aa70cb612bc1b08afb0bb6303c2038b031c4a1fb43dc85b104520f32025c05b0b6a022c0078ad715de012c55b8073001e016c581866d01162b5c32d86730fce19348a3825d15f901ce32d86730fde1e8c402404b8116003c02d8ad70cb62bbc33987e70eea005c0538b030cda0e0c12e8afb11b22a9c203917515c6012c5638c9f138e45146ad404b8cda09741bd804b00e60ad2053c6752319022e135805a80e7108c04792e480b7029c0458ecd00b6430c56d405b802e16dc039808b0072313405380ef1d9a016c5668b1301fe0f4478140ff8cda168c323812480b700e4626805b0e9e365a02dc6730fce1dd45688b0b1e920f4402d8b0e81df3b3408940a7802e16dc0458039189a01cc2578ecd046e1624929879f206e0f441f3802b0ce6051c1c187e70fda1f9405387750f721dfc08080ef01fe2b72080cdb915a103fe76680ef15b2075c2f08387068a08a42d6863709ce2b02077cf4915922a7c8dc8ac281172c4408080ff206216dc0458107024603bc5958b97169a19dc2ee9272824740c45e0831f0cee1a6a077cb150e9e40c421087dd0f56199407783d10b4615f46c78185128207a478789c706062a52077d0310245022e56f85b700e603fc080810701160f440778bc116f219dc898408b802e168c2be86470c7e022c092cd19070621844d5837b08ca0e648b4868c81df01cc00b80ff02020f4409285b704fa199408381370cda346443089ab06f6108434680ef0aee05442ed840f192d05468188d4e826f2e0c8a59130820f2b7c33f86030eaa06cc08385a30afa4b2c33a9031030a04dc5bc81c7140504de33a9031159e101c2618e3106c60c744e5410787a219d4092810722622de2083cacf1e921de43dc81e91619040600b80730b6e494c1e880ff2062091c1488101020e2cac5b389ef17363cc43cf867b095e2d3424e8475140a380c3ae811503ce10aa083c101002e01cc2db925307a203fc083813716f20dec2618d0f152104de00b9031162a0dec091c125080e048c261847d093a0aac6914123969629ec8d5867b0a19041e92983d1095e0dec3cf8b83020e170c691410195be16dc92983d101fe40c40804107898218f44a041018cea1f743bb8f49159d03fe00b80730b6e14a407f815107e20fa41dc897d218a099c1d68123020e040432989ee82472f145058bc9045a194c0f04107802e16dc039852902a2464407f867f0eaa180c08086531832280c20389d6820319fc1bb837281ff08dc2c48e950771022e8188b8314162ff48a581c680e7022c56e8107011601cc29580170b6e))))) (q (q (q (ReplayFast.packedGroup 6 0xb44348408f84da0c1409d408da15615e203fc38106f2063a03ec22700f900fe0079087000600fa03ec663071a1a1c403873b241e10943e6407380a618fc03985b500fa1a442d0858905a2181c246850a80fb014c31f868d00e70dec626807300062c2402985890afa16d4116800102860b640d9807d0d0e20243d580b50b5501f6007923e80e7014c2c480a080a71afc05180530142168c051808f00e61afc029807f011a00048c881cb07a216d400180ef019214ac0b381f304ca031c1678239059a1a4c03e40c983be04441bd800100062c24818800f1976050c8438151012a130c37580c90f6a0642077c5a31612028c23186bf00a600042da810b000222da064c77509ce2df45208b7714f5028e03982a7001e028c04685a306f600040e583d10d7e16d4001824708a61654064814702da09ec11081f301de15da0a3c711028e0b2402b83aa828f28943488603247e08b47148e8d1a060fec72940c9814612bc03982a7001e1c44132808d0b4600040e586bf0006190433880c9028e07cc0bf41478002051a0bfc0c705961a4a077c49301dd051e1e885770926117429f80ef9c6a050c843815101de4b32064c001232221f49468aab1f4e489c2bb816508ba1a045128b090222227c0a180b5880e0542051c00f0d7e168c03980010a560a9c04691910b6a1c4413280a301d612f2051c003197638d40a181511442101c2508ee0811b168c039837b0002072c1f386bf206e0e0c00180c50166030c05182a7016a0a3c012818f0daa003c0468a25022203240fe852b194d03261bd80c3018a0ea4153828f004a00040e589ab044a49d47b68c76816b10ec82786808147028c2d1846300e60a8c35f8053018602cc000837b03960f9c81b83830b6a02d413080c9144a2c24085857303f9042e2bd8b0d15ee2b7c58880f3155d032606180c512fa431410a8f61028e19b48cf40b58002000c132800f018a091401286d50a95028e2d1846308c201cc35f8053018600048c8837b07a20e0c001852b044a12442ed857702ce0994114800f1c6a050c8438151259a289404a926d0f663e92046c317249501ce00080730146168c1e886bf0b6a000c349800f00fb32ec71a8143210e1044046815080e701f405186810b4603241e886bf0b6a000c05a81d903b607540078a25161201cc2bb84930002050c8438f4102a101ce00181710a561d3480b807302d102d61bd800f1801028e00782e50b6a028c14f925880e7043c65d8143210e104451092cd094201ca051c5a307ce01f417580c905ca1afc81b8003070602d4345817f014602e40618b1d0216192c0fe852b09b6144436a8168814701f417285b5014505fe17582e50b6a05fc303837b245a318417b817082ff0b9406186bc816b168c03e82eb01920b9435f83830b6a02d42668f5f1a6a02e43358b1902170a9400640b580fa0b942da80c30147181c14f901280fb0bac12f85a301920b941f383d10d7e40dc2da800300fa1174000829f01463ebc2e98443016a32ec71a8143210e0544203847d0942038451040b5874e25f483d40a38b6a028c2468f5e8147168c000837b07ce028c05a82e50d2619047d880c303b2493a051c29f06f616d434685a308c201f41f39037014605fc1d581db17d5028e2d1846100fa40dc2298291021609f4512822d247e38a468180a31905042e000807d0b46192c89183470eb2042c51286dd045a48fc0888d471b8e067c68141c9831a258a0e3c663071a30e20ddc267064a14ea0cbc00f0e3d06260078918830b003c843417396da2d441ec8b2e82bb003c80c4151801e1e4456f41438286053e4db800f25e5050e007800312322aba09dc38d0b8904de00790da825f39d458a4125801e0d42091c0210cda0d42090c5b50b463dec064861e822716d4080c00f01ff00841a840b5801e19c2057cba1148e08ac49e40a78ff600da050c00f1449024e0078e34810f194c3ef405b8436085c4d780031229013605880af075100ee3f387e50f123c0401d404b81820ada01bc11f125d005e77d8576802302c437a400f802e00dc00786df00421faa007c0370006005c05583790702003c008886706fe48b401087eb017202dc05a807d00f239a48d985450a32021a008c0370042005c05c80b5006e1fac1c08003016e02ac03e8079001e0ca473491b324b6151c91a800306fe46c405c80b7016a02ac734801100f601b4026852b0b7a183c025404d90ce0dfc1bc85b8806f00dc026801701721362026c04d00b6005a026c01719ca003c433922d017202ac25e804d246e211c049884d10ae01f403b92c500c60f44306409390f6005a026c01710f6218c42682e3125222ca01bc017001e219c02685b5006e024c00b887b00fa01dc766884d10b6215c33987e70fda1dd43b09149109e34dc235849307a23bcc4364093802e003c43385291946005c05c9178806f005c01b805b809a005c00785b510cd0136228887a806f016c00b8037245a02e4055807d00ee12f4026884d10b6215c78183d107b2183202dc017017202dc01b922d1946016c3368056809b0134453405b802e35bc17e83cb009b22ac44c88b1114203cc4434037802e003c433401780b619bc27e801700060c6c194803706fe1b241c085830dbe49dc0a7820706f20154104802112ee01348c281bb0fa232ac0a186db0e6e) (ReplayFast.packedGroup 6 0x5c26f80f700da15dc25586170c3a034406b806708de0db416940d7815e135c0658b090c9200c4320801701fe191426e84d100aa43b42d18047002616d4069804b09be0d3c02480f700da15dc30e80d107a213048a5818b01ad012e32280af09ba134402a90ed0b46011c024834f0c9200c426b8641002e137c2da80f70196004c1bd811100da063c2bb80c100964b9a08ecd051a1216a467041199cb23b7c2d48ed481ff02bc02a85b509a20d3c007824081ef0014057801300aa253c1be80310aee3634255885917e9039e02a80310026434c2bb40af8026028407f805500262c2408c867f000a02bc48088e911ce23b447b80f707b243f48a987c0815f046407f80551612004c88e85b5023a003c0578ba5167e2df41ec89f4815f02bc5b68935128e2902057c0af02e60f64218893111de28ca057c12b015e039a095c5e70b0a10c487e916702561f140cf90f0825710c48138c4321f9047602a8abc8233044c58a410b9cc2093471840ff8062361a07dc00f0ce2221207bc90111ee10c447440d79a46035a07ac301032503be25981f88197004c0504055940e00c600981f703e6038c02a80310a4e14a40b1832706fe192432380fb10f6168c2a088eb019500c6071800300aa00840078379247e00c2073c44704a101ce039812481bb197c3328b9a81ab434c88d858b0b45027e0078a5680bf003c9714013a45a004c256805f0f96027c02f80130b1212b48e785b51ead027e2c4829f21d502762038ade80bf281c009c0ef245a004c30f85c90aee004e02f85890b46011c024804301de00e458480150b6a355407a801301aa3c9420d8617013a20fc04f80d110960012068c0a700da0dbc08c818e813f16242d1809d0c2e20fc259805f009203bc2da80f500263c944729005000a034444a8fbd064e0e12036c1a1013e227a02fc05f0b6a01b478e80e70aed017e02f85b501b903d62da837f0249029e45e80330491017e916805f0c2e17242bb405f81de162430f805f013a168a02fc05f0b123a0429490ec80bf16240778f25245a15d402f8d2511ca276441f405f8aea34942b986170d02017c0f989da80bf03bc2da85730c2e20fc68590050aea03542c48f2508360a0c07a809d014e017a07ac83f05063a0471683f524a5029e00780a681df038c077801506f20dfc10540ef800603bc2c485a3077e0fd41bf8529032903be30c868081ab0354071c5b5024903760c48aae81ab149c2c485a306f20e042b98617013a3a04970409f961224e42038930808301042da80d08083027c06a804101a10356220884325464a142ea81c9031617e45118d290659010604f80d501ba289402040dda19e0dec1be80dd095212c430e86171b1a0e6c47c818b17be34a206ec46909c6038c657404181aa010423283d101b9016e02d8a4c81bb2c3416a8b008083035404f837b095a12c430e861706fa037480b903303fa03bc6b784d1008234a42a283a1031a2f641698261046a03d40b484f307f103d61388ca081df21c469480e987421a4a06ec4ad09260de484c80dd0a7e135c09740dda296037204fc09f0882035206ec7e11e023f2c97640d586f202fa04fc36f0a8501fe0078a2a80e319842a884c30cea194486480bb02521fdc5d887fd0382036c3c28477057a03d42814065a00a02fa01dc4c5007501760078cba80a3019461140419ada187c2fb8768806f193c163403391e2101c473403181d200cc72880310496389a018c381006e03a4018815b00660cbc0738379117217346648895002601b2018c03701d2350c0198e5106f20c6c63f8381006205bc08d8dc300e203dc02080511d161d1c35686af1f261bfc08e837f13da011c7138eb104023fc46524051863601040e980ed03fa0dfc17a89ed252a004c55181528083350c6e180f7006233fc66486cc806f04ac07480ff06f2010401b805101ba31fa028c0e9006603fc1bc8041006e3944028805d1d160ab406a809f1be2244c497881f065e0cd408d8dc3037a01fc35686b30d6a1b0437c872703d60b842aa84991e0d01fe3738e2680bb0104074803300ba055403f405d80ba03a401980ff06f2010401b8e51063637c4077871502e2046c6a040efa1a2389c14887030dcd027e06a82ad02aa027c6c28ff91b850376074803302ae01fe1978912808300cc020807f18c60964707407f8496094c62c404180824124074803302ae0cbc41d80ff145a20dc1bc8a0d00820584087831b1e3a03bc1c783910276391c7358de31ae203740998a1b021611c423984771cca01fc72e413b907620dc087831b049e37b46be8ea501b604cc50d810b08e211cc23b8e9f1d3201fe926807e82172f5c36091a10e620d6a077ce51049e3a2a074c0ff075603461bc812480ff39bc1278ea8806703fc068823d06a236541bc8037226e0e04085871501d231fc0198f51058200941bf8f95202a3d5c03f8d40806700cc73d82031d160d0410f91fc81d30d4407f80d1047a36541bc803701d20d041bf890881d30b040748c9c81a308f407f83511b2a0de40778f510582042c012825906fe3e5480a82f313a63d5c03f80e901a103be07f83511b2a0de4085825501dd042e1a880ff1c4e042c91f80550e3d042e1c08e27015a48fa077c0ff06a236541bc8e8b247e0e0402a80ad0e3d023e2c285e7011d03260f880a38d1a)) (q (ReplayFast.packedGroup 6 0x28c057805c8147003c2ca8459004202b440c81851ece054432d86730fce1ea45128383014a117c203809b22ea028c02b40af8cb619cc3f787a30fda1aa400780ad03323ddc25085530c2a18442b782b10e320364368872480a33dcc049401380a201bc32b8013015e0612060c00f17e502be339904d0285014600783810159004e00780ad0702003c0568f6700de28942df803502a215448858e250bb61fbc3d18013029e42d404d8135015e015c6c68050815f38943f787a30aa242d43f2877f2216200c15e86571cce02bc8dc8f77080217ba009ce250fde1e8c3f2877f0fce1e24885855110060af432b84c109a2004c0ce850100ae120478b843701821c32076c00f015a0e040768929013903b63a08021014a196400780ad0ce61f9c16e80210b3d03ae010803481cf161485e8ed880e7057403989fa81bb02b40ae40db8afe0c3206bd07f0ace2e6a06acc130325007e00f91f081a7106420d802902910346001809e81970f242bb40c983f2031c34782c30c3d03162508142803f009400f8c8b2095030606d81c48163101c77040af8cb623d2053c00f0f2102960078dbc81470104434409f801e1e5a04ec00f0821026e0078a18812b003c8414073801e406a037c00f01f101b6890809480cb003c89b4057801e4b32029c65108e9013e33c8d80809b16146c54035801e2882013c6530fed00565528da12329004e0ce83311005002e013800b0aee013400a80c1002647ec30381cf00d9004e00a9033001615dc026884b140e01940c18012802b009c00585771b1a03bc6c6800b0aee3c1400a803500a61904336853f0a822f642db816901d6013a029cd8d001615dc7828015009a1a4405180c701d6003c1d490d7210100d60058577009a18fc2e58056804f1a34320853f0c7e002c2bb802706fa1a6401a8009009f088c2d140358d261a34320854103b20054005802706fa3ec416682a9006a30046f58bcf202e2f6429f84150c7e15dc2b2852d08b2014c1c185d3144a2c24039911b085a124c139811900de32ac04e811d009e0334708809b1d1d02766f48e11199501be4c18e15133d014e34686411215009e0058693006a1a343208541179e076429f863f0aee01bc0c7802700a6174c8698073940e16da029c06f0d32002c346863f004215dc026800910020e1402985bc80df00540058693006a1a34320854103b2405c5ec853f0aee0e844ed80eb02d101362428489097500560058577013e122401080a5013e0134005857700e601bc596884b241615d42948801027247ec0788015101e173c04e40a580e60de4026800b1096172c2ba920b0a521b542db409f80e6172c01a868d0d2619042a08bcf0ba501ce026800b0aee01cc50384a700ae19042a0809f0d2607641b6874a813f002c2bb8073094e00842ba804d02ca05f403682cf04ca049202bc0a300ad01ce026800b0aee01cc3468489013e21ba039c5770aea190429f802100e6434a04fc00b0d22028c34681d908de181a039c529028101360268641035e1502026c691009a07640c3800f21190136348837d00e6003c02640738a861a3400580a30aee1224032814508822002032c84b0695002e6c6800b00ca06ac2a085430c821ffc06440658016482c04f8065040a19046c840658016008490581611b1a40cc05286410c7e14fc2a080a70ae6349445a83a10d2601cc032844321ea4ae436a8ffc814f058c00540a58016058c411409fa19a00d48678d191b1a07dc5438c68813b0a9c1c2400b801e002c04e80a5013a027c00540a583aa0084425868d0c8214fc2a080bf0752031405f851703ee147a04fcd8d0bf631a204ec00b0d221a4c32085fb0bfa15040fd888c8137073423f84ff112e45ca005c00b0b6d01ce07686910d261904162853f091a0272005c00b0a8614fc0e886410d220db4846400b80161a3434986410a822f3c41f807306da2fe2039c1f7004203141d08895004e112c039838480170024246800b0136181a04ecd8d111a2764804409b83f607cc266400b891a028c30080210c821504005838306f6225401380730895002e2468d8d01622aec05186410a8218045128b090c7e190c01082cf0012002c04d8fe71976050c97181851eb6054204dc021035a0e1486b809d0136446c2d1409d9f8a168a04dcd8d08da0fbc89181be80db01bc503860680b7016c4ac40678b02112202ac6bf0071012e264840c805f3eb40174047a07e1b3c22f40318936116c706845e802f12d45ed4013895621bc36381dd00cd0026009803100aa02bc07b80170aee363c79c81090956185c090800910de1a4c5ec836d03b23a440b440178b6a011c00b80fb015e015401880130aee03540524047806234ec0234049967e101c5cb4047808e032c557404781962c2404e85b50092011c1bf89e2808f004c065804900aa2d7c2da894b015e03dc5848047041a026c4d4808119c608ac04f40498092032c0098b0c8093032c58480dd0b0a179c2d587b50f7e02bc00b8d66808f0374474890111ce241c47890550f6a1dd43df914921fa23b421684c6802f032c58485b501ee02bc01880130c82191432484d7002e03fc2d180d3008e00cc4808907117a029c2f386190216323a023c0ff01962c2405784d7002616d432285a301a6012c26e84d100aa43b40238049069e039c32480310c82) (q (ReplayFast.packedGroup 6 0x485457540518036011c01e800b0c7e1a040288f190b45014601e863f0ba60144164869280a300f40238681087648b400d805100a707cc6da40518aee006a023c03d003618fc2db85f50ba2011c256843b239e03940708044808f006c005866b007a16dc31f85f50ba21054336888f0e2201a44a08b0901f6116413983f3080e39546088f491dae16943b98e3700a2011c51b4051949a03d45c7403d8cd619b400d80fb001628944a0803d00a22c2409c911d0042195422c807307ba14d41808a2702962912028ca25004227bc08889fa807b00f400d80090093008402e403d823219b451583010036002c335894116120084818803d1bbe2e5a01ecb09086a006c3358301001644744a08b09004240c432a803d080e02f41b1403d8602377c59f401b803600fc010801b00a21f9c01e90310092014c786876a8093008404d403d8036004c010815d007a0084089805c807b03ac336801b144a047422985bf0026008433586550ce61f9c3ba8789014e1fc47a4803d01de10dc77c849907c5006e01090310cd6195431f8b090232006c035811d01620c0406a80e701e6012433b8585020a2e24261875116621ee40f441059612177433b866b020a0694550410596120c042618dde80932c245d98b9717762cfc02484a120e211f2079c0e70162006c035811d02322c3433b8b090cd61954010812109860542073c0d5003601ac08e8b090cd62b140738b6681ab00840c28123003601ac079811d020a2f1c33b80d4820b048c00d806b01e60474020842101a903ce08e8b090b0a04e42da8bc681ab04640588301003601ac08e81230cd6195406a8b97178e247c2da86271775035608c80b116120084818866b060241ac6ef406b80d602c63368a2a80d72bdc07d806b024616d405840bd8b0a2c32058c06902320c04584866b016215fc29583f304e60352058c069023201ac1808b09004240c4335863f016217d42e884150a560fcc22c82730f4902c62618b091bbe2eea035c66b00d601a458480b1170202f4073cb7d01e62c8a05ec0b116962e0424f866b0a5613c459b8210816301a405880bd01ce130c08c8301161219b43358655020a36ec8c8852b096a2d1489e8ee125ba169c73541058cd614ac25a8b451835039e05e80690162130c08c83010cd61954584852b096a2d148c88ee1183611ec02440bd80d202c4261866b1a4614ac60940b18c7e41c2051c3d9028501a6335802102a1006e08c8b090cda19ac32a863f0cfe250400d80691e5e2d9c5c28b4d15420f64097914309ce2e5c3bc81130ede1aa40828b9880d3006c584866d0caa01a45208a49148e28dc2a4816b146501a600d8b0900d2028c0588143017a2d42058cb09014615fc2ca806902320c0401090310255028e034801b0cd625040588b6d16ea2d2c2a48b090cd6195459184f101463da465a842d0f062df48f087a11fbe2e02058c06900362c24058814316a2126c7a540b180d20464180801b0cd6250458480212062195431f86790a9202c45aa80e7026a17d42e8842d0146116209acdcb177d039e2438139069902c608c80690a920c0400d866b12822c2401090310caa02c4073858516b22cfc024828881cf15241e28263069902c60348b090cd614ac59b8135028501a608c801b0cd625045848655158a2e745a980690afe16145d68bb3022614ac59b8b31096a2d1405840698cf20c040db8dba803719ac08c8b090cda195400d80690276039c5628bad1766052c598413b92822d9c0978aa081cf2c2400d80690272039c3368a41149a294c0a58a32827315fc2c28bba81cf046418080690036447433589411612008481887d70ef6039c1e28b6d207e2e7a073c45900d3006c0a1866b0232048c5848021206219b432a80690b6a04e2034d11d128201a45c48a491766101c1808c6c80d344744a08069148a2e5c18080e680d312840798b7d00d22e9209ccbc7176a29545cc8ba90b0a0c041e24135880e1524771412f948a2e145c783010cf20e5a095c3c508b1006e335811916120084818866d00362b145b38a4116da0c040958b750afe0f14591412b958a2d9c5b685490a5613c459b8ee2803719ac010801b02a1023e335808e8037008481880eb00362baa090c3011ba10476320863c823300844e54111938e052c4eb410d8f6a16ba085c52924e213d2084cc4d0a5503fe032891d0006061207dc021030902967a3913d063101c605280708153029405440f9814a1a5a07bc0a51f7103962dd80df801216f204fc7390f0e05e40dd83ba811f0c6c0a8408b8116039427b406580ca03dc1aa8b0101f2091c047813301be4b2401080f706aa2bdc1bc8a69001e48fc58a8247013e1a2416e880681bf003c569408f80ca03dc1aa8b01155e03e456783dd004203dc1aa8b150cea0dfc8c3897680cb03dc1aa806513960dfc07b835512ee2c2407b822b00420d5458a8247001e0de41d5923f14d2023c586824324a6382412c825518ba037c72040f9848e049207bc07f1252091c03f8125004201ba078c67502190196123806481df008402b40ed852a0a6470940d9a162112a057c49f24a60f446fb82811ab9029643c800f014a20ec41683550006207a052c879001e0d4c41d40a38a923be42648665080e43e2009c5950026008409b8247006a003c05680ed08b220640c28f6702a2) (ReplayFast.packedGroup 6 0x40400382ed1a36004412e86410c7e006c04780148023001c8ae801107524012019c0e1025e0114089803302be0404123860f01ba0c0c01090990b0a09b409d8075005a0f0a03ac03d0436161404380471476086c13683030e361cf43e0829d0536104c8ca916d076e033c0bd838900e9021e10d830309a2255c39e87c108262f841db4045804203d2019c143000200840af80b500da04042da8021001a054409780e1007a057c010909905da161433b8305131e00cc07782fb1bbe0f442608014806719dc0af85850042426401987d7254a1e143da85af06661412019c677007a057c2c28305131e008417684c1030a00541e883b50b31005627a84f902ca0992006c1010042057c11485b5007a42640198a67001a000403680210afe050c00a80b50afe16bc3dc8086802b04d43b58407021900360198a6701ce04040a1825f04c2057c2da803d0afe008484c8711045200340a280f101e602840ae8667060a0054335813501a6101c2d78e131ce2319c3da821d042647f43d487d90d5a0f4c26580f8802b148410484c100290036019800d01cd00ce388888f0c7e1644290400d820216d401e815f01ba19dc0ac400b9c26335c14a8e1c800f002c0038033139e00340738009007a008429481430eca39340c240078bea001c0198ff306f6281c1738bf88067042c08840078bea0464003825d0016032a003c5f5001212b4003863f0b7617448e7843b008a15dc0ea8692800f333c00380328233333c01680070066002c96887650216011c33c8009007a008408e81190d4e047c090821b0cd20c043b6815e8217058c08580e682c7002401e814307b60b52085c10b02c300b412e410b84ba114c00585f50197068c31f810b0ba1003680b85fd0cd645dc25680cb001900563a887b70f861cf400a40598cea0272014c0291b4d004e009805880d7004c03540618026018209cc0130271035e00980d680b7004c02d407f802601fa0afc013161104f6009813c82bb004c0da415b80262d120abc0130b850556009822c82a7004c91f414f802648ea0a5c01322950526009888a828f004c41a4145802620ca0a0c013102d04ee0098874826f004c43d4135802627ba097c01314d104ae0098af68247004c5884121802628da08fc0131305047600989de8233004c5a6411180262af2082c013117903d600989ca81e7004c4da40f1802626ba077c01313d1039e0098b0c81c3004c51540df8026266206ec01312ed035600989a881a3004c41340c980262c52060c013141502f600988e08163004c48340ad802624ca053c013132102860098950813f004c486409b8026231a04ac0131221024e009892c80630f6c018408f88ba1bb2045c4d1008d01f639480468027003c00940738a7e011a037cf7d008d01661c1831b001e00f41be80590b8602744bb821b14d228ac18186630286024c7bf81850afe1db44c784c502a2011c29391ca80b30c6c7bf8185007a462c016815102860164049406b801e48fc18d809d0a52149c0c2815101ae050c07883dd00be06048848a2b008e29a403e8b0c80c719d416385c1176101563a68046807f126c0a1403d832e000c039403b9de6050a01cc0d102a100be00580468027022c00985b5144a004c01c803b00260ddc009802f007900ee0358143081600ec32e83531382128433987ed0fd21aa401f864d0c22176c47d801d008d00fe01c80128077004c0a18055005e00ec4948a4300c628e201dc055002600bc205858900d6050c01a806f007e1284712803b097e011c2a8863d09ae054202ac0130b120152045c13700d7008401ec92900dd004e0358013015a00f48e3806b002600f40058143015a289407f83dd00ca01bc86f8e250fce1ea4045837d0eb6047c001919b04d20e0c4ad408b8d56017a01ec14300d6011c045803d01fe18843bd87ef1c4a01ba045c06b00263dfc056406b82ba000c0cb406987b6050a030c5e11611015e24e814280a714a40454047808e015a028c3e11b621e72023c00300ca2482021c3dd028500f6050803d008600be2c4802f004200d40c280931ee641c43f387750226008402e8fa5060e3d2404a805f0e52029a021c021001e037201ec37d004200bc009815d007a003c512802d070600e4394925302be44841e884c10ce61f9c3ba84e701fd00f60178013004205740078a250042061404a802101263dcc3f3877504663e92017c00b00420254017918b0f8e008432d80a6801b12b46c9800b25a215dc1c58309001900ce2fa84ad1fe6032c06482f101c900be0178021001e061451280ad1b320574782858902a241c4781402f8042002c3268185012a026c00e87771e8a0302016c02d0232006c0058655004200ba016c0210036002c0168655005f1f1c04a402d808e00f492983d10036002c02880090cd6250458480fb004240c4016838306f600cc08a84eb0ee61ddc017801d151100be04f8aea805b19b4028803d008e006c00592530c461c44029913d0cd63d1c1e8800912822c2407d8021206200bc1be8033022a13ac3bc877b0d5200b43408eb513661a4c059804300c20992016c5db0fee19e40168ba91ba62d42019c8f1120a23a40198f5911cd014e00d80df008d014600d803d008e48b402885ff0c0201a4029857680d3006c0058047007a494c1e88493161203ec0a1808f080e)))) (q (q (ReplayFast.packedGroup 6 0x660008021006a037402280e7005e005c13680211fba1f0c00c85c700bd00662ee815e800303ac00c8001002e00f4017867b004203740af80450606016410d804b02a100060108019213200f4075802f001e005c33d80f5060600040af806d0672054200cc0eb004200640928589245a00bc007801706be3c1406e92530056014c294855f244e2ffc75d8442805700840168d891e8e02940424019a45a03ac0178021052200640af805f030a3c14051815100ae021c90980888033005c1af80211efe0e1200bc021003200bc01a8049002e0064017812f0042019c1be80750fee1dec3b886ef00d2008c00380dd02a202f40408457085a00ac04580791b5e0102015c185029e1fc200cc019017a0df40974019801e019c0978023002e013403a80450092023406e87f70f1e1dc408880390056006478b803d03361d22046c49f022101d60108106809b008407a80e1004200d4034804d00ce04040978023011a14a49138bff1d7604dc03a80c6811b005c32987f70ef6033c06f404d802e194c3ef87c3017202cc061808d0d1a0134034408d8042019c00b86530fee1bbc320802d23b2361c08781df01ba06a4040805e80eb0e840748443059e01d404c80e6805702bc05a8456802f04bc01080f50cf200bc010803506fa02f403380dd00ce01a41be808d007a020433c802f0c6a001c091802b093e022c15d8016811b01a40408679005e0df4033867701ce001c15c8123093e005a024c007009101e63fb8771021e022c27c83d102b61154216807280d3008402f406786f604ba02dc00100470df401140518c721122015c31b01ba053c07f821b07c20c8c3d8872d0ef60142011c023063600140a7805b000e008c18d809d0cea0374092802300b6003c2da803d043600aa02dc05b01da008a02dc00f01ba016c011831b013a008c05e80e1004f194c18d86750fbe1aa43f08f01004e1bbc3be872b0c1e0014180813b029e0c8c03382d70532057c0d4905d015200a2033c15f0bc2184a02dc0dd0046016c05e40658cf219dc03e80e680b7001407d805900b619e40678cf480b70c6c01a800501f60454329803100aa01cc0ba842d00b6017c03e80e70cee1f843de8def02bd016e040839308ad016609b8f048057194c3ee872b06460c04070402386f203d200fc0e70296019a002d2c9000a00ac000801f1b82016401e8f3d01ea086c06e401f8046007c02d815a80570f441ca4023899e14942c38007259200040118005007a016479e4023872a0f44002803d000e057c07a82fb043602b200fd2c91ece01940158023000a00f4292839507a2118c22e82d501ce48c4391801f20ee48d200fc525000a0e5400f84cf18e2369c1428a2e80cb00140158079096a0004003803d1ece017c034806480f303d400280010a460f446e0803d00260196327805f013a037436980bc80b700141ca83d1099e00f416a80e7014e057c33c82fa80570e54002810307a20014000803d02be16dc17d80070cea2fbc67580c0800b149436580050266038a002cc4d000a00ac2928ffa805700ac099805f00ae0172015c05b1b8200aa02dc0050a4a3ccc893815b005704cc0af809d0053017408381a6800b00141be800501fa003c098839507d200a4916858900560c5c2c78285224e090c11a85b506ad00a60028131189a03f407380290b1a143c03c8064805300141ca83e9029a04c40998525189a03f4267805b00f20c5c46991270a2a30fc05f844b005212340aa808d02b63bba02dc0e7000a0e541f481310266149462680fd00ca0c541bd91271bce057c037805b012a017c660809b055e02c204ac0a101aa0abc08f40658cee0e541f484cf1b4626cc0a48141008210c4032800101a1019606986531e2500166268001000a000c7b38384800b04c40078d2f01fa143c2de80050b460004003815701ca0f440998065027a0252076c31b00b9037e07f80a309cd03660519108809b176c221815f009a039a006c0030019034e1bc8146810b021432540cf898a03ea065c0c90a7a038203ac48d00e902d621880e6815b19d406a4043808600f204fc0611a790256056809f012a330c08240a7806601ca047c08b00e502262138142810f101c0a140858a5a138203ac52d0899016e296844e808f150402340418a8e011a019c441008d00c626b80468053121406c4023804600a2012c06501ed006e33d8176800b001c0024015a4a60f4450240118a52322a005c00b002233a41498cee802303b414b400d80ca024a003c00f000e0df4006400780ca057c007800d002a010400880070126037409580bd022216d40408143006200f200ac11300360f4401e801505aa039a00ac015001e003412e863f06d5006e00a800f001a0094346863f0cd60dac00d40258042003c00685f5017e176c2fa861701ce011c010811308ca00f402f806906e9005602380110042003c0039005010a044c00a401b8226011c0088021001e001c00ac15f01ce00f484c8139217e050c07a803d00b6086c18080df078a029a008c00f06f6003601980e71096003401980e70bea04fc006803301ce04042fa8ccf000e008412b843b002a187c17882e912e2097431f801b111e0a1c1c28025002209dc67d812d03de06e200ac00d0066039c12b80211e320e14008c00d0066039c044912902c1003601980e7001a) (ReplayFast.packedGroup 5 0x86c33a864f0fbe1f7401b8bb10a6e018c787871d0e5610b42ed80e70afa0c8c2ec819f0361006e0038005003200340a8809d001e0d7c0a9801b102a02f200dc00f00320d7c1d58153000e00140068151013a0054294806f02361e6200ac007000a054401a8689100e1cec07a8e4b02ea005200bc019013900560378007800e048c00780170036008407f80bd0636053c00f8015019219d406e80e10176009c01c401581ba194c00780e10602008c3ee872b0646086c00a803c804719e4015802f007204ac3f8815f14b21de410d8761007a494c1e880c50075007e00f867b00cd007e010800f01c20c6c00b814f01fe194c00d87f70ef6008c1bd801f09d60f449298042804703241bd809f025d008600680f48037006c07380230042005c0a780ff004a016c01c40259a4e039a011c021206203d40978303001e038400f8ddf02bd007e01080f501fe130c26280250071006e07380ff0ca2032400f9147100e006c02580170cee053c1bd8023017600e200fc0e70192177c07f86510cee000c049801f06f60cec06e401f8bbe04bc69e807e803740bc0af4017801e0df40038041002e054c329812301c2032433180611f7d005e020800717ca010418d8185002e0e0c06e4017808204bc329867b0fbe1eb400b803d22c2057a00bc041025e006c07380410ca604bc33d87f70ef61f8439c802d24a60f448848f49002e00e200dc6530cf61f843de838301ba44b40af40078036002401e800d01ea014c0978007019219d407f804d20621dac3f088070e72003c0a9812501c2427c33182671f7e176c01884491b4a007a018c009007a001c0648675043603741768ff3024e044200dc07f001a40c407f80070192014c097812b009200e41c681c7003600c40ba804680a7001c064867501fe01341bd8023226200e2026c00d01fe038c021404b801e054a024c4ef00e1011606d815e80830e0407a402b80ca0002012c653005a000403e8a67025e42bc00bc05504f21a42000c02101ea00040248069002e19ec3298ba30042005c000867b00d2194c3f087391fba1dbc01580050092003c0a8809717f6372c04585530a9e04ec070807300de10b40ba85311c960f5c14a8389004900ae01080f5002e008481880010aca19fc024800702b600ac073805f030a19ec3f087390fba1ddc3ef876f01b2028c5fd8dcb140a47a46fb845b1e92348c0e180cd022e10b4217856309821e4c02086b902ea4884041402b8042017c01090310002012400b867b015e006600385b68003001c010805d00320004075802100be0e0c073815f005e10c401080170cf617746f787c31fba1f7c04d862504e9)) (q (ReplayFast.packedGroup 4 0x1401c864f001f0094095400b803e006401e864f000e00140058039003a0322005c00f06f2006404e803d0c9e19d43b58781001603d401a8675000e003c1bd808b003e00f400280dd007215446788c3113fd003e010831b00160064007809d025e054c00a400b8026001c002800b06f6009c04784150035009e009800b06f6004200dc01b025d004600c803d0c9e001c0028039017a0324027812e80170034003801f000a14a413880dd002201ec03b80ab016e02e46c982f9083a002a008c03d01ba001c2948271002600640028011001e02740a880d701ea009c10c8591083a006c09782850bae10b401984c90ab200da013c21b0cea001c327802301ce001c00281510a52022c2ac820f139e017200bcf7f000d004e020837d0026005c1c1831b0032001c002800f02a2037401a8153004d007600e87831ccd005e18d8016804f00f433080070c9e1a2461c88070116166a012c03f0251007e00f8041000e001418d8151010e057a00fc0070032003401e83ff003604bc1bd80dd01ea007c045809d0cea00944ff857f02bd009601e864f0032003404e8675001e03d43ee86390c76032a011c64f0fba1cac29491d909ea043c1e880510645007e0038005003200340a8809d0ab213241ff801b025e0dec06e800f01ae00f405e80e10602) (q (ReplayFast.packedGroup 3 0x406480110012003a008c12308a6000406480570052057a005c0e30007002c00c803d0c9e001c002803901920444001837b0026009409580150246004400680f5003601ac04582de802b000c01e864f000e001401c80190192002c088801306f60094095801b0a520b7c04884d30839000e01e80190192001c00280390c9e000c1be812f002a04ac277807e802b005c001c0dd007a00640648675002a000c0228092802b00f400c80c90016044400a80dd01ea00f410d8007017a002c0888019019219d432786d704ce008c01e8019019219d432787e10f0e001c00280390c92022c8508559002227e44524015800e) (ReplayFast.packedGroup 2 0xd0002044400380030012002c09180f50ca60ddc33c8007000a00e409580c52535002600480c90006001c0008111000a022c01781092435002600081110016048c001800701ea194c1bb8007000a00e409580c50251000607a8653000e001401c800308a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32831 : (runProg 6 (evenMask 217) (s32831,get4 s32831 0) p32831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h54 h64 h76 h82 h94 h96 h100 h111 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s32831 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5409 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6511,Z1767,Z1767⟩,⟨Z2866,Z7474,Z2866,Z2866⟩⟩,⟨⟨Z267,(R Z4477 u100 100),Z267,Z267⟩,⟨Z1062,(R Z5557 u124 124),Z1062,Z1062⟩,⟨(R u7 Z1996 7),(R Z6853 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3228,Z7673,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z421 65),(R Z5052 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),(R Z7006 u111 111),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3491⟩,⟨⟨Z623,Z5264,Z623,Z623⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5786 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2512 57),Z7259,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4140 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z886,(R (R Z5436 u32 32) u96 96),Z886,Z886⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,⟨(R u57 Z2933 57),(R (R Z7518 u44 44) u82 82),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4668 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1105,Z1105⟩,⟨Z2047,Z6892,Z2047,Z2047⟩,⟨Z3322,(R Z7720 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5119 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1302 28),(R Z5668 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u111 111),Z7055,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3546⟩,⟨⟨Z663,(R (R Z5305 u115 115) u124 124),Z663,Z663⟩,⟨Z1594,(R (R Z5830 u115 115) u124 124),Z1594,Z1594⟩,⟨(R u116 Z2589 116),Z7298,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4370 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u115 115),(R Z5471 u124 124),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1905,(R Z6765 u82 82),Z1905,Z1905⟩,⟨(R u121 Z2956 121),Z7579,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4927,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5608 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z6932 u82 82),Z2083,Z2083⟩,⟨Z3382,(R Z7783 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R Z517 u12 12),(R Z5176 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,(R Z5704 u100 100),Z1386,Z1386⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7139,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3595⟩,⟨⟨(R u7 Z713 7),(R (R Z5345 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5864 u115 115) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,Z7364,Z2731,Z2731⟩,Z3805⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4442 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 Z1006 116),(R (R Z5514 u32 32) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1957,Z6812,Z1957,Z1957⟩,⟨(R u57 Z3030 57),Z7617,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,Z6963,Z2131,Z2131⟩,⟨Z3443,(R Z7823 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z583 76),Z5231,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,Z5753,Z1461,Z1461⟩,⟨Z2426,(R Z7203 u82 82),Z2426,Z2426⟩,Z3656⟩,⟨⟨Z762,Z5373,Z762,Z762⟩,⟨Z1729,(R Z6219 u44 44),Z1729,Z1729⟩,⟨Z2830,Z7417,Z2830,Z2830⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5415 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,Z6581,Z1777,Z1777⟩,⟨Z2875,(R Z7492 u82 82),Z2875,Z2875⟩⟩,⟨⟨Z272,(R Z4536 u115 115),Z272,Z272⟩,⟨Z1072,(R Z5564 u124 124),Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z6863,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3234 u64 64),Z7699,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5060 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z7015,Z2217,Z2217⟩,Z3501⟩,⟨⟨Z638,Z5270,Z638,Z638⟩,⟨Z1564,(R Z5800 u124 124),Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z7264,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5440 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1842 u44 44) u52 52),Z6719,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2938 57),(R Z7538 u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4708 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R (R (R Z5593 u32 32) u96 96) u100 100) u115 115),Z1129,Z1129⟩,⟨Z2059,(R Z6903 u82 82),Z2059,Z2059⟩,⟨Z3335,(R Z7729 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5123 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,(R Z5676 u100 100),Z1341,Z1341⟩,⟨(R u76 Z2281 76),(R Z7064 u44 44),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3564⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5312 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1600 u96 96),(R Z5835 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2632,(R Z7308 u82 82),Z2632,Z2632⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R Z5492 u124 124),Z971,Z971⟩,⟨Z1919,Z6786,Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z7597,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R (R Z4953 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6937,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7788 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z523 76),Z5189,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1390 u92 92),Z5713,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2402,Z7146,Z2402,Z2402⟩,Z3610⟩,⟨⟨(R u7 Z720 7),(R (R Z5349 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5871 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2744 u54 54),Z7371,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1025,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1025,Z1025⟩,⟨(R (R Z1974 u110 110) u118 118),Z6823,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3034 57),Z7622,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5010 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1215,(R (R Z5629 u32 32) u96 96),Z1215,Z1215⟩,⟨(R (R Z2159 u44 44) u46 46),Z6975,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3452,(R (R Z7837 u44 44) u111 111),Z3452,Z3452⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5236 u32 32) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1472 u30 30),Z5760,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7215,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3668⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5380 u124 124),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1746,(R Z6277 u44 44),Z1746,Z1746⟩,⟨Z2838,Z7436,Z2838,Z2838⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4070 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z859 u82 82),Z5421,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1791,Z6603,Z1791,Z1791⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7504 u82 82),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z291,(R Z4584 u124 124),Z291,Z291⟩,⟨Z1076,(R (R Z5579 u115 115) u124 124),Z1076,Z1076⟩,⟨(R Z2024 u111 111),Z6869,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7706,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z446,(R Z5086 u124 124),Z446,Z446⟩,⟨(R u121 Z1276 121),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z7023 u44 44),Z2225,Z2225⟩,Z3517⟩,⟨⟨Z647,(R Z5283 u124 124),Z647,Z647⟩,⟨Z1569,(R Z5807 u115 115),Z1569,Z1569⟩,⟨(R u121 Z2551 121),(R Z7275 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4284,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5445 u100 100),Z940,Z940⟩,⟨Z1879,Z6732,Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z7551 u82 82),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4724 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R Z6913 u44 44),Z2072,Z2072⟩,⟨Z3353,(R Z7772 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5136 u100 100) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1347 28),(R (R Z5691 u100 100) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2308,Z7075,Z2308,Z2308⟩,Z3581⟩,⟨⟨(R u94 Z686 94),(R (R Z5327 u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1659,(R Z5846 u115 115),Z1659,Z1659⟩,⟨(R Z2638 u52 52),Z7323,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4429 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z5502 u115 115),Z976,Z976⟩,⟨Z1923,(R Z6794 u82 82),Z1923,Z1923⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7601 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4980 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5616 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z6942 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3418,(R Z7795 u111 111),Z3418,Z3418⟩⟩,⟨⟨Z538,(R Z5206 u124 124),Z538,Z538⟩,⟨(R u28 Z1396 28),(R Z5730 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2407,Z7162,Z2407,Z2407⟩,Z3627⟩,⟨⟨(R u71 Z733 71),(R Z5353 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z6015 u44 44),Z1712,Z1712⟩,⟨(R (R Z2766 u118 118) u125 125),Z7383,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4456 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5540 u124 124),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3069 u115 115) u124 124),Z7636,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5027 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1227,(R (R (R Z5633 u32 32) u96 96) u115 115),Z1227,Z1227⟩,⟨Z2171,Z6986,Z2171,Z2171⟩,⟨Z3458,(R (R Z7850 u44 44) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5241 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1485,(R Z5772 u124 124),Z1485,Z1485⟩,⟨Z2498,(R Z7223 u44 44),Z2498,Z2498⟩,Z3677⟩,⟨⟨Z788,Z5391,Z788,Z788⟩,⟨Z1758,(R (R Z6387 u44 44) u82 82),Z1758,Z1758⟩,⟨Z2849,(R Z7457 u44 44),Z2849,Z2849⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R (R Z5432 u32 32) u96 96),Z879,Z879⟩,⟨(R (R Z1815 u100 100) u115 115),Z6649,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u116 Z2911 116),(R (R Z7508 u44 44) u82 82),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z296,(R Z4616 u124 124),Z296,Z296⟩,⟨Z1088,(R Z5584 u124 124),Z1088,Z1088⟩,⟨Z2038,(R Z6874 u44 44),Z2038,Z2038⟩,⟨Z3318,(R Z7714 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5115 u32 32) u96 96) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1282,(R Z5659 u100 100),Z1282,Z1282⟩,⟨(R Z2237 u111 111),(R Z7033 u44 44),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3524⟩,⟨⟨Z652,(R Z5296 u124 124),Z652,Z652⟩,⟨Z1579,(R Z5814 u124 124),Z1579,Z1579⟩,⟨(R (R Z2581 u52 52) u54 54),Z7282,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4318 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,Z5463,Z948,Z948⟩,⟨Z1899,Z6755,Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7556 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4906,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z6923,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3373,(R Z7778 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z491,(R Z5163 u124 124),Z491,Z491⟩,⟨Z1358,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1358,Z1358⟩,⟨(R Z2319 u46 46),Z7101,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3589⟩,⟨⟨(R Z700 u110 110),(R (R Z5341 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1675 1),(R (R Z5855 u115 115) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u116 (R Z2714 u115 115) 116) u124 124),(R Z7339 u44 44),(R (R u116 (R Z2714 u115 115) 116) u124 124),(R (R u116 (R Z2714 u115 115) 116) u124 124)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4434 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6802 u44 44) u82 82),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7609 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4985 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R Z6953 u82 82),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3427,Z7803,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z576 76),(R Z5220 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5748 u124 124),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2413,Z7182,Z2413,Z2413⟩,Z3649⟩,⟨⟨(R u71 Z745 71),Z5363,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z6079,Z1723,Z1723⟩,⟨(R Z2771 u125 125),(R (R Z7392 u44 44) u111 111),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1050,Z5548,Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z6849,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7654,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z5038,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R (R Z5637 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7001,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3472⟩,⟨⟨Z609,(R (R Z5246 u32 32) u96 96),Z609,Z609⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5781 u115 115) u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z7234 u44 44),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3712⟩,⟨⟨Z799,Z5404,Z799,Z799⟩,⟨(R Z1762 u100 100),(R Z6435 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2855,Z7463,Z2855,Z2855⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5410 u115 115) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,(R Z6519 u44 44),Z1768,Z1768⟩,⟨(R Z2872 u115 115),(R Z7476 u111 111),(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z268,(R Z4479 u100 100),Z268,Z268⟩,⟨Z1064,Z5558,Z1064,Z1064⟩,⟨(R u7 Z1997 7),Z6855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z7674 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),Z5053,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5642 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u44 44),Z7008,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3495⟩,⟨⟨Z629,(R Z5266 u124 124),Z629,Z629⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5788 u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2515 57),Z7260,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4202 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z5437 u32 32) u96 96),Z887,Z887⟩,⟨Z1825,Z6715,Z1825,Z1825⟩,⟨(R u57 Z2935 57),(R Z7531 u82 82),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4696 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1110 94),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2048,Z6894,Z2048,Z2048⟩,⟨Z3323,Z7722,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5120 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1313 u30 30),(R (R Z5670 u100 100) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2269,Z7059,Z2269,Z2269⟩,Z3547⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5308 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1595,(R Z5831 u115 115),Z1595,Z1595⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7300,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4372 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u115 115),Z5472,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1908,Z6773,Z1908,Z1908⟩,⟨(R u121 Z2957 121),Z7581,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4935 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z5609 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6933,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,(R Z7784 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),(R Z5181 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,(R (R Z5705 u100 100) u124 124),Z1387,Z1387⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7141 u44 44),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3596⟩,⟨⟨(R u7 Z714 7),(R (R Z5346 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5866 u115 115) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2740 u54 54),(R Z7366 u44 44),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3806⟩⟩,⟨⟨⟨Z164,(R (R Z4444 u32 32) u96 96),Z164,Z164⟩,⟨(R u116 Z1015 116),(R (R Z5515 u32 32) u96 96),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1963,(R Z6814 u44 44),Z1963,Z1963⟩,⟨(R u57 Z3031 57),Z7618,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4990 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u32 32),(R (R Z5626 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2136,Z6964,Z2136,Z2136⟩,⟨Z3445,(R (R Z7827 u44 44) u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z585 76),(R Z5233 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1464,Z5754,Z1464,Z1464⟩,⟨Z2427,(R Z7204 u82 82),Z2427,Z2427⟩,Z3658⟩,⟨⟨Z773,Z5374,Z773,Z773⟩,⟨Z1735,Z6265,Z1735,Z1735⟩,⟨Z2831,(R Z7419 u44 44),Z2831,Z2831⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5417 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,(R Z6587 u44 44),Z1782,Z1782⟩,⟨(R Z2876 u115 115),(R Z7494 u82 82),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z286,(R Z4548 u124 124),Z286,Z286⟩,⟨Z1073,Z5565,Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R Z6865 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3255,(R Z7701 u44 44),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z431 65),(R Z5061 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z7016,Z2219,Z2219⟩,Z3503⟩,⟨⟨Z641,(R Z5272 u115 115),Z641,Z641⟩,⟨Z1565,(R Z5802 u115 115),Z1565,Z1565⟩,⟨(R u121 Z2541 121),Z7266,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4262 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z5441 u32 32) u96 96) u124 124),Z926,Z926⟩,⟨(R (R Z1844 u44 44) u52 52),Z6720,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2939 57),(R Z7540 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,Z6905,Z2064,Z2064⟩,⟨Z3337,Z7769,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5124 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1343 28),(R (R Z5678 u100 100) u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7068 u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3566⟩,⟨⟨Z679,(R (R Z5314 u32 32) u96 96),Z679,Z679⟩,⟨(R Z1601 u96 96),(R Z5837 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2634 u52 52),(R Z7309 u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4422 u32 32) u96 96) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u28 Z972 28),(R Z5494 u115 115),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1920,Z6787,Z1920,Z1920⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7598,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4966 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5613 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6938,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z7790,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z525 76),(R Z5192 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1391 u92 92),(R Z5715 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2403,Z7152,Z2403,Z2403⟩,Z3611⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5872 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z7377,Z2757,Z2757⟩,Z3824⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1030,(R (R Z5520 u32 32) u96 96),Z1030,Z1030⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6825 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3056 121),(R Z7623 u44 44),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z367 71),Z5014,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1220,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1220,Z1220⟩,⟨(R Z2161 u46 46),Z6976,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3454,(R Z7839 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5237 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1475 94),Z5761,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7218,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3672⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5381,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1755,(R Z6279 u44 44),Z1755,Z1755⟩,⟨Z2842,Z7438,Z2842,Z2842⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4072 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z5423,Z871,Z871⟩,⟨Z1802,(R Z6615 u44 44),Z1802,Z1802⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7505 u82 82),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z292,(R Z4601 u115 115),Z292,Z292⟩,⟨Z1077,(R Z5580 u115 115),Z1077,Z1077⟩,⟨Z2030,(R Z6870 u44 44),Z2030,Z2030⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7707,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z457,(R (R Z5089 u32 32) u96 96),Z457,Z457⟩,⟨(R u121 Z1277 121),(R (R Z5651 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z7024 u111 111),Z2230,Z2230⟩,Z3519⟩,⟨⟨Z649,Z5284,Z649,Z649⟩,⟨(R Z1574 u32 32),(R (R Z5809 u115 115) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2556 u115 115),Z7278,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4305 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R (R Z5452 u100 100) u124 124),Z943,Z943⟩,⟨Z1885,Z6733,Z1885,Z1885⟩,⟨(R u57 Z2943 57),(R Z7552 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4728,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,(R Z6918 u82 82),Z2076,Z2076⟩,⟨Z3355,Z7775,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z482 76),(R Z5146 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1349 28),(R (R Z5696 u100 100) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2310,Z7076,Z2310,Z2310⟩,Z3583⟩,⟨⟨Z689,Z5332,Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5848 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z7326,Z2639,Z2639⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4430 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),(R Z5504 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R Z6795 u82 82),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7604,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4981 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R (R Z5617 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z6947 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,(R Z7799 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z545,(R (R Z5209 u32 32) u96 96),Z545,Z545⟩,⟨(R u28 Z1398 28),(R Z5736 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2408,(R Z7163 u44 44),Z2408,Z2408⟩,Z3635⟩,⟨⟨(R u71 Z736 71),(R Z5357 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1715,(R Z6047 u82 82),Z1715,Z1715⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7384 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4458 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5541,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6834,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7637,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z386,Z5029,Z386,Z386⟩,⟨(R Z1229 u96 96),(R (R Z5634 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2177,Z6987,Z2177,Z2177⟩,Z3469⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z5242 u32 32) u96 96) u115 115),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1487,Z5773,Z1487,Z1487⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z7224 u111 111),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3707⟩,⟨⟨(R u76 Z791 76),(R Z5395 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1759 u100 100),Z6423,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2851,Z7460,Z2851,Z2851⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4137 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z5433 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6675 u44 44),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2914,(R (R Z7509 u82 82) u111 111),Z2914,Z2914⟩⟩,⟨⟨Z297,(R Z4632 u115 115),Z297,Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5586 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2041,(R (R Z6878 u44 44) u111 111),Z2041,Z2041⟩,⟨Z3319,(R Z7715 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5116 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1288,(R (R Z5661 u100 100) u124 124),Z1288,Z1288⟩,⟨(R Z2238 u111 111),Z7047,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3530⟩,⟨⟨Z653,Z5297,Z653,Z653⟩,⟨Z1590,(R Z5816 u124 124),Z1590,Z1590⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7287 u44 44) u111 111),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4319 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,Z5464,Z954,Z954⟩,⟨Z1900,Z6758,Z1900,Z1900⟩,⟨(R u57 Z2947 57),(R (R Z7557 u44 44) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4908 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,Z6925,Z2080,Z2080⟩,⟨Z3375,(R Z7779 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z493,Z5164,Z493,Z493⟩,⟨Z1378,(R (R Z5701 u100 100) u115 115),Z1378,Z1378⟩,⟨(R Z2320 u46 46),Z7112,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3591⟩,⟨⟨Z705,(R (R Z5342 u32 32) u96 96),Z705,Z705⟩,⟨Z1680,(R Z5858 u124 124),Z1680,Z1680⟩,⟨(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124),Z7347,(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124)⟩,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4436 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5510 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6803 u82 82) u111 111),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7612,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R (R Z5621 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2125 121),(R Z6954 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3428,(R Z7808 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5222 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5749,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2415,(R Z7184 u44 44),Z2415,Z2415⟩,Z3651⟩,⟨⟨(R u71 Z748 71),Z5367,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,Z6083,Z1724,Z1724⟩,⟨Z2825,(R Z7394 u44 44),Z2825,Z2825⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z5549 u124 124),Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z6850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7656 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z5041,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1233 u96 96),(R (R (R Z5638 u32 32) u96 96) u115 115),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7003,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3473⟩,⟨⟨Z615,(R Z5248 u100 100),Z615,Z615⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5782 u115 115),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7242,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3713⟩,⟨⟨(R u76 Z802 76),(R Z5406 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1763,Z6469,Z1763,Z1763⟩,⟨Z2859,Z7468,Z2859,Z2859⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5413 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z6577,Z1771,Z1771⟩,⟨(R Z2873 u115 115),Z7478,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z269,(R (R Z4506 u100 100) u124 124),Z269,Z269⟩,⟨Z1067,Z5559,Z1067,Z1067⟩,⟨(R u71 Z2007 71),(R Z6859 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3232 u64 64),(R (R Z7682 u44 44) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5054 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u44 44),Z7009,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3498⟩,⟨⟨Z632,Z5268,Z632,Z632⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5794 u124 124),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u57 Z2518 57),(R Z7261 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4204 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z888,(R (R (R Z5438 u32 32) u96 96) u115 115),Z888,Z888⟩,⟨Z1831,Z6716,Z1831,Z1831⟩,⟨(R u57 Z2936 57),(R Z7533 u82 82),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4700 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 Z1116 94),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2049,Z6895,Z2049,Z2049⟩,⟨Z3325,(R Z7723 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z473,(R (R Z5121 u32 32) u96 96),Z473,Z473⟩,⟨(R u94 Z1320 94),(R Z5671 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u76 Z2272 76),Z7061,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3548⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5309,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1597,(R Z5833 u124 124),Z1597,Z1597⟩,⟨Z2626,Z7301,Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4392,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u115 115),(R Z5479 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1911,(R Z6775 u44 44),Z1911,Z1911⟩,⟨(R u121 Z2961 121),Z7582,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4939 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5610 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6934,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7786,Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z5186 u115 115),Z519,Z519⟩,⟨(R Z1388 u92 92),(R Z5706 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7142 u111 111),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3608⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5868 u115 115) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2741 u54 54),(R Z7367 u111 111),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3808⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4446 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R (R Z5516 u32 32) u96 96) u115 115),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6818,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3032 57),(R Z7619 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4999 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1209,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1209,Z1209⟩,⟨Z2145,Z6965,Z2145,Z2145⟩,⟨Z3446,(R Z7829 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z587 76),Z5234,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1469 u30 30),(R Z5756 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R Z7209 u82 82),Z2454,Z2454⟩,Z3663⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5376,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1743,Z6269,Z1743,Z1743⟩,⟨Z2832,Z7423,Z2832,Z2832⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5418 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z6589 u111 111),Z1787,Z1787⟩,⟨(R Z2877 u115 115),(R Z7495 u82 82),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z288,Z4560,Z288,Z288⟩,⟨Z1074,Z5571,Z1074,Z1074⟩,⟨(R u71 Z2019 71),(R Z6866 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7704,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z436,(R Z5071 u124 124),Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z7018 u44 44),Z2223,Z2223⟩,Z3505⟩,⟨⟨Z644,(R Z5275 u124 124),Z644,Z644⟩,⟨Z1566,Z5803,Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z7272,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩⟩,⟨⟨⟨Z35,(R (R Z4263 u32 32) u96 96),Z35,Z35⟩,⟨Z935,(R (R Z5442 u32 32) u96 96),Z935,Z935⟩,⟨Z1871,Z6725,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7546 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4721 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z6906,Z2070,Z2070⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1344 28),(R Z5684 u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2295,Z7069,Z2295,Z2295⟩,Z3569⟩,⟨⟨(R u94 Z681 94),Z5318,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1602 u96 96),(R Z5841 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2635 u52 52),(R Z7314 u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z5497 u124 124),Z973,Z973⟩,⟨Z1921,Z6788,Z1921,Z1921⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7599,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4978,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5614 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z6939,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3413,(R (R Z7791 u44 44) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z526 76),Z5202,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1392 u92 92),(R Z5723 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2404,(R Z7154 u44 44),Z2404,Z2404⟩,Z3613⟩,⟨⟨(R u7 Z723 7),(R (R Z5351 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z6005,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,(R Z7379 u44 44),Z2758,Z2758⟩,Z3825⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4452 u32 32) u96 96) u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1032,(R (R Z5530 u100 100) u124 124),Z1032,Z1032⟩,⟨(R (R Z1976 u110 110) u118 118),Z6831,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z3057 121),(R (R Z7627 u44 44) u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5019 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1221,(R (R Z5631 u32 32) u96 96),Z1221,Z1221⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6978 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3455,(R (R Z7843 u44 44) u111 111),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5239 u32 32) u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u94 Z1476 94),(R Z5766 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7220,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3674⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5384,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1756,(R Z6375 u82 82),Z1756,Z1756⟩,⟨Z2843,(R Z7440 u44 44),Z2843,Z2843⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z5425,Z875,Z875⟩,⟨(R Z1813 u100 100),Z6635,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7506 u82 82),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z294,(R Z4614 u124 124),Z294,Z294⟩,⟨Z1079,(R Z5582 u124 124),Z1079,Z1079⟩,⟨Z2032,(R Z6871 u111 111),Z2032,Z2032⟩,⟨(R (R Z3263 u111 111) u125 125),Z7712,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z459,(R Z5100 u124 124),Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z7026,Z2235,Z2235⟩,Z3521⟩,⟨⟨Z650,(R Z5290 u124 124),Z650,Z650⟩,⟨(R Z1577 u32 32),(R Z5810 u115 115),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2560,(R Z7279 u44 44),Z2560,Z2560⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z944,(R Z5459 u115 115),Z944,Z944⟩,⟨Z1893,Z6742,Z1893,Z1893⟩,⟨(R u57 Z2944 57),(R (R Z7553 u44 44) u82 82),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4730 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),Z6919,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3357,Z7776,Z3357,Z3357⟩⟩,⟨⟨Z484,(R Z5155 u124 124),Z484,Z484⟩,⟨(R u28 Z1350 28),(R (R Z5698 u100 100) u115 115),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2316 u46 46),(R Z7078 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3585⟩,⟨⟨(R u94 Z692 94),(R Z5338 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u1 Z1666 1),(R Z5850 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2705 116),(R Z7328 u44 44),(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4431 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z981 28),(R Z5506 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6799 u82 82),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,Z7605,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4982 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5618 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6948 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,(R Z7800 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z573 76),Z5211,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1403 28),(R Z5741 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2409,(R (R Z7167 u44 44) u111 111),Z2409,Z2409⟩,Z3642⟩,⟨⟨(R u71 Z739 71),(R Z5359 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1717,Z6067,Z1717,Z1717⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7385 u111 111),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5544,Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z6835 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7639 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z5032,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R (R Z5635 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6988 u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3470⟩,⟨⟨Z599,(R (R Z5243 u32 32) u96 96),Z599,Z599⟩,⟨Z1490,(R Z5777 u124 124),Z1490,Z1490⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7227,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3708⟩,⟨⟨(R u76 Z795 76),Z5397,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1760 u100 100),Z6425,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2853,Z7461,Z2853,Z2853⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4138 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z5434 u32 32) u96 96),Z883,Z883⟩,⟨(R Z1817 u115 115),(R (R Z6691 u44 44) u111 111),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u116 Z2923 116),(R Z7515 u82 82),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z298,(R Z4644 u124 124),Z298,Z298⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2042,(R Z6887 u82 82),Z2042,Z2042⟩,⟨Z3320,Z7718,Z3320,Z3320⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5117 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1290 28),(R Z5666 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2239,(R Z7049 u44 44),Z2239,Z2239⟩,Z3531⟩,⟨⟨Z654,Z5299,Z654,Z654⟩,⟨Z1591,(R Z5821 u124 124),Z1591,Z1591⟩,⟨(R Z2585 u54 54),(R Z7293 u82 82),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4320 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z964,Z5466,Z964,Z964⟩,⟨Z1902,(R Z6760 u44 44),Z1902,Z1902⟩,⟨(R u57 Z2948 57),(R (R (R Z7561 u44 44) u82 82) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4919 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u100 100),Z6926,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3376,Z7781,Z3376,Z3376⟩⟩,⟨⟨(R Z514 u12 12),(R Z5170 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,(R Z5702 u100 100),Z1381,Z1381⟩,⟨Z2339,Z7122,Z2339,Z2339⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R (R Z5343 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5859,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124),(R Z7349 u44 44),(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124)⟩,Z3801⟩⟩,⟨⟨⟨Z141,(R (R Z4438 u32 32) u96 96),Z141,Z141⟩,⟨Z1002,(R (R Z5511 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1951,Z6809,Z1951,Z1951⟩,⟨(R u57 Z3022 57),(R Z7614 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4987 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z6955 u44 44) u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R (R Z7812 u44 44) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z579 76),Z5225,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z5750 u124 124),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2420,(R Z7185 u111 111),Z2420,Z2420⟩,Z3653⟩,⟨⟨(R Z754 u111 111),Z5369,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1726,(R Z6087 u44 44),Z1726,Z1726⟩,⟨Z2826,(R Z7399 u82 82),Z2826,Z2826⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4466 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,Z5552,Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7659,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5045 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,Z7004,Z2189,Z2189⟩,Z3488⟩,⟨⟨Z620,(R Z5255 u100 100),Z620,Z620⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5784 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2507,(R Z7244 u44 44),Z2507,Z2507⟩,Z3715⟩,⟨⟨(R Z808 u96 96),Z5407,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1764 u100 100),Z6471,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2860,Z7469,Z2860,Z2860⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5414,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6579,Z1773,Z1773⟩,⟨(R Z2874 u115 115),(R (R Z7483 u44 44) u111 111),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z270,(R (R Z4508 u100 100) u124 124),Z270,Z270⟩,⟨Z1070,Z5562,Z1070,Z1070⟩,⟨(R u71 Z2010 71),(R Z6860 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3233 u64 64),Z7697,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5056 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2214 u44 44),Z7010,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3500⟩,⟨⟨Z635,Z5269,Z635,Z635⟩,⟨Z1553,Z5795,Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z7262 u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4248 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z890,(R (R Z5439 u32 32) u96 96),Z890,Z890⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6717 u82 82),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2937 57),(R (R Z7535 u44 44) u82 82),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4704 u115 115) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2058,(R Z6897 u44 44),Z2058,Z2058⟩,⟨Z3326,(R (R Z7727 u44 44) u111 111),Z3326,Z3326⟩⟩,⟨⟨Z476,(R (R (R Z5122 u32 32) u96 96) u115 115),Z476,Z476⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R Z5675 u100 100) u115 115),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R u76 Z2275 76),Z7062,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3550⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5310 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1598,Z5834,Z1598,Z1598⟩,⟨Z2629,(R Z7303 u44 44),Z2629,Z2629⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4408,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R Z5486 u124 124),Z970,Z970⟩,⟨Z1914,Z6785,Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R Z7584 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4950 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R (R Z5611 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z6935,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3386,(R Z7787 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z522 76),(R Z5188 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1389 u92 92),(R (R Z5707 u100 100) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7144,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3609⟩,⟨⟨(R u7 Z719 7),(R (R Z5348 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5869 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2743 u54 54),Z7369,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3821⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4448 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1023,(R (R Z5517 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1973 u118 118),Z6822,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3033 57),(R Z7620 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5000 u100 100) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R (R Z5628 u32 32) u96 96),Z1212,Z1212⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6967 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3447,(R Z7833 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1470 u30 30),(R Z5759 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,(R (R Z7211 u44 44) u82 82),Z2463,Z2463⟩,Z3665⟩,⟨⟨(R Z780 u12 12),(R Z5377 u115 115),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,Z6271,Z1744,Z1744⟩,⟨Z2836,Z7428,Z2836,Z2836⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5420,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6597,Z1788,Z1788⟩,⟨Z2878,(R (R Z7497 u44 44) u82 82),Z2878,Z2878⟩⟩,⟨⟨Z289,(R Z4582 u124 124),Z289,Z289⟩,⟨Z1075,(R Z5575 u124 124),Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z6868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7705,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R (R Z5075 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1274 121),(R (R Z5649 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z7022,Z2224,Z2224⟩,Z3506⟩,⟨⟨Z646,Z5277,Z646,Z646⟩,⟨Z1568,(R Z5805 u124 124),Z1568,Z1568⟩,⟨(R u121 Z2550 121),(R Z7274 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4264 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z5444 u100 100),Z938,Z938⟩,⟨Z1874,(R Z6727 u44 44),Z1874,Z1874⟩,⟨(R u57 Z2941 57),(R (R Z7548 u44 44) u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4723 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6911,Z2071,Z2071⟩,⟨Z3352,Z7771,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5126 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1346 28),(R (R Z5685 u100 100) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2306,Z7073,Z2306,Z2306⟩,Z3570⟩,⟨⟨(R u94 Z684 94),(R Z5325 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1603 u96 96),(R (R Z5845 u115 115) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2637 u52 52),(R (R Z7316 u44 44) u82 82),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4428 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5501 u115 115) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1922,(R Z6789 u44 44),Z1922,Z1922⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7600,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z6940,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3415,(R Z7793 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z529 76),Z5204,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,Z5729,Z1393,Z1393⟩,⟨Z2406,Z7158,Z2406,Z2406⟩,Z3620⟩,⟨⟨(R u7 Z725 7),(R Z5352 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z6007,Z1706,Z1706⟩,⟨Z2761,(R Z7380 u111 111),Z2761,Z2761⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4454 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R Z5531 u100 100),Z1041,Z1041⟩,⟨Z1977,Z6832,Z1977,Z1977⟩,⟨(R u121 Z3060 121),(R Z7629 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z369 71),Z5022,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,(R (R Z5632 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2164,Z6985,Z2164,Z2164⟩,⟨Z3456,(R Z7845 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5240 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u94 Z1481 94),(R Z5769 u115 115),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7221,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u76 Z785 76),(R Z5388 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1757,(R Z6383 u82 82),Z1757,Z1757⟩,⟨Z2848,Z7455,Z2848,Z2848⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4116 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R (R (R Z5431 u32 32) u96 96) u100 100),Z877,Z877⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6639 u44 44),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u116 Z2910 116),(R Z7507 u82 82),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z295,(R Z4615 u124 124),Z295,Z295⟩,⟨Z1082,Z5583,Z1082,Z1082⟩,⟨Z2035,Z6873,Z2035,Z2035⟩,⟨Z3317,Z7713,Z3317,Z3317⟩⟩,⟨⟨Z460,(R (R Z5102 u32 32) u96 96),Z460,Z460⟩,⟨(R u121 Z1280 121),(R Z5655 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),(R (R Z7031 u44 44) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3522⟩,⟨⟨Z651,Z5291,Z651,Z651⟩,⟨(R Z1578 u32 32),(R Z5812 u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2570,(R Z7280 u111 111),Z2570,Z2570⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4317 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,(R Z5462 u124 124),Z945,Z945⟩,⟨Z1894,(R Z6750 u82 82),Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R (R Z7554 u82 82) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4732 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),Z6920,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3372,Z7777,Z3372,Z3372⟩⟩,⟨⟨Z486,Z5156,Z486,Z486⟩,⟨Z1355,(R (R Z5699 u100 100) u115 115),Z1355,Z1355⟩,⟨(R Z2318 u46 46),(R Z7089 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3586⟩,⟨⟨(R u94 Z695 94),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u1 Z1674 1),(R Z5852 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124),Z7337,(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124),(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4432 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R Z5508 u124 124),Z982,Z982⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6800 u82 82),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),Z7606,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4983 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1186,(R (R Z5619 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2121 121),(R Z6952 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3425,Z7802,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),Z5216,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1409 28),(R (R Z5745 u115 115) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2412,Z7179,Z2412,Z2412⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R (R Z5361 u100 100) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z6077,Z1720,Z1720⟩,⟨(R (R Z2770 u118 118) u125 125),Z7387,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5547,Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6848,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7652,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5034 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1231,(R (R (R Z5636 u32 32) u96 96) u124 124),Z1231,Z1231⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6989 u111 111),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3471⟩,⟨⟨Z602,(R (R (R Z5245 u32 32) u96 96) u124 124),Z602,Z602⟩,⟨(R Z1499 u125 125),(R Z5779 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7232,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3710⟩,⟨⟨(R u76 Z797 76),(R Z5401 u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1761 u100 100),Z6427,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2854,Z7462,Z2854,Z2854⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4139 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,(R (R Z5435 u32 32) u96 96),Z885,Z885⟩,⟨Z1819,(R Z6699 u44 44),Z1819,Z1819⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7516 u82 82),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4656 u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u94 Z1104 94),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2044,Z6888,Z2044,Z2044⟩,⟨Z3321,(R Z7719 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5118 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1291 28),(R (R Z5667 u100 100) u115 115),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2240 u111 111),(R Z7054 u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3545⟩,⟨⟨Z657,(R Z5301 u124 124),Z657,Z657⟩,⟨Z1592,(R Z5826 u124 124),Z1592,Z1592⟩,⟨(R (R Z2586 u52 52) u54 54),Z7294,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4362 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u115 115),(R Z5468 u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1903,Z6764,Z1903,Z1903⟩,⟨(R u121 Z2955 121),Z7572,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4924 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z5607 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),(R Z6928 u44 44),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3378,Z7782,Z3378,Z3378⟩⟩,⟨⟨(R Z515 u12 12),Z5171,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,(R (R Z5703 u100 100) u124 124),Z1384,Z1384⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7137,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R (R Z5344 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5860 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,Z7362,Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4440 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u116 Z1003 116),(R (R Z5513 u32 32) u96 96),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1954,Z6811,Z1954,Z1954⟩,⟨(R u57 Z3029 57),(R Z7615 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4988 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1205,Z1205⟩,⟨(R u121 Z2128 121),(R (R Z6956 u82 82) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R Z7816 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z581 76),Z5227,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1447,(R Z5752 u124 124),Z1447,Z1447⟩,⟨Z2423,Z7196,Z2423,Z2423⟩,Z3654⟩,⟨⟨Z758,(R Z5371 u124 124),Z758,Z758⟩,⟨Z1727,Z6207,Z1727,Z1727⟩,⟨Z2827,(R Z7405 u82 82),Z2827,Z2827⟩,Z3840⟩⟩,⟨⟨⟨Z247,(R (R Z4468 u32 32) u96 96),Z247,Z247⟩,⟨Z1058,Z5556,Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R Z6852 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,Z7661,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5049 u115 115) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5640 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2207,(R Z7005 u44 44),Z2207,Z2207⟩,Z3489⟩,⟨⟨Z621,(R (R Z5256 u100 100) u124 124),Z621,Z621⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5785,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2509 57),Z7258,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z811,(R Z5408 u115 115),Z811,Z811⟩,⟨Z1765,Z6509,Z1765,Z1765⟩,⟨Z2865,Z7473,Z2865,Z2865⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32831 ok32831)
