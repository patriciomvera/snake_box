import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24890 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112160655638556) (lf 155653) (lf 155653)) (node (lf 10625756950164884652056) (lf 1130525563669954602) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 44535388921925) (lf 1693419988130267224)) (node (node (lf 112711552966797) (lf 1035953270701195316) (lf 112711552966797) (lf 112711552966797)) (node (lf 1342096881098178570) (lf 7969669054559328321544) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 9003002017000365523092) (lf 3162407)) (node (node (lf 99516339626131) (lf 125358956118106) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566636692) (lf 7969714098252183502870) (lf 134152566636692) (lf 134152566636692)) (lf 9224371956933029675210) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 134700107366420) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 11953940561512599404548) (lf 1035953273856082082) (lf 8043555118842196099096))) (node (node (node (lf 872488965) (lf 15436316700) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1130512370872401982) (lf 2885984291) (lf 2885984291)) (lf 130305886822541) (lf 1941725)) (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (node (lf 11068316684945203691532) (lf 7674584199774221926408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 135804653068487) (lf 3506491)) (node (node (lf 7822230218758660702340) (lf 138001460928574) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276699) (lf 972859989864153110) (lf 105015911276699) (lf 105015911276699)) (lf 53332690034775) (lf 3375485)) (node (node (lf 18143888236565) (lf 1130491477735243802) (lf 18143888236565) (lf 18143888236565)) (lf 125907840311429) (lf 135255434215590) (lf 8412634115505134338072))) (node (node (node (lf 188423) (lf 9150539918246993887276) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 999907976779907142) (lf 11611185315) (lf 11611185315)) (lf 1513262256791060496) (lf 3482023)) (node (node (lf 10805715085) (lf 117661971955796) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 5903633720499123699724) (lf 11745452199) (lf 11745452199)) (lf 53332287332377) (lf 3293515)) (node (node (lf 18143619768329) (lf 1103503963624030216) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325103) (lf 7453376406470775062560) (lf 12819325103) (lf 12819325103)) (lf 1008928926440472734) (lf 126454038847512)) (node (node (lf 720662262378037388) (lf 1130511269347491872) (lf 720662262378037388) (lf 720662262378037388)) (lf 8486466157489704943750) (lf 679987) (lf 8265123213309972791320))) (node (node (node (lf 106507) (lf 9150422829054728552500) (lf 106507) (lf 106507)) (node (lf 161630826807302) (lf 7231754255613330292744) (lf 161630826807302) (lf 161630826807302)) (lf 14698602707) (lf 3326223)) (node (node (lf 10403111059) (lf 1035947775424675926) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 999876090070286348) (lf 483379) (lf 483379)) (lf 136903762026649) (lf 3490135)) (node (node (lf 88520954912905) (lf 1130517865075179532) (lf 88520954912905) (lf 88520954912905)) (node (lf 5570650179) (lf 7969849220534656024624) (lf 5570650179) (lf 5570650179)) (lf 123709622460577) (lf 1117012563415990362)) (node (node (lf 10805829783) (lf 1130525563267301412) (lf 10805829783) (lf 10805829783)) (lf 1663051) (lf 1728691) (lf 7822194192156302082076)))) (node (node (node (node (lf 548883) (lf 1035944472997429276) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 1103490772168654896) (lf 10805829789) (lf 10805829789)) (lf 1495239061920104516) (lf 140754200461528)) (node (node (lf 918828892453732493) (lf 136351522422836) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102815948431523) (lf 6125012661583527231496) (lf 102815948431523) (lf 102815948431523)) (lf 52232775720983) (lf 3309863)) (node (node (lf 99516339658901) (lf 136354072559706) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228177943) (lf 7969741119849947774998) (lf 4228177943) (lf 4228177943)) (lf 9224371956382669815962) (lf 3359091)) (node (node (lf 102814874558611) (lf 1130494776001740822) (lf 102814874558611) (lf 102814874558611)) (lf 15369543875) (lf 13134604255219359170628) (lf 94568200896536))) (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 1130522266477199422) (lf 11208532131) (lf 11208532131)) (lf 8707854109071898132620) (lf 17249018081)) (node (node (lf 1187857) (lf 117661435084876) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 7305766411889671651336) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571222) (lf 3547567)) (node (node (lf 5838675991) (lf 1130488177992351752) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998013082) (lf 720660609754202138) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 6376087639) (lf 3473789)) (node (node (lf 18143888187405) (lf 1130500273828397082) (lf 18143888187405) (lf 18143888187405)) (lf 1468220762288046086) (lf 1108012517094375590) (lf 8043735262827291246616))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 1130517869235929162) (lf 125905692565667) (lf 125905692565667)) (lf 14027432081) (lf 3227913)) (node (node (lf 11879456905) (lf 9150566961834990714964) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 7453160222693544607756) (lf 1450033) (lf 1450033)) (lf 14564384981) (lf 3490125)) (node (node (lf 48929945346057) (lf 1130485979237498892) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248542897) (lf 999887085186564128) (lf 17248542897) (lf 17248542897)) (lf 53332287299617) (lf 126455917895732)) (node (node (lf 990879889489035404) (lf 936836691275677728) (lf 990879889489035404) (lf 990879889489035404)) (lf 14564335815) (lf 2007267) (lf 8412724187497681911832))) (node (node (node (lf 1155085) (lf 116560312827956) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 5903624711100845686792) (lf 11879637157) (lf 11879637157)) (lf 14698569875) (lf 3162395)) (node (node (lf 14161240211) (lf 1035951073959608406) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 7969714097152671875092) (lf 12550824099) (lf 12550824099)) (lf 9150593986187843240088) (lf 3490139)) (node (node (lf 972861642219094152) (lf 1130485979774369812) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161584323) (lf 972874283515314224) (lf 14161584323) (lf 14161584323)) (lf 9445746397716005191840) (lf 16644104312)) (node (node (lf 12819095707) (lf 1130512369261789222) (lf 12819095707) (lf 12819095707)) (lf 1486237360156401674) (lf 958549) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335429) (lf 8412679153700431380508) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 1103496269726875696) (lf 10805813401) (lf 10805813401)) (lf 114912724082885) (lf 2105595)) (node (node (lf 1215988393138274310) (lf 1035947773545627706) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 102266259734699) (lf 7453178234893030866952) (lf 102266259734699) (lf 102266259734699)) (lf 12617996333166656897046) (lf 3457325)) (node (node (lf 117110136316053) (lf 1117019166458445920) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120606745) (lf 7969849206241004863510) (lf 8120606745) (lf 8120606745)) (lf 14832853149) (lf 3375481)) (node (node (lf 120409073901723) (lf 1130511268676403222) (lf 120409073901723) (lf 120409073901723)) (lf 14295867589) (lf 1099008066820260036) (lf 98966247473176))) (node (node (node (lf 10000375941) (lf 1035930180419797036) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 1130517868833275972) (lf 11476983971) (lf 11476983971)) (lf 14027448519) (lf 3195139)) (node (node (lf 5435957261) (lf 125358016593996) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 7674728314962298044424) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777753) (lf 3211591)) (node (node (lf 711652314142883974) (lf 1103478674856214536) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124061) (lf 999883786651680794) (lf 4094124061) (lf 4094124061)) (lf 123710025195679) (lf 3383707)) (node (node (lf 10478020865789331144716) (lf 1130517866014703642) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 13893165251) (lf 15906480301) (lf 116558433779736))) (node (node (node (lf 9739988966106397196292) (lf 9150593961442522431532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 138002266128458) (lf 15369347237) (lf 15369347237)) (lf 5839167571) (lf 3195149)) (node (node (lf 14027202705) (lf 9150593983432754987092) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 7453205258689818394636) (lf 11879702701) (lf 11879702701)) (lf 123709622509721) (lf 3375445)) (node (node (lf 5972893717) (lf 1130494775330652172) (lf 5972893717) (lf 5972893717)) (node (lf 17181425840) (lf 7969849215037097885734) (lf 17181425840) (lf 17181425840)) (lf 12986944728738332016672) (lf 12483354682)) (node (node (lf 4228128799) (lf 1103503965234642976) (lf 4228128799) (lf 4228128799)) (lf 14564237449) (lf 2023651) (lf 1035953268822147096))) (node (node (node (lf 81000833945388945089052676) (lf 117659824472116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 6051207670890045292552) (lf 96768164659336) (lf 96768164659336)) (lf 12544308436063486623812) (lf 3293467)) (node (node (lf 46731190542357) (lf 9150611998930776129622) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187605) (lf 5903651740395191353366) (lf 3557187605) (lf 3557187605)) (lf 1558297154224275530) (lf 3440993)) (node (node (lf 32437673631771) (lf 1130494775867523092) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235342531) (lf 8191327255104513048646) (lf 15235342531) (lf 15235342531)) (lf 1859683) (lf 7822122132363240767512)) (node (node (lf 14966841503) (lf 1130525563401519142) (lf 14966841503) (lf 14966841503)) (lf 120410282221763) (lf 2007253) (lf 9150395794262824747036)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (node (lf 15100813465) (lf 1130525564072607792) (lf 15100813465) (lf 15100813465)) (lf 121510062301381) (lf 2105581)) (node (node (lf 1695889) (lf 125356808634426) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 7674566185375712411656) (lf 26941055131685) (lf 26941055131685)) (lf 122610110881943) (lf 3522869)) (node (node (lf 117110136283269) (lf 16644882552) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 7674737329858134196246) (lf 34638576050203) (lf 34638576050203)) (lf 14832804045) (lf 3473785)) (node (node (lf 981886983952629915) (lf 1130522263792844822) (lf 981886983952629915) (lf 981886983952629915)) (lf 14295801989) (lf 1099008066820014244) (lf 1035930179077619736))) (node (node (node (lf 13221666949) (lf 7896161321232462676012) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 1130514570432561222) (lf 15235113123) (lf 15235113123)) (lf 14966972615) (lf 3260675)) (node (node (lf 3288604689) (lf 136353133035596) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693858444) (lf 909801898499457032) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526963769431) (lf 3162443)) (node (node (lf 963857191810515078) (lf 1103496267042521096) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11658617006051033448476) (lf 7453340377673756033056) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122610245099679) (lf 837753102634795032)) (node (node (lf 86322065875085) (lf 1130494776672829472) (lf 86322065875085) (lf 86322065875085)) (lf 15503843527) (lf 663601) (lf 8412679151501408124952))) (node (node (node (lf 1188963496839159814) (lf 15436447788) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 99517413499013) (lf 134704133898320) (lf 99517413499013) (lf 99517413499013)) (lf 14430150867) (lf 3162383)) (node (node (lf 10134659219) (lf 15436775508) (lf 10134659219) (lf 10134659219)) (node (lf 1450129) (lf 8191093036038052151308) (lf 1450129) (lf 1450129)) (lf 15101272277) (lf 3490133)) (node (node (lf 5972893705) (lf 1130507969470382092) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 7969849217236121141290) (lf 1597507) (lf 1597507)) (lf 123710025179297) (lf 126458199597142)) (node (node (lf 6375596059) (lf 1130496975964553252) (lf 6375596059) (lf 6375596059)) (lf 114362498449544) (lf 2056403) (lf 1117019161626607640))) (node (node (node (lf 112710479126669) (lf 8412724202890844700724) (lf 112710479126669) (lf 112710479126669)) (node (lf 11812520072) (lf 7231799291609604079624) (lf 11812520072) (lf 11812520072)) (lf 121510599237781) (lf 3178785)) (node (node (lf 83417800140907063963435012) (lf 1035951074228043866) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 6125039690877872898070) (lf 99517816152213) (lf 99517816152213)) (lf 122610379350171) (lf 3391845)) (node (node (lf 50031738740763) (lf 1130511268542185492) (lf 50031738740763) (lf 50031738740763)) (lf 1613893) (lf 15369789635) (lf 85772107743256)) (node (node (lf 53328528777241) (lf 1130512369530224682) (lf 53328528777241) (lf 53328528777241)) (lf 119860593524939) (lf 16577781975) (lf 1035930179346055196))))) (node (node (node (node (node (lf 286725) (lf 7896161312436369653788) (lf 286725) (lf 286725)) (node (lf 10625756950164884619280) (lf 138000118644778) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 44535388921869) (lf 1153058410315284696)) (node (node (lf 774704907479523460) (lf 125356405981236) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1342104577746755594) (lf 8191029983444245594120) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 9003002018649834291348) (lf 3211559)) (node (node (lf 117108525670547) (lf 9150612001129799385178) (lf 117108525670547) (lf 117108525670547)) (node (lf 516135) (lf 8191075027137100775446) (lf 516135) (lf 516135)) (lf 9224371956933029675162) (lf 3408241)) (node (node (lf 85232590957989897410068490) (lf 1130488178931875862) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 11953940565911115702276) (lf 57731139264581) (lf 8264916047727113371672))) (node (node (node (lf 1409359877) (lf 1117019161895043100) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 1130514569895690302) (lf 2886000675) (lf 2886000675)) (lf 8707854109071898132676) (lf 1153058959936815324)) (node (node (lf 1695903) (lf 8412670172889455689804) (lf 1695903) (lf 1695903)) (node (lf 11068316686594672459788) (lf 7305658325498614562824) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 122609976533143) (lf 3522875)) (node (node (lf 7822230220957683957892) (lf 138003608412254) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 7010483408616565243930) (lf 105015911211163) (lf 105015911211163)) (lf 6510338139) (lf 3391869)) (node (node (lf 18143888236557) (lf 1130493676758532122) (lf 18143888236557) (lf 18143888236557)) (lf 125908377182341) (lf 127008761233574) (lf 1035940074682417176))) (node (node (node (lf 319495) (lf 8043744281021662281772) (lf 319495) (lf 319495)) (node (lf 12148056227) (lf 1130525565549002822) (lf 12148056227) (lf 12148056227)) (lf 14027448525) (lf 3514795)) (node (node (lf 11879456909) (lf 9150548947436481200212) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 7010438364923710062604) (lf 12819226795) (lf 12819226795)) (lf 66526426865689) (lf 3342667)) (node (node (lf 2214797335) (lf 1130525561388253192) (lf 2214797335) (lf 2214797335)) (node (lf 12819325087) (lf 7674737335355692335136) (lf 12819325087) (lf 12819325087)) (lf 1004422578034032798) (lf 10201653272)) (node (node (lf 990879889489084564) (lf 1103490771094913056) (lf 990879889489084564) (lf 990879889489084564)) (lf 14027382981) (lf 1666395640378834994) (lf 8412697165899917639704))) (node (node (node (lf 221195) (lf 112162266251316) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 7453115184498247565320) (lf 15503515811) (lf 15503515811)) (lf 14430134467) (lf 3227925)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 5903633724897170210836) (lf 12550840499) (lf 12550840499)) (lf 16711950553) (lf 3359067)) (node (node (lf 119307817394325) (lf 999876090942701580) (lf 119307817394325) (lf 119307817394325)) (node (lf 6644392003) (lf 891809490222497840) (lf 6644392003) (lf 6644392003)) (lf 141302345375905) (lf 126458870685792)) (node (node (lf 12819112095) (lf 1130496976098770982) (lf 12819112095) (lf 12819112095)) (lf 50032947060803) (lf 9224480056518695862450) (lf 8412490002516081475612)))) (node (node (node (node (lf 548899) (lf 116558702215196) (lf 548899) (lf 548899)) (node (lf 10805829785) (lf 1130512369932877872) (lf 10805829785) (lf 10805829785)) (lf 1495239061920104460) (lf 2056411)) (node (node (lf 918828892453707908) (lf 8043699252721969889338) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816082649251) (lf 6272586614173472079880) (lf 102816082649251) (lf 102816082649251)) (lf 47834326425623) (lf 3162411)) (node (node (lf 117108525703317) (lf 125359358771296) (lf 117108525703317) (lf 117108525703317)) (node (lf 434201) (lf 8191102048734865047574) (lf 434201) (lf 434201)) (lf 15101305051) (lf 3391859)) (node (node (lf 120407060603027) (lf 1130496975025029142) (lf 120407060603027) (lf 120407060603027)) (lf 117111747289283) (lf 13134604255219359170596) (lf 8264952076524132401176))) (node (node (node (lf 4630814725) (lf 9150395803058917769260) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 1130525565012131902) (lf 11476967587) (lf 11476967587)) (lf 8707854107422429315212) (lf 2105593)) (node (node (lf 1140957193) (lf 119860458373196) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 7674701293364533772296) (lf 130303739125925) (lf 130303739125925)) (lf 9076770979996205891734) (lf 3178821)) (node (node (lf 84023517438318590189256710) (lf 1130491476527284232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126002723126591642) (lf 7674593216869081333786) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6376087583) (lf 3506557)) (node (node (lf 10477894764999764770828) (lf 1130507970409906202) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 179225160597510) (lf 8121032805) (lf 8265096191712208519192))) (node (node (node (lf 1368199) (lf 9150548925446248644652) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 1130522267282505802) (lf 125906229436579) (lf 125906229436579)) (lf 15101206673) (lf 3260681)) (node (node (lf 14026940553) (lf 8412724220483030745172) (lf 14026940553) (lf 14026940553)) (node (lf 3288702993) (lf 7674521151578461880332) (lf 3288702993) (lf 3288702993)) (lf 136903762043093) (lf 3178833)) (node (node (lf 5972893719) (lf 1130488178260787212) (lf 5972893719) (lf 5972893719)) (node (lf 17248542881) (lf 7674728330355460833316) (lf 17248542881) (lf 17248542881)) (lf 1585320401457315920) (lf 12080021511)) (node (node (lf 1302559) (lf 1130517866417356832) (lf 1302559) (lf 1302559)) (lf 14027382921) (lf 2007251) (lf 1035951069798858776))) (node (node (node (lf 42334217707533) (lf 8043744285419708792884) (lf 42334217707533) (lf 42334217707533)) (node (lf 11208532105) (lf 7969660047360073564168) (lf 11208532105) (lf 11208532105)) (lf 8043744303020015894674) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 720657311219318804) (lf 12550824083) (lf 12550824083)) (lf 1794139) (lf 3318163)) (node (node (lf 972865490711134344) (lf 1130488178797658132) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235326147) (lf 8191327250706466537534) (lf 15235326147) (lf 15235326147)) (lf 9445746397716005126304) (lf 16643981323)) (node (node (lf 14966579355) (lf 1130514568285077542) (lf 14966579355) (lf 14966579355)) (lf 1486237360089219082) (lf 958517) (lf 6862999529118679597084)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 1130517867491098672) (lf 10805813393) (lf 10805813393)) (lf 114912724082829) (lf 2056429)) (node (node (lf 1187975) (lf 119859250413626) (lf 1187975) (lf 1187975)) (node (lf 102266125508770) (lf 6051252706886319079432) (lf 102266125508770) (lf 102266125508770)) (lf 119311441748167) (lf 3178801)) (node (node (lf 99516339626117) (lf 136354475212896) (lf 99516339626117) (lf 99516339626117)) (node (lf 171531867422744) (lf 8191210135125922136086) (lf 171531867422744) (lf 171531867422744)) (lf 15101305045) (lf 3408249)) (node (node (lf 120409073868947) (lf 1130512368188047382) (lf 120409073868947) (lf 120409073868947)) (lf 15369609413) (lf 1099008066820260004) (lf 9150395792063801491480))) (node (node (node (lf 11074117765) (lf 102266124582956) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 1130522266879852612) (lf 12013854883) (lf 12013854883)) (lf 14966989007) (lf 3219847)) (node (node (lf 2214731785) (lf 9150611993433217990732) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907620) (lf 7674737322161552801800) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287348821) (lf 3227975)) (node (node (lf 7895918115861830975622) (lf 1130500272620437512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 7010510433512864399392) (lf 4094074925) (lf 4094074925)) (lf 123710025162959) (lf 3408255)) (node (node (lf 10478020867438799912972) (lf 1103503964831989786) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 14430036163) (lf 130307430383788) (lf 9150539907251877609496))) (node (node (node (lf 9739988966106397196292) (lf 1035953270164324396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 1130522267685158992) (lf 12148056197) (lf 12148056197)) (lf 6107603027) (lf 3244301)) (node (node (lf 1204243) (lf 1035953272848678996) (lf 1204243) (lf 1204243)) (node (lf 1450159) (lf 7674566187574735667212) (lf 1450159) (lf 1450159)) (lf 16711885015) (lf 3391829)) (node (node (lf 2214797321) (lf 1130496974353940492) (lf 2214797321) (lf 2214797321)) (node (lf 17181425824) (lf 8191210143922015158310) (lf 17181425824) (lf 17181425824)) (lf 1585320401054597152) (lf 126458065379412)) (node (node (lf 6375612447) (lf 1130525562998865952) (lf 6375612447) (lf 6375612447)) (lf 14564335753) (lf 2023635) (lf 125354526933016))) (node (node (node (lf 81000834017446539126980612) (lf 8265123228703135580212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11812520100) (lf 6124994647185017716744) (lf 11812520100) (lf 11812520100)) (lf 12544308436063486623764) (lf 3391773)) (node (node (lf 46732801155093) (lf 15436791894) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074901) (lf 7010456384819777716246) (lf 4094074901) (lf 4094074901)) (lf 1558297154224275482) (lf 3490145)) (node (node (lf 32437539397651) (lf 1130496974890811412) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161633475) (lf 8191327257303536304202) (lf 14161633475) (lf 14161633475)) (lf 6778806339) (lf 8264843990133075312664)) (node (node (lf 8191210140627843104918) (lf 137999850209318) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 120410416439491) (lf 2007221) (lf 7527109337371195686940)))) (node (node (node (node (lf 1597587) (lf 1035953269090582556) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 134701986414640) (lf 15100813457) (lf 15100813457)) (lf 130306155323589) (lf 2105565)) (node (node (lf 1302663) (lf 9150611983537613340730) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 7969714090555602108424) (lf 26941055131661) (lf 26941055131661)) (lf 135804250415303) (lf 3277113)) (node (node (lf 6641530511650192507012) (lf 137998105485324) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 7674755344256643710998) (lf 32439015923739) (lf 32439015923739)) (lf 14832803997) (lf 3506553)) (node (node (lf 981886983818403986) (lf 999881588500840470) (lf 981886983818403986) (lf 981886983818403986)) (lf 15369543813) (lf 127008828350631) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 8265096202707324796972) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 936857581996605510) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 3293443)) (node (node (lf 5436088337) (lf 8265105231896812109908) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 972852293282758664) (lf 11879702699) (lf 11879702699)) (lf 53332287348761) (lf 3195211)) (node (node (lf 1253401) (lf 1130517864806744072) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 7674701306558673305632) (lf 1564735) (lf 1564735)) (lf 1008928926708973774) (lf 963853892201398296)) (node (node (lf 88521223348365) (lf 1130496975696117792) (lf 88521223348365) (lf 88521223348365)) (lf 15503909063) (lf 202317119488048) (lf 1035945572240637976))) (node (node (node (lf 1122437) (lf 1117019162968784940) (lf 1122437) (lf 1122437)) (node (lf 125905692565637) (lf 1130525566756962392) (lf 125905692565637) (lf 125905692565637)) (lf 14698586323) (lf 3211535)) (node (node (lf 10403094675) (lf 1117019165653139540) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 7969849200743446724620) (lf 1466419) (lf 1466419)) (lf 123709622493337) (lf 3359063)) (node (node (lf 88520954929301) (lf 1130511268005314572) (lf 88520954929301) (lf 88520954929301)) (node (lf 4765294659) (lf 8191291210914331230250) (lf 4765294659) (lf 4765294659)) (lf 123710025113761) (lf 126458468032602)) (node (node (lf 4228112407) (lf 1130507971080994852) (lf 4228112407) (lf 4228112407)) (lf 118760544960648) (lf 2056371) (lf 136349643374616))) (node (node (node (lf 112711552868493) (lf 1035951071677906996) (lf 112711552868493) (lf 112711552868493)) (node (lf 11812503688) (lf 7305586267904576503816) (lf 11812503688) (lf 11812503688)) (lf 9003002018649834406084) (lf 3211553)) (node (node (lf 86321931657363) (lf 123159932829786) (lf 86321931657363) (lf 86321931657363)) (node (lf 134152566751396) (lf 7010483406417541988374) (lf 134152566751396) (lf 134152566751396)) (lf 122610245066955) (lf 3424613)) (node (node (lf 50031738707987) (lf 1130512368053829652) (lf 50031738707987) (lf 50031738707987)) (lf 55531042086981) (lf 15369789603) (lf 9150287705672744402968)) (node (node (lf 53328528777233) (lf 1130514568553513002) (lf 53328528777233) (lf 53328528777233)) (lf 119860459299010) (lf 136356019618006) (lf 102265050841116))))) (node (node (node (node (node (lf 548869) (lf 8265096193911231774748) (lf 548869) (lf 548869)) (node (lf 10625756950164750401552) (lf 1130507971886301232) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 42336231399437) (lf 140754200477940)) (node (node (lf 918820095555379332) (lf 9150611980239078457396) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1342104577679573002) (lf 675614717875765256) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 1761367) (lf 3227943)) (node (node (lf 117110136283283) (lf 15436824666) (lf 117110136283283) (lf 117110136283283)) (node (lf 516119) (lf 720658410730946582) (lf 516119) (lf 516119)) (lf 9224371956933029609626) (lf 3457393)) (node (node (lf 102815008792731) (lf 1130491477466808342) (lf 102815008792731) (lf 102815008792731)) (lf 13758931139) (lf 57731139264549) (lf 8412490000317058220056))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (node (lf 3422904355) (lf 936853183950094398) (lf 3422904355) (lf 3422904355)) (lf 8117504253868195217548) (lf 778303)) (node (node (lf 1695919) (lf 116561923440716) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 7674593206973476683784) (lf 97318390292645) (lf 97318390292645)) (lf 9076798002144061571270) (lf 3309885)) (node (node (lf 7822230220957885309060) (lf 1130480481410842632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004372998078634) (lf 7453205266386399789082) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6510338135) (lf 3416479)) (node (node (lf 33537319477275) (lf 1130494776270176282) (lf 33537319477275) (lf 33537319477275)) (lf 8412670172895966150788) (lf 1108012517094375590) (lf 112160387203096))) (node (node (node (lf 581639) (lf 8265105209906579554348) (lf 581639) (lf 581639)) (node (lf 15369281699) (lf 138001997692998) (lf 15369281699) (lf 15369281699)) (lf 15101206735) (lf 3178761)) (node (node (lf 14026940557) (lf 1035947775290458196) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 7231799293808627335180) (lf 12819226791) (lf 12819226791)) (lf 66526963769369) (lf 3391821)) (node (node (lf 48930482233367) (lf 137997836943368) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015844126878) (lf 7674755349754201849888) (lf 105015844126878) (lf 105015844126878)) (lf 1843297) (lf 11543830572)) (node (node (lf 990879889489084556) (lf 1130512368859136032) (lf 990879889489084556) (lf 990879889489084556)) (lf 14564253893) (lf 2023669) (lf 119856968712216))) (node (node (node (lf 352267) (lf 8265096207105371308084) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 7674476113383164837896) (lf 15503581351) (lf 15503581351)) (lf 14430134419) (lf 3162391)) (node (node (lf 14161207443) (lf 9150566962934502342742) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 7969669061156398088212) (lf 12148170915) (lf 12148170915)) (lf 15101272217) (lf 3391835)) (node (node (lf 720660063086346376) (lf 1103503963892465676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13356277955) (lf 7969930285327948841008) (lf 13356277955) (lf 13356277955)) (lf 9445746397716005191888) (lf 1884295)) (node (node (lf 14966595743) (lf 1130500274633703462) (lf 14966595743) (lf 14966595743)) (lf 12175256454401242972170) (lf 991349) (lf 1035922482764546076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539909450900865052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1103492971191943216) (lf 15100813471) (lf 15100813471)) (lf 1495237412451287052) (lf 2056379)) (node (node (lf 139271) (lf 112162668904506) (lf 139271) (lf 139271)) (node (lf 837765199746654370) (lf 7010456377123196321800) (lf 837765199746654370) (lf 837765199746654370)) (lf 52232641372183) (lf 3195179)) (node (node (lf 99516071190661) (lf 9150612004428334268512) (lf 99516071190661) (lf 99516071190661)) (node (lf 991285) (lf 7453340372176197894166) (lf 991285) (lf 991285)) (lf 14832853205) (lf 3424627)) (node (node (lf 120409073885339) (lf 1130500273559961622) (lf 120409073885339) (lf 120409073885339)) (lf 125907840311491) (lf 13134604253569890156580) (lf 8412526029114077249560))) (node (node (node (lf 9463472261) (lf 7822257251347178405932) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 138001460822078) (lf 12013838499) (lf 12013838499)) (lf 8707854109071898083468) (lf 2105569)) (node (node (lf 2214731789) (lf 123158993305676) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 855758702970912776) (lf 97318390243469) (lf 97318390243469)) (lf 9076798002144061472918) (lf 3227973)) (node (node (lf 118207768879251) (lf 1130494775062216712) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 8191327230915257237530) (lf 4094124085) (lf 4094124085)) (lf 123710025195735) (lf 3539325)) (node (node (lf 10478020867438799962132) (lf 1130512368456482842) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 179226167271430) (lf 15906676941) (lf 8412670144302153367576))) (node (node (node (lf 1630343) (lf 119858310889516) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 999910175803162698) (lf 12148121765) (lf 12148121765)) (lf 1008921229322190992) (lf 3326217)) (node (node (lf 11879587985) (lf 1035951073825390676) (lf 11879587985) (lf 11879587985)) (node (lf 167129056116752) (lf 7969687071156861091852) (lf 167129056116752) (lf 167129056116752)) (lf 119311441764505) (lf 3211601)) (node (node (lf 2214797333) (lf 1130491476795719692) (lf 2214797333) (lf 2214797333)) (node (lf 17248428193) (lf 8191291207615796346916) (lf 17248428193) (lf 17248428193)) (lf 1585320401457315872) (lf 12080701492)) (node (node (lf 2214846491) (lf 1130522264463933472) (lf 2214846491) (lf 2214846491)) (lf 14564253833) (lf 2007219) (lf 123155503644696))) (node (node (node (lf 42334217805837) (lf 8265105214304626065460) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 5682272789415183171592) (lf 11879637129) (lf 11879637129)) (lf 1744981) (lf 3244315)) (node (node (lf 1220629) (lf 9150593984532266614870) (lf 1220629) (lf 1220629)) (node (lf 837768498751226002) (lf 8191327227616722354196) (lf 837768498751226002) (lf 837768498751226002)) (lf 52232909840411) (lf 3375457)) (node (node (lf 972865490711117960) (lf 1130491477332590612) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13624729795) (lf 972881980096708670) (lf 13624729795) (lf 13624729795)) (lf 9445746397715736690848) (lf 6346382606463792283672)) (node (node (lf 12819095703) (lf 1130517866820010022) (lf 12819095703) (lf 12819095703)) (lf 113813212455107) (lf 2040053) (lf 1035926880811122716)))) (node (node (node (node (lf 1335431) (lf 9150548916650155622428) (lf 1335431) (lf 1335431)) (node (lf 15100813469) (lf 1130522265537675312) (lf 15100813469) (lf 15100813469)) (lf 112713566560397) (lf 2056413)) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (node (lf 102266259726498) (lf 6125039683181291503624) (lf 102266259726498) (lf 102266259726498)) (lf 122610110881991) (lf 3211569)) (node (node (lf 117108525670533) (lf 15436906596) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 7453367393773962166294) (lf 1531963) (lf 1531963)) (lf 15101305037) (lf 3424633)) (node (node (lf 837756402579759250) (lf 1130514567211335702) (lf 837756402579759250) (lf 837756402579759250)) (lf 13758931077) (lf 1099004218327990436) (lf 8264979098121896673304))) (node (node (node (lf 13221601413) (lf 9150422824656682041388) (lf 13221601413) (lf 13221601413)) (node (lf 15235080355) (lf 1130525565414785092) (lf 15235080355) (lf 15235080355)) (lf 13893198023) (lf 3227907)) (node (node (lf 3288473609) (lf 15436709964) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907596) (lf 7969885227341442498568) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426882133) (lf 3293511)) (node (node (lf 963853893275631750) (lf 1130507969201946632) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074909) (lf 7674593220167616217120) (lf 4094074909) (lf 4094074909)) (lf 123710025162911) (lf 3441023)) (node (node (lf 88521223397525) (lf 1130525562596212762) (lf 88521223397525) (lf 88521223397525)) (lf 15503777987) (lf 860241) (lf 8043744270026546003992))) (node (node (node (lf 1188959098322862084) (lf 125355869110316) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369412773) (lf 999913474338046032) (lf 15369412773) (lf 15369412773)) (lf 6107619411) (lf 3260685)) (node (node (lf 1812111379) (lf 125358553464916) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 7969714092754625363980) (lf 1450157) (lf 1450157)) (lf 14564384921) (lf 3424597)) (node (node (lf 48930482233353) (lf 1103478675124649996) (lf 48930482233353) (lf 48930482233353)) (node (lf 140750240481440) (lf 8191327237512327004198) (lf 140750240481440) (lf 140750240481440)) (lf 123710025212065) (lf 14228185172)) (node (node (lf 2080595991) (lf 137999447556128) (lf 2080595991) (lf 2080595991)) (lf 118761216065732) (lf 2023603) (lf 9150611964845915668504))) (node (node (node (lf 95117487743109) (lf 119858847760436) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 6272568599774962565128) (lf 96768164659336) (lf 96768164659336)) (lf 12544308434414017740820) (lf 3490077)) (node (node (lf 29139004465157) (lf 1117019165787357270) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557072917) (lf 7305604289999667413014) (lf 3557072917) (lf 3557072917)) (lf 1558297154224209946) (lf 3514795)) (node (node (lf 50029725442067) (lf 1130500273425743892) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 972891875701358672) (lf 15235375299) (lf 15235375299)) (lf 6778806307) (lf 8412417942723020161048)) (node (node (lf 1318945) (lf 1130500274902138922) (lf 1318945) (lf 1318945)) (lf 981897982156300482) (lf 16712130791) (lf 7822257242551085383708)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (node (lf 8264866511433774596240) (lf 138000521297968) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 114912724033677) (lf 2007277)) (node (node (lf 1433735) (lf 15436562490) (lf 1433735) (lf 1433735)) (node (lf 33538124898341) (lf 8191075019440519381000) (lf 33538124898341) (lf 33538124898341)) (lf 135804250415255) (lf 3359035)) (node (node (lf 7822122132367603810436) (lf 137998776573974) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11584834534455804051482) (lf 909809595080851478) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14832738461) (lf 3187075)) (node (node (lf 981886983952621714) (lf 1130525562327777302) (lf 981886983952621714) (lf 981886983952621714)) (lf 125908377247941) (lf 135805189808295) (lf 9150422813661565763608))) (node (node (node (lf 7231862348606289805445) (lf 8412670155297269645356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 1130517868967493702) (lf 1351717) (lf 1351717)) (lf 6510223437) (lf 3318163)) (node (node (lf 5436219409) (lf 8412679184486756958292) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 999873891047030792) (lf 11879702695) (lf 11879702695)) (lf 66526426882073) (lf 3244363)) (node (node (lf 13745439023113) (lf 1130522262853320712) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 855771897110446112) (lf 516155) (lf 516155)) (lf 1008928926708973726) (lf 981868290710913048)) (node (node (lf 121506840682645) (lf 1130500274231050272) (lf 121506840682645) (lf 121506840682645)) (lf 127008023044291) (lf 811091) (lf 117657945423896))) (node (node (node (lf 1187977) (lf 136350985551916) (lf 1187977) (lf 1187977)) (node (lf 125906229436549) (lf 134705073422430) (lf 125906229436549) (lf 125906229436549)) (lf 14295916739) (lf 3244303)) (node (node (lf 12013707411) (lf 136353669906516) (lf 12013707411) (lf 12013707411)) (node (lf 434227) (lf 8191327223218675843084) (lf 434227) (lf 434227)) (lf 16711885013) (lf 3408215)) (node (node (lf 119307280507029) (lf 1130512367516958732) (lf 119307280507029) (lf 119307280507029)) (node (lf 5033730115) (lf 8191327239711350259754) (lf 5033730115) (lf 5033730115)) (lf 123709890961569) (lf 14630469639)) (node (node (lf 6375596055) (lf 1130512369127571492) (lf 6375596055) (lf 6375596055)) (lf 118761216065672) (lf 1859795) (lf 6641602571436743295004))) (node (node (node (lf 95118293049477) (lf 123157382692916) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 7453160220494521352200) (lf 1400875) (lf 1400875)) (lf 9003002018649834406036) (lf 3244321)) (node (node (lf 99516071190675) (lf 9150593986731289870426) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566751380) (lf 7453205264187376533526) (lf 134152566751380) (lf 134152566751380)) (lf 122610245066907) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 1130514567077117972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 55531042021381) (lf 15504007363) (lf 6862963498122637312024)) (node (node (lf 10625473221738958618640) (lf 1130517867088445482) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 119860593516738) (lf 2039929) (lf 9150422815860589019164))))) (node (node (node (node (node (lf 286739) (lf 8412670146501176623132) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 1130511270421233712) (lf 88521357631641) (lf 88521357631641)) (lf 44535388872717) (lf 136905708437720)) (node (node (lf 918828891648401540) (lf 15436513332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082665643) (lf 6051225685288554807304) (lf 102816082665643) (lf 102816082665643)) (lf 52232775721031) (lf 3260711)) (node (node (lf 86321931657349) (lf 1117019166055792730) (lf 86321931657349) (lf 86321931657349)) (node (lf 319511) (lf 7674593214670058078230) (lf 319511) (lf 319511)) (lf 9224362949183415074970) (lf 3482023)) (node (node (lf 120407194837147) (lf 1130493676490096662) (lf 120407194837147) (lf 120407194837147)) (lf 14295802051) (lf 57731139018789) (lf 1035922482496110616))) (node (node (node (lf 4630585349) (lf 6862999537914772619308) (lf 4630585349) (lf 4630585349)) (node (lf 6644129827) (lf 1130517868430622782) (lf 6644129827) (lf 6644129827)) (lf 8707800064226900869260) (lf 25636356158)) (node (node (lf 927837191354318982) (lf 8412679180088710447180) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292621) (lf 8191102041038283653128) (lf 97318390292621) (lf 97318390292621)) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 1237015) (lf 1130485978969063432) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 7969714100451206758426) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6510338079) (lf 3441021)) (node (node (lf 15944730714125) (lf 1130496975293464602) (lf 15944730714125) (lf 15944730714125)) (lf 1630279) (lf 135255433986214) (lf 7896161310237346398232))) (node (node (node (lf 1122439) (lf 8412679162496524402732) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 936859781019861066) (lf 99517413499043) (lf 99517413499043)) (lf 15101206733) (lf 3211529)) (node (node (lf 10805715081) (lf 119860995244116) (lf 10805715081) (lf 10805715081)) (node (lf 855780697969082534) (lf 7305586270103599759372) (lf 855780697969082534) (lf 855780697969082534)) (lf 123709622509781) (lf 3457357)) (node (node (lf 1677910025) (lf 1130484879725854732) (lf 1677910025) (lf 1677910025)) (node (lf 12819243169) (lf 909815092638990368) (lf 12819243169) (lf 12819243169)) (lf 53332689952801) (lf 1008905281637974068)) (node (node (lf 990878240020267148) (lf 1130514567882424352) (lf 990878240020267148) (lf 990878240020267148)) (lf 13356277897) (lf 2056437) (lf 9150566928849641881624))) (node (node (node (lf 614411) (lf 1035944474608042036) (lf 614411) (lf 614411)) (node (lf 1035923583015338118) (lf 5534689829625983565832) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14698569923) (lf 3227927)) (node (node (lf 12013756563) (lf 8412724221582542372950) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 7969687075554907602964) (lf 12148170899) (lf 12148170899)) (lf 16711884953) (lf 3440987)) (node (node (lf 7969714099905612644488) (lf 1130525561656688652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624713411) (lf 8191327243009885143088) (lf 13624713411) (lf 13624713411)) (lf 8302034753247350751392) (lf 16643981319)) (node (node (lf 10671579287) (lf 1130507971215212582) (lf 10671579287) (lf 10671579287)) (lf 1486229663507824650) (lf 958565) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 8265105201110486532124) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 1130514568956166192) (lf 88521223381137) (lf 88521223381137)) (lf 1495239061920055308) (lf 25502318652)) (node (node (lf 253969) (lf 9150539925943575281722) (lf 253969) (lf 253969)) (node (lf 95669055742114) (lf 7305604282303086018568) (lf 95669055742114) (lf 95669055742114)) (lf 12617996333166656897094) (lf 3309867)) (node (node (lf 117108257235077) (lf 15436873824) (lf 117108257235077) (lf 117108257235077)) (node (lf 991257) (lf 7674701301061115166742) (lf 991257) (lf 991257)) (lf 14832853197) (lf 3252619)) (node (node (lf 120407194820755) (lf 1130507970141470742) (lf 120407194820755) (lf 120407194820755)) (lf 125908377182403) (lf 13134604255219358924836) (lf 1035926880542687256))) (node (node (node (lf 10000343173) (lf 8412553061706957799468) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 1130512371275055172) (lf 15235063971) (lf 15235063971)) (lf 14027448523) (lf 3187075)) (node (node (lf 3288473613) (lf 1035953272311808076) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 7453367386077380771848) (lf 130304007577741) (lf 130304007577741)) (lf 9076798001593970114710) (lf 3162439)) (node (node (lf 118208171548823) (lf 1130496974085505032) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 972862188887408666) (lf 4094124077) (lf 4094124077)) (lf 123710025195727) (lf 3359103)) (node (node (lf 10478020867438799962124) (lf 1130514567479771162) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1468220762288046086) (lf 15906676909) (lf 1035944472728993816))) (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 1130525565817438282) (lf 11611185285) (lf 11611185285)) (lf 1728595) (lf 3178765)) (node (node (lf 14027071633) (lf 123159530176596) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 7305631306099873546252) (lf 11879702701) (lf 11879702701)) (lf 15101272279) (lf 3342673)) (node (node (lf 1677893641) (lf 1130493675819008012) (lf 1677893641) (lf 1677893641)) (node (lf 12752126112) (lf 972867686445547556) (lf 12752126112) (lf 12752126112)) (lf 1585320401457250336) (lf 12080021515)) (node (node (lf 2214846487) (lf 999887086058979360) (lf 2214846487) (lf 2214846487)) (lf 14027366537) (lf 2056439) (lf 9150593950447406153752))) (node (node (node (lf 80999653353768227677749252) (lf 1035945574119686196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 5903633718300100444168) (lf 11879620745) (lf 11879620745)) (lf 46734814781461) (lf 3277083)) (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 972858890352525332) (lf 1482805) (lf 1482805)) (lf 50033349713947) (lf 3408225)) (node (node (lf 1269787) (lf 1130493676355878932) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 8191291225207982391364) (lf 14161600707) (lf 14161600707)) (lf 9445746396616225063072) (lf 6862891440528599253016)) (node (node (lf 14966579351) (lf 1130522264866586662) (lf 14966579351) (lf 14966579351)) (lf 120410416455883) (lf 2007269) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 119857237147676) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 999895882152001584) (lf 10805780625) (lf 10805780625)) (lf 130305886871693) (lf 2105589)) (node (node (lf 1433745) (lf 1035953271103848506) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 7010483398720960593928) (lf 1417261) (lf 1417261)) (lf 135804653084887) (lf 3424565)) (node (node (lf 117110136348821) (lf 136354743648356) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064422427) (lf 7674728322658879438870) (lf 33539064422427) (lf 33539064422427)) (lf 15101304989) (lf 3449251)) (node (node (lf 981871590655615122) (lf 1130517865746268182) (lf 981871590655615122) (lf 981871590655615122)) (lf 15369674949) (lf 9003074083391570215076) (lf 8412553050711841521688))) (node (node (node (lf 11074183301) (lf 112161729380396) (lf 11074183301) (lf 11074183301)) (node (lf 12013887651) (lf 138001863475268) (lf 12013887651) (lf 12013887651)) (lf 14966972619) (lf 3252619)) (node (node (lf 5435957257) (lf 1117019165116268620) (lf 5435957257) (lf 5435957257)) (node (lf 1062944631225090188) (lf 7674755336560062316552) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48934106603545) (lf 3342663)) (node (node (lf 963857191877664902) (lf 1130514566271811592) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094009373) (lf 7305766425083811184672) (lf 4094009373) (lf 4094009373)) (lf 122610245099727) (lf 3506559)) (node (node (lf 88521223397517) (lf 1130493677161185312) (lf 88521223397517) (lf 88521223397517)) (lf 14430101703) (lf 860209) (lf 8265105198911463276568))) (node (node (node (lf 1188963496369373188) (lf 9150611975841031946284) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15369281669) (lf 1130525566220091472) (lf 15369281669) (lf 15369281669)) (lf 6107586579) (lf 3293453)) (node (node (lf 1812127763) (lf 9150611997831264501844) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8191075021639542636556) (lf 11879686289) (lf 11879686289)) (lf 136903762043033) (lf 3473749)) (node (node (lf 5972959257) (lf 1130500272888872972) (lf 5972959257) (lf 5972959257)) (node (lf 17181311136) (lf 972868785957175334) (lf 17181311136) (lf 17181311136)) (lf 123710025179345) (lf 981902375571374166)) (node (node (lf 4228112411) (lf 1130494776941264932) (lf 4228112411) (lf 4228112411)) (lf 972891882010476680) (lf 2056419) (lf 15436283928))) (node (node (node (lf 95118293082253) (lf 9150566944242804670516) (lf 95118293082253) (lf 95118293082253)) (node (lf 11141415048) (lf 7010438362724686807048) (lf 11141415048) (lf 11141415048)) (lf 12544308436063486509076) (lf 3522845)) (node (node (lf 46732801187861) (lf 136353804124246) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 7453178242589612261398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1558295504352788506) (lf 3375461)) (node (node (lf 50031738724379) (lf 1130507970007253012) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 999917871512141912) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504023779) (lf 1035913686402957336)) (node (node (lf 53328528793629) (lf 1130507971483648042) (lf 53328528793629) (lf 53328528793629)) (lf 113263389532354) (lf 16712130775) (lf 8412553052910864777244)))) (node (node (node (node (lf 873787397950718084) (lf 9150611967044938924060) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 1130511271360757822) (lf 1335331) (lf 1335331)) (lf 130306155323533) (lf 2007261)) (node (node (lf 1695879) (lf 1117019163908309050) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 720650714149552136) (lf 24741897609229) (lf 24741897609229)) (lf 122609976631495) (lf 3391803)) (node (node (lf 7822230220957885309074) (lf 137999716098084) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015911276715) (lf 8191327228716233981974) (lf 105015911276715) (lf 105015911276715)) (lf 1826911) (lf 3219847)) (node (node (lf 1286173) (lf 137998776467478) (lf 1286173) (lf 1286173)) (lf 117111747289221) (lf 135255434215622) (lf 7822338305145354944536))) (node (node (node (lf 73735) (lf 116559775957036) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 1130522267014070342) (lf 55528894341157) (lf 55528894341157)) (lf 6510223377) (lf 3350935)) (node (node (lf 9731940489) (lf 1035945576267169876) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 7969660049559096819724) (lf 12819243183) (lf 12819243183)) (lf 66526963769429) (lf 3260747)) (node (node (lf 1677910037) (lf 999873891919446024) (lf 1677910037) (lf 1677910037)) (node (lf 516127) (lf 7674728328156437577760) (lf 516127) (lf 516127)) (lf 1008928926708908190) (lf 1008889888475185176)) (node (node (lf 121506572181645) (lf 1130507970812559392) (lf 121506572181645) (lf 121506572181645)) (lf 127008023109831) (lf 811059) (lf 9150548914451132366872))) (node (node (node (lf 1253513) (lf 102266661453876) (lf 1253513) (lf 1253513)) (node (lf 8412526040113556504708) (lf 138003608305758) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295916691) (lf 3293455)) (node (node (lf 14161191059) (lf 8412697199984778100822) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 972854492306014220) (lf 3959857203) (lf 3959857203)) (lf 14564368537) (lf 3424599)) (node (node (lf 88520954929289) (lf 1130514566540247052) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033746499) (lf 972870984980430890) (lf 5033746499) (lf 5033746499)) (lf 123709890896033) (lf 14630838362)) (node (node (lf 10805829787) (lf 1130514568150859812) (lf 10805829787) (lf 10805829787)) (lf 118761216049288) (lf 1859763) (lf 6862963500321660567580))) (node (node (node (lf 112710479093893) (lf 9150593965840568942644) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994520700901422022666) (lf 7674521149379438624776) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 9002984002601856041108) (lf 3277089)) (node (node (lf 117108257235091) (lf 1035953273251332186) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 7674566193072293806102) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 122610245001371) (lf 3506533)) (node (node (lf 85232590831888008332066826) (lf 1130525562193559572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 11953868503918561476612) (lf 15504007331) (lf 7822194189957278826520)) (node (node (lf 87046200935750735069642768) (lf 1130522265135022122) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1679437) (lf 8121032793) (lf 8412634117704157593628))))))
set_option maxRecDepth 524288 in
private def p24890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a45ca89048c7b2794306860b0c7a27a44d689f50d0a2274482863702f2294a31eca1513ea1a24340863d126e1ad462b4a158c1a182c4d289eb06be227448283ab02f218fe35b80910c7e1982340c6810d1218bc31e86450d6a2852357cc2d148a27940ee89e313f224bc05a8c491802029460189fb06be0eac35786b50c5e18f4322868900aa000c1304c0183da30025f3c68503b2297e31b8a538cba0242522c60d05860a441548270946f024432c865d0c5e18dc32286b3142b310402a408d985a07b45fc81dd011a283c50a4a3381220eac32e8a318e1e1aca50ac1dd185a18342db8c0f1405283e4ea83cf0b6e27945228a3713e60d6c4fa83ab0d121bac35a49d580ca27944ea8a0f13ea1a1431b865d0b7226c452b81d90121283e2dc89ec93cb010c02289e893ab16e43058a14811b02fc61685cf0bae16a40f681dd0c16023405c80bd13ca283c4ea8a1593da28f44fa86890c7a1ad41d583ad06be121452484370a8527563058b910b6e2752507c1ed0092182c50784331722029c16189ba941f07b43068c2b13f9279605e808d0c1a121c50789e5142a27f44f682c304c2087c14a4a1580be07b402485d90b9e0f4c2528136941f18346078a00890f121c503c5b714bd121e05e808d0c2217642e785c713ca27d44f689e907a627cc30289ef094a17fc24388f493eb088c13049e5817a0234344863d0d6a27942db8a4493cb0eac1d6835b090e27941e783d31465279651883d114a5077661689e5008607745f381ed17f230ec4d489f5044609e46258a1904c21a2431e86b5141e282c1d583ad06b6121c50383d11429283e30585d70b9e2eac5078c5b8b4213b44824c4b83da010c6258c598d6a18f434482609897010c6258439086e282c5078c5786be0eaa62ac35f075d314e02182609807182c6014be7985a2f9c4f24c51891a0eba626c60b18a530ee3068c0f85860a44154827297d32fa4161801905292f9e183898c943b0b0c14a41dd985a2794021860d0c1630544ab8bfb00c227d450e8be718a202441a280a518aa26f4626898d187607746078a19042a14fa626c2230086182c5fc89a903b228641308b91189a284a62ac1cd039e26a45fc898c98a7128c2a14be78446010c32e86370d0a098250ec957185a18442e785c7016202ac509893317ce181450e83d3142a17fc48c4c5180c2072c0f18091015a26f2627c35f09da0faa626c04300c21a1431b865d016202440e586890c7a1ad434186330d76312c21b8439141e282c201835f07cd312e021860b0a86121425183ad141530a63068c28989316e44fe469580de0b34328871f0d29311e3878666988b199c387865c988712344714c41800a0eaa61fc06300ca269a61ec0bd016a24ea61dc9a903aa263261cc1bb17e530de35d83e68ccb1c743324c35833e0684041803112dd302e0208c0a9867010401280b318630504617c05117eb02445fa86448cdf1c043374c2d858a1844306834503c60d5a615c2c3068930a60f18344984f010c5fb4c25852e0b32611c2c5068930860db8c0e983f1a4c1664c1d8046053c0284c1b8e3a1a0260cc61106ad305e38f866a982b184c30682b505720b0c115829498271c743574c118cd61c7c32d4c0f8c1a182c0cc4c0d868a0afc1ab4c0b81ae024432c865b0cba18bc31986370cf219ac33381ff02fe14840954c0983d22fa2603c0d90261301605c8bf69807104c1fc4c018c1a0d125ffc0bb03f92ff634480910c7a197a5fcc60d0c162fe25fdc60d05860a425fcc0e103392fde16680910d262fd638e865897e700c40414bf18c1a026c04e834497df18345f6c0950e0b025c1a246418c821c125f5c25517512fa6306860b03392f9e2eb85cf0b4108d62f883910a3211ea119c233046a178a5e0c51d17812f9610b8be385b20d5a321c6430e352f860fc854c97bf02942a04bd58c1e153c5ea872297bb15342f484510de21b542394bdb821217b417182fc97b3152c5ebc6d317ab1c943774bd38216070a5cdc5f108b2133428d810b08f91a5e3078b9b0d2d2f462fb84d3179f18ac5e4470d8e1a170a36ac7170da92f3606783568d431ba437a86a097971b44371c7310dc52f262f68602978f1b4436dc7310db52f16306832706520ba41474bc38e2e1a5a2c0c019003616025e0c21300f207125dfc4bb177b04a42484bbb85860a325dcc2c1051d2ede28c85ad073a108a5dac6010a962ece38a87170de12ec62f785910c4211ea116c22d04560caa5d7c327065608ac5d6c2c3051d0fd61b683f4975710d41b683fc975317cc17d48b782b6036408d48af915e16ac45b432b8c1a0caa5d3c099014608725d2c2e305f52e8e0f2853e9743027c00f4b9f8bce163c5cec60f0df62e6e38b8726845f08b411785e2973310dc1fe4b978bee14ea304c62b0c11181e2fa8606972b13ac5c885549727036408e45638a2a10b2256c4e30c110fd621a83f4894f12b42e984a68abf158c2af86228aab24dc27689428a7b079410e862d0aaa188a29dc53d014614ea5c8c1e50ab62e3e219853e84970974125801e971b14743114b8b89e22e2630786e3170f1cc43904b8584620a3237cc7250df1112e30786910e0e1ca2222c4450896029a5c1c71117031cc43974b7f81d2065a5bec45d08be007a5bdc2310582099a5bcc52108aa13c2300c5e50c01) (q (ReplayFast.packedGroup 6 0x18c63f8c2913162ff405a80ab18c226325fecbfd04c130a6398898918fa2674632898300c624740e580a1007e182c3068c59132a13b44498625062e0c6c4c78c29130a02cc048865b0e3e1aec1b1c3eb06c30d841b1863298b331fc051803f0c162eac1fe899306b231641d54c7d8e6207bc4c48c7f007e31f41304c7f8142183410f8223052a262a63ec1ef0e6207944c280b318ca260c03181cb007e2ff263dc20901791cc618387308e1707940f889be8b871c9438585c298db08ac15c49a584460c644b8c29704fd1cc639889b903ca27c40508c290c4a279a398cc650166050463681f1060e269439889f118320b540e58c0b033e06840d18971148a254260cc1f5183131e614b8a4498ef00fc6354c6d860e31b2639c0d700c631cc0be4bf597ea016263ac41d010931ce305866d0cd61c3c38f86670cf604ac638c1ff18df12142a2853a98db0c144f34c6b804a0142634c021034601ba633c03f00a531960ef81e912d53146051860b14462eac1fe8a2106b23142631c30513ed31864d7894898bf2814184898c98bb0afc61b468f8dd61a3a4b7c22b12dd304635983a88d5b1c3c35646b78d4e1ada4d7c60d054e0a42357c6af0121266638f865b012125d618c8091182205f24b7c60d054a0a4a4a3c9af03f905160a2899880470084011896f128e02f44ba4c5b863209fa626c4550a4213ca625c06504fd312615c82b705760a52620c60d18751a7e392869e987b1acc1d546578d1e1bac32b40bd81860ab405e4c3b84620b0414a4c3983ea0d4a31dc68f001a1bac31d49cd8c4a2672495c60f0e261c943914145828a26140aa8926828b05240a2892a933326644e68141127930861dd84ae8c87190c36c4c038e661b9639286e48e2b1c5c38a465f8cbe02425fdc9ab17ee263a4d4c33b06a5268e37086f50e6d1b4e39286d292d718441a9494b9296303c4a58c39170e26a24a5c94b12d630e44a5896b068e2fbc305860d13420d1416a81ed03e221345fd8983136a269c0a185290a46268c3c48849109e09b4268816a93471a0c4d2496b934626ac19e896a93472fdc4b5860b0c22183416a835303be0cf40ce8199131e036c1088977027e1e224b5c60d05aa20ca4a5c94b1872252c5f78c3b0c1a30844d1896b03da0d124d1c5c70bb6175c309860d04d2268c17d8593187a217a4b5c983060e26924a5cc3b184231044d5860d052e171c2ed82d30522269c60189a305f60a7c42f896b1295310630685db0c16171c308835303be06740cc80db04220bf43cd830b10bd30f611f8898987702346074c278a4a189a610c33d184e2fdc61c898f18720a5c308860d060e0d4c1a889e703be0b4c1348c210522276c4ac829f13ed30e63068bef186f07a41a24c27867a0a5c30689ab17f62fbc1a28c3f03da260c18389ab17de18341a281e3134207b44c181cb0c2226941ab826904da268c6198928983f0aec1a84c01867a300260ac02700a9303e308835092d70a5c308835305ea2f9c4b54c03867618441a8826906062692600c32f05c30b8418e4bf997ce0d5a5fbc1e717f12fbe15f808c97d30b8419e831c97cf030461c45558aaa24a25cac00300a92e1e164808c8c7b02fc31e4a45812a2fca50aca15148a251c0d0894a948b06a40d1896a942b25b44d081a7129927d630589fb175627e24eac60b07f21a2c1ff802100e126c63878684935f19f44cfc70f0c911cc6306806300ca26944f181e917d11cbe0a081fc8d3b1cc434e470981460d120eec48d11e50236616808d03ba1c24183872e8d17182c5d583f912ba104c51e462f85021a2c3178c1e8e5f16dc4cf44898912238a384c5b713e518de38f86508c67170c3078b870e11149e313860f170e1cba14cca3d135a295a05ec033010502360f68bf903ba30b4305808d17560a6429389e3134e27ec03380bd008607b44d68a0103b22fdc0f689ad140213b40ec8067008618cc04880bd817a02d44fe83cb125d18ce14b80670086196c32e86330c6e19ac35d868504c2001c0058bef02fe0f940cf83ff00da02244a945278c1a0b0c1488295048209ca14cc1ed011a26b45fc81dd185a0a6434189a50a4e27c2341c0650086088c4fa82810d061c7c3464527985a077404681ed0532149c30585d70b9e316a492c5a11209149e03281ed135a182c5d58bf9135e27ac52781d9184e02f405a8a49079624da14cc065135a182c5d58bf9052e0a6414d85b90b6e0b2c29389af13d6293c0ec80430ebb2ff44fa45278c162854293804313aa1d72293ca1500ca249429386370d0a27d44f9452b842a0d5a293c60b0cba02440ec852703a614ac4d189b111f6268401980c5042a020a50ac06512ce27844f88a570066010c062808713ea0ffc20e8683146a18cc1ae8c36941f010c4fa49d589da26924d6c4391899249603289511296259c5f389f48d6b07340d1809100e21abe32c871d0c9d1a0601a80868c7b00b404144878c1a227205cc02d005e071a046c1dd011a30545fd80b90b6e280a05cc1ed17f2023460a8c2d0b9e175c2d481dd0c7a02e4507848705362162243c9e512a22574492868113e902e630580b9016a02bc4a689251722121a31ec9d5017a02bc4b0408d985a173c2eb85a903da2fe40ee808d148a30fc357863d187a275231ec63d0d1310bc601463d8c1618f405c80b51256) (ReplayFast.packedGroup 6 0x1c743658645062e02544fe89bb0346254c05e8031010a27641ff8025088207e40294023833e31943988c41187e072c01f80910cb61c7c3468317059205dc4d385c7027a000c012802313b2253c63c827e827b034c6328731188230fc0e5803f0122196438e86450c2a184417d856b03de321c618898512da04f40294c31834230c44b44c8781a6184430a82fb0ad607bc2a287311882319461f81cb007e024432d871f0d1a05dc18b89a70b8e067c32c871d0d96025463a8c891862272c4a6808507fe1102618cc650e62310461f81cb007e30c217dc7311882319461f81cb007e024432d871f0d1a05dc18b865d0e1e269c2e38175033e199c30582fb03de14ec2428c87191626144b6813d0255322e0d08c3512d1321e6328731188230fc0e58c89186a25344dd8c87136d32264c58949130e321e5228971844225c261ac03f028204aa2e3c1a3137626dc110829f04fd0bee18b8c650e62310461f81cb007e02440698177134e05d40cf865b0e3e1a34318833b0146026c30a85c70c16184c2ec81f3186a06840d18c8901b231d46438c8505f611ec1c583fd003e10a410f8a45001a0a5c1af827f13f50bee06c85c70bb60bec0914c898c4a25fa643c5c70bb603640ae8c7505f6046a642c0a3012a182c1fc808512be13b44b34c758e6231046328c3f039600e4018837f12b530d63988c410676319461f81cb0146182c4dd89d306fe26344e08b9586ce0ff24d3c2690e61034e6328731188230fc0e5803f0122196438e867901a626d44dd89a71906196438e8645062e1cc4620803f033e02f44ec8a35804a0152069c94b18ca1cc46208c3f039600fc048865b0e3e1a3418c8a3504fe0a5c0694a3598ca1cc46208c3f039600fc04886590e3a19145ca40d381a6252c18c86b598ca1cc46208c3f039600fc048865b0e3e19ac32c871d0c8a0c5c04a826900aa0004010802502fa26dc61a894e86ff00fc35a40d386fe252c18c8c650e62310461f81cb007e024432d871f0d761a34335809503c207940698625146a2674527835d01ae05f414183e7033e0a5c1ff806d0112259a069c1e503c2252c18c8c650e62310461f81cb007e024432d871f0cd6034c01c8035034b18944ce897f12ce035c0d3817c81a7252c18c8c650e62310461f81cb007e024432d871f0d1a034c10f828481a70794312837f12960c640e58c650e62310461f803f0122196c38f866b0136069400f80d302fa067c63a86bb0d1a293c4b3835f190d06961bf894b18ca1cc46208c3f039600fc048865b0e3e1a343358c85063218940d281e103ca26744918a4f01ae05f40c1828505060cdc277891d844e089431941a5863231943988c41187e072c01f80910cb61c7c346866b0c16183448e81ef1246293c0d289d2923b0c646328731188230fc0e5803f0122196c38f868d0cd6182c3068305132a261448e81a591260a142778007044e08940be81a50c65321e141806d07cd31d604a8c74990b175c1d3837f0bb20ddc0098c650e62310461f81cb007e024432c871d0cf202544da89bb134e1074042819f1907260c60ac7311882072c60a49a78e6231044dd8c65134e072c4a981a30c4a280460ac1ef0e5e262a4dac1e513071894500437f8146182c1fc83fd08221a241ff837e8d6b1aac048437f86b2004c00d862506fd1aae32c871d0c8a00fc60a437f98ca1cc46208c3f039600fc04886590e3a19141bf81e5182a28d21bfcc650e62310461f81cb007e024432c871d0d5619143278615038a1ad44e0894d004e0dfc038805308da285409d811c8d6b31943988c41187e00fc4c181ef136a28d435a8966930731943988c41187e00fc18289911292260c35ac0270d6931ce0a08c729903051c0954c7d8e1628ac0f189d298a30c6460cc00b050928de3128a18935700fc51b4317983231943988c41187e072c01f8c2d18fa1c2c4df89ab124227dc51581e1131e024406b865b18a21c7c276866b0d760c5c0c14c7d8e6230b4308835503ca07843128305133931460e580910cba1c3c3598c5085031cc462089f718ca30fc110828098d328ac0f7898e9853196404849a18d12288a02cc03f00b11cc64d0873103da31f46328c2913e228ac4da8c6914020c646348a01044631944da8063039600fc048865b0e3e1a341424c6998ca26d403181cb014200fc3068295045627840128c6098531cc40f081ed0c220d54614894a98c3024432c871d0c8a0152614c73103c207b46148625137d30a64d081cb007e018c0488c290cb21c74327873103da189403180a10c1a27dc14889af052e31a44ac4c598c4a27da614c9a1039600fc03180910cba1c3c359865b0e3e1aec32c871d0c9e1cc40f081ed0146182c6148bab07fa0d6462c843b0d12318463f895d0346275263fc03f0755318601f8c6098b3028c305873103da07840e5803f00c6024432d871f0d7630a41fe83591756197438786b318b231861d589c498b31cc430580a303da072c01f80630122196c38f86bb18520fe41ff86590e3a1b2c3128a270a8e1102614c0630c1618343128921144613b41b0c893062f0fac18b831b06c12636305860d131a26fa4d0c73103c207b463e8c650142182c30680b3016a02ac05b89a1137e274c4de894d139626bc34489bb131b271c18c84ed11251cc63988c650396028401f89831312))) (q (ReplayFast.packedGroup 6 0x5063988c65188230fc0e5803f0d560242029c2810e62008c0d281f103de022418b8c65188230fc0e5803f0c16024432c865b0e3a1c7c322866b0d1a1aec17d8bab07d2035c0c18319137e288c0a0805307d50fa64c7899518a20faa17dca2106321232140c1a503e207bc17d41a58e62008c0448c65188230fc0e5803f0c16024432d871f0cd61aec1f481ed034a05fc00480d713262eac1f58994834b182c1408bab18ca1cc46208c3f039600fc048865b0e3e1aec32c871d0c8a02240d28985138e051c4b483ea834b182c5d5819f18ca1cc46208c3f039600fc048865b0e3e1aec32c871d0c8a022418b81a3034a05044b483eb12be02f461989de92d300fc029c00500a50a060cf8023062e31943988c41187e072c4e2899303460a021f4c65b0e3e1aec3358c3f0396182c1f4818102fe002448e831914422eac1f58a2287d30254305819f123a256c51089bf175606840d18a2312ee256401883e907fe02124adc60b0c1a248e18c8892923b260c4fb46618cc20242044c02318ca1cc46208c3f039600fc305808903c2078c0f2813d01a60c64048865b0e3e19ac3468173175605ec48e80d702f924762e3870b8c4a293a2e3c31909da13bc141828512460cdc48e417b933a13b44ca41738c4a290a044c08902e631943988c41187e072c01f80910cb61c7c335868d0d560a7c0b980890d56197438786670cb21c7433c81f10a3e072c305817b0632171c4df46ab8cb21c7433c8731188230544dd46358e1e18d2044c17303e207bc0bb819f00460c5c6328731188230fc0e58095007e182c04886590cb6197438e871f0e1e19e434686bb0cce0bec2468bab0d561c2c4e38c5107ce0a0c1ff806d052e02244a646ab82ea05dc0cf81ef062e31943988c41187e072c30581a103461aac0a08c35090a14ec2a282028d5725a44a480bd191112360cf89c50342068c4bd895d017a29144b889dc85f71cc46208c6313150a064ae80bd186627720b9cc650e62310461f81cb007e05cc04886590e3a19e414082fb133a1cbc4e942fb85021cc46208c6502e630fc0e5860b09da12345d589c705f62652246c02318ca1cc46208c3f039627144c982fb8282302a140cc650e62310461f8023039600fc06980910cb61c7c346819f02ee0a040bb819f18ca1cc46208c3f0046072c01f80d302e6024432e870f0cce196c38f868d0c1613b42468bab138e06840d1897d12be0bec522448d82ea072c4e289930a5230d20b9c731004631040698c65187e072c01f81ed027a0c6404881730cb61c7c335868d053f05f4003828482e7067c3988c410046034c0f6813d0632319461f81cb007e024432d871f0d1a05cc140c9d30342068c4bf8967148a0a5c14141738c4a04f63058a2114562eac2768a2281a727d42768a008047252c305860d050205cc449828102e60a7c01181cb007e034c09e81f10e1631cc4c7413d98ca1cc46208c3f039600fc09e809086ff035c4c5413d81a60a0409e80d706fd034e140817501a50a0614f8023074e182c2e785d903ea078c0f28c7d0502263c257848d144613b4471417382e631943988c41187e072c01f86ab01220a7c6328731188230fc0e5803f0cb2196c38e871f0c8a19ac0bf800101ae26140a980528d5705cc6328731188230fc0e5803f02f6024409ec0230396182c32c865d0e3a1c3c33c8667027a147c0f8870b0b8f31a40a08c71186904f632e870f0cce196438e8679053e008c0e5813d0e5e0dfe14f80a30c162674276899507fa1aac1b38990853f008c6328731188230fc0e5803f024e07b463480910cb61c7c35d8281189e288a140cc650e62310461f81cb007e008c04880a30c1609fe1fe86ab06ce287a0b9c023074e182c2e785d902ee05cc06981f503c2078c0f28c7d131e12bc62140d381a607c406981ed062e1cc40cf802318ca310461f81cb007e024432c865d0e3a1c3c3228667027a068c0d28c35091a259c05e8c3313c1069601f894902a602f46358986827b072c01f8c7d130a123464040d3833e008c18b8c650e62310461f81cb007e26fc0d081a3012225dc4ac865b017a291438f89db052e1a341404023862e31943988c41187e072c01f80910cb61c7c335868d1296008c0f081e5027a034c0d2817d1306001c06a80d704fe25a414b826917ce261c14f8948834b1cc46208319136904f661f813d0306035c4e6413d8632260a069c19f18ca1cc46208c3f039600fc048894b004607940f080d30cb61c7c346866b02ee260c09e81a506fe0bee14b82fa86ff028c04a86150c16184c0418089002600d41fe8422827b072c3988c65188230fc01f80911296008c0f2898306fe034c32d871f0d1a028c30a860b0c2604f463a8c8505f60a5c522895b172a10a217dcc650e62310461f8282827b00846328731188230fc0e5803f18c1008e6328731188230fc0e5803f0122196438e8679004604f464189ba827b008c6328731188230fc0e5803f0122196c38f868d0cd60c6417d817c804731943988c41187e072c01f80910cb61c7c346866b012a067c011813d142a171c18c837f0306001c06a827f12f20a5c35ac0350105171e4dd81a112e504f60118c650e62310461f81cb007e024432d871f0d1a19ac09e831903060bee003827f052e1ad209ec19f01a631943988c41187e072c01f80910cb2) (q (ReplayFast.packedGroup 6 0x5244ff4025804600fc30587308017075c0c0829f004a002c0c081d700c600fc048865d0e1e199c029809d804600fc30589e9135a10e44c4854301ae121424a812b029227ba029c03f0122196438e86930676008c3068053013a09844d68c5f059a309414942cd8cb21c74322803f04560c2451a898684c3196438e86930c8a008c3068a0b059a0a5c1498019045627741848c77132604ec09840538046185430586110c2618341488295052e005411582b904c210e42a1853f014e014c24a80c10add098632c871d0d260b34505400b80c6075c01f80910cba1c3c34286b30cb21c7432280230c1a0bec4f58261043e002c0018309052a0ebc0288995013a12141f142fb80c600fc048865d0e1e1acc011860b06be0bec2ec80a50e63150c24283a88bb3196438e8645007e183414a822b146a275a17dc35f007e024432e870f0d66008c305860d075e12142a180a5052a087c5fe402580c600fc04881810046183415d896f0b8e0a4414a8297002a087c17d835d004a28e21aec6150c16184421c85430a7e029c24a80d1063703342b740258cb61c7c31886590e3a193c031803f13ba2574012835c85f7018c01f80910cb61c7c31886590e3a193c18d80250bb227ac4a8835f05f5176601f8bfc8637196c38f86310cb21c743278063007e277c4a7835f00420bee18d806e853f018c0eb803f0122197438786b3004627ec4f1836313f226b4184898a85030334053418185020a7c0c082fb0d5628ac2ec81cd13a60d1c04645d9804618342ec8063007e1d72355c2fb00c6075c18c86aa85f702ac05b82fa8d57182c5d58a43007e024432e870f0d66196c38f868d183231fa1f1c13b026d0606140829f00c628040c083e31456075c35541818502280414f80b503020aec50c46ab8c162eac4d58a42853f0a0401185d70b9e183414f80a9016602d405580b713a628644b38a57068e28ac2e38a0106321d4435582bd014e10c42cf889c8d57175c2e7860d0b422272344c5d70b9e183431dc5a91139171e15d89ae853f0a04527829f0b8e28aa2eccc2313e1171e046848d804612263068449857e0d121f1c0230c1a30aa14fc28100c600fc0eb80910cb61c7c335868d07c6310450083190b8e0a7a1f1c28100c6075c01f80910cb61c7c34689f107c6280418c822305090f8e140806303ae00fc04883e3140e28621f1c65b0e3e18c432c871d0c9e0a04031803f0c1a0aec4d78291052a259c14b821f00420d76246806f07c60c6e0ba800c862f1124053428189120c5c312835d016a02ac05b8281057e0c6a1aec489062e189430580a507fa0d645d581d900c600fc048865d0e1e1acc2ec82bf06ba1aaa2ecc03f075604f218bc4890046189418b80b3016a02ac05b8281063602241a389ca862f1894305848917560764031803f0122196432e871d0e1e1b2c34486ab0d66182c2ec863b085e0ff41ac83168d570234510468980c60764312803f0122197438786b30cb21c7436586790912008c044863b0c162eac29185d914420d1c4e281530405022630580888c77008c3068345144d022621780d101120ff22ecc03f0c1614a429183a908820d641ff83fa86370c6c3448a128303008c30680a9016a02ac05b8181052a0054053842f142626bc4b0448d804201ca244c4ed091a1894244448d89da008c306862501a512265f78a2286ff0c0c4f54363807e315a1aec03f14be0c5a18dc0b50156255a18bc03f1879034e1a28a2280a7183414a80150c2618341488295014e08ac0294089802e029a029c0c50571008e4a5860b0c1a02240f181e501a60c5c01189231455008e069860b0c1a224c18b80d3011207940f181e10c16173c2ec8319131e008c25484891451008e04481e3004602dc02983170632289c1e48a20862f1cc404481e503c60696620891c81a7008c05580b70146014c345808903ca078c09e870b00a602240f28731004602ac05b8c4101a6078c09e831903c2069430684ed14860c5c52d814904161e6a18bc023016e07941e48a5680a702240f281e303c21cc4620860b0c1a014c48e89230bb2173c1d384af0c1628ac621898e80a702240f281e3004602dc05580b505020c5c38584ed00a6286218bc62505f7259c3448a5680a71cc46208023015602dc04481e50302078c140831903c2069406b8c65187e0d7c276896700a631ec4f042819456289c4ac84ed134106960bd89490d12265a0c0ca0112a627f4276868913f5022601180b7015602cc027860b129a272c34489c703022714044833b03da31f44c284ed028e1f141e4816a8113008c05980ab129a02dc4e58689138e1cc462089bb0c1618344df808906320d7444989c107c610744464181804602cc055894d016e272c34489c70c16173c2ec83a706be022419d81ed03e231f44c284af09da310a044c023016602ac4a680b713961a243988c41137602d44de8c65187e26fc4c6831913a607bc4c280d700a609a44db4053807e0094110863b0509008e4a5802318ca1cc46208c3f039600fc044805303c2078c0f280910cb61c7c335868d0d7606940bf818106fd069630581a5175624741f480d703060cc418c831b12420d8c51141a5932627e451080d702830c640c14053811231943988c41187e072c01f81a503e207bc029814103022664335418182fe060406b8319131d) (ReplayFast.packedGroup 6 0x98649089f714422eac1b08a228307015462080250016182c3068625124605c6500843913f1009602a82bd0016018c011803f0c1618340c181d70e62060421b8a2306be0fac44986bd02e21c3c01288170c9225640dd8c1d12ed080e1138a2283ff197438786b318820d8c4fd418380c626aa0c0c1d703b228aa02ac0230c1a112402a415581a2029a04ec2d50521015602a809d144e002c0318023007e182c0aa8a2b0c6210cc0e685430ea212140488a210cba26b4387898f0cce12220aac055013a289c06889210016018c011803f0c1618340ec81550122196c38f86bb0ea228840268bab1446029c15d836113ed055602a809d144e018c01f842f0862288c510814586be28ca04ec1d700c600fc0c181810122197438786b30cce1a2c04e818300aa06040eb8063007e008c048865d0e1e1acc34586590e3a19e4322860b0a7e151428f804f061209845c8855702aa26b44c28145040505564e28a3f02aa07fc63b819f0346277405e895c8303002c30585d70b9e10e40c0418380aa060c005860b0c1a18fc491804d00460a7e3128a5714020344327418380aa060c0b984310c4a295a0c1c5d70b9e0e9c2d4800b0c16183419e889080ab060c02a800b00c6008c01f860b053e150c242875106350a7e0058063087210dc5108a2306be0d8c1f586b1044b1c7c35d418383ae015421d800b00c6008c01f86150c16184411285430a7e1214048865b0cba1c7c387868d0d761acc3338685030602740268bab135a125418483e90ade0a7c066864f8576029a0c1c60b0046150c242806303ae00fc048865d0e1e1acc342865b0e3e1aec32c871d0d96191429f854508820ffc0c183f91471060e0058063030508960eb80550016018c01f8439086e024432d871f0d7608944f489eb044f0d7c1f5422580c6075c01f80910cb61c7c35d868d0cb21c743228439086e002c1138a390eba08941f240558016018c01f860b0c9e01545158a2103b22eac51180910cb2196c38e871f0c8a1aec0c1c22507d50156327817300c6075c01f80910cb61c7c33586590e3a19140eb800b00c600fc446891f0632060c0008054923f182c5d5865b0e3e1aec00580630c4a293c50083e50b8e100c4b3491b806a0212446c6590e3a1914112475d8132018c1ff8401080628bc4ae85c7006a27e44d280868ea3182c2eb85cf074e0602366c9e30b8e2542327c3a70c7f002c2ecc60b0bae173c0c0c5a91209034e4ac85c713ed002e01181810016034c05480b3016a02dc31882fb057e0d1c4e584330c9d122606b8c3481a7008c069848901190c6e51089ad092a263c51480d703aa05240488c450255034e06981810c16008c2ec85430016018c01f8a21135a12544c78a2903aa05245fa40d38636034c2ec800b0302018c01f868b0d661c3c32e8091039a0234318c60b144e2e444df431b81a6002c318863e81a7182c0c080230bb214fc2a1800b00c600fc306863f05320af418d86930e62024436680d28e6318340e68345137d1b361af8485007e19743878c10863717640c0860b0046150c29f863f0876185430883e3099e0c6a349c60b17220d1c513468b8c16008c2a184850d0b00fc1d646518c160ff2327cbf1014d18fe01f85d90302182c0118543090a0e9c32785cf0bae16a4031863e8c9f197438786b3075918fe24381790121176601180a50c1a002c0c084390bb20d145104631985a16e450245d98bb2060421c860d113a175c2e7859e8bb3060421b80a50016008c30680d300c600fc0bc80910cba1c3c359836280a718543098069080610a4306888c804b00841af840300e2194c328870f0e3e1acc366802480170604011860b001602a405980b5016e0bec029822107c617645c889c5137226b418489848bb3147c130830913d9088621984391479014e0c0800b016602ac05b80b505f60b3418c80a90046088402983e380960af40534221830210dc11042fb8c1626f45c88a12859b182c1418b911376171c4a6428392c2171c4fe4221801602dc05580b5030200fc2198a49142625841af85c713fa05d438f86b1075505d6335868d0d760882029c3a70d11002e305818100460a0c21b853f0a8a150c24283fd06ce0d641fc83ff1756002c0eb8063007e024432c865d0e3a1c3c32786cb0d66199c0298a2f004e05d404e829914161104345829b00e50a6630583fd06ce005c1fc8613057a022405380c30ac505d6141860b030210dc1fe83671756008c29f83f907fe0d642a184850016018c0eb803f0122196438e86cb0cba1c3c3598053145e009c32d871f0c62193c2a28223001a05d422089d48507002c0eb818100c6008c01f860b0122196c32e871f0e1e19ac34686bb0cce089c1108a39135a10e44ca854301ae121424a812b0292292a130c299132d089e03181d71355089601f800500a9088618c81d700c613bc62883e7050a0a0c1ff80070442089c112829702fa067c19b806d0c66246c48f80330115009601f860b075231bc220400b83ae0604031800b0c16008c21b8543090a0ff41ac8017003a2eac01f860d004a310414a82bb0122197438786b300a609844f44053807e0ea2012c60b086e0ff41ac83e1007e27d431f80248017075c0c08063004600fc30580910cba1c3c3598667001631044fd836313f226b421c898b0a86035c24284950256)))) (q (q (ReplayFast.packedGroup 6 0xd862f7859886bb17bc2ca43298bde165a192c5f109050c6e2f8847e860317c423d42fd8be2120217dc5f305f90b362f98300853f17b430242998c1a0ca2141c60d06490a06305850882830f840a0427f8be62e92130c04b16f50886005893c8407002c49d41ff801624da0d2c00b1265060e00589448087010c5fe4051928e01420adc1e10092056c603418180c603540d0817c82f71c1c34841798b620aca0bac4d30bee180a0afc1e50ab208720aac04d0781052630d83508283182c2eb85cf028224920a2c00b124e0c1c4964141929600a415f860d068a07b40f8817b09da0c1c4f841378d4e1b0a04ec71d0cd100a6308835100522fdc005809d04da24d418289268193006c1d240b583d605c204ec02902de02d404e8bfa816b2fdc0a240898846021a014cc0f011200a4005826d125102260448029181e002c13689348113303c014896b011209b418c82bd0096175c2e7813703ca0d742cf8486812300741d2408980523104005826d125d01561dd84aa80a713bc3194029981e252c029805513ce00a405a81e103de0322029c0290016014c49b8a51079616d45244053805205d402983cb0281014e02a81490c2a02440f285c7038a09f40ba861308520cf4044830913da014c366414982ea175c2e785a1029102460ba80290122171c0aa83cb026f002c312894281a713942b740898c1a26144cb89490346100c3f9402980aa00a4511808901a5027618389e68113049c09b8c6880530154044805513ca018c0e580a10c1a05d404e81e502f209f44b785c705220a5414b821f030227a44c489b90d9a275c1af80d7034600a4056800d02be01ba0c0c309130a25240568bfc82f3173c2eb85a9029318340bc89e30632227204ec055014218340a4809d123902264f5808903de1c2a0bcc309090e0c644c5417580aa18440f0835282ab055418489ed0b6a27ca0b9c0d10862029a0b8c0d10866029a02ac0550c1a0aec04e415f8c6a194a0aac6130c2a10a4305860d02f6265c4a48403067a222a09ec6af00e501562eb85cf0c1a01544a581d703aa06044c789ad0b5217640bc889c80ab01540a280d28193002c49a83a7027a03220a2c303028902460488182828b0c144c44141801624b4184892681a7279c05ac307131d0246276817b061227c202ac0551296024405a40c9879628ac4df86150c1618442b58171144d02d606980c900920882048c05501a6024405a83b70c1605545c885cf0bae16a40a08a270b6a28b20a0c319090d0246048837f1445024661f8055028226b44f28433029228840488144828305541d3843102be184430a856b028228ac4f889d314ae098402180bb133205d20a0c60b09da050431289bf02e3151c47d415582aa057e3858a2282ab04dc515814986321a2209bc4ed0bb1034e005860b0bae173c30689350632224c2aa89ad0c7502d60af80a9809204da048ca27017626fa02ac0550c1624745c889fd0b6a280a02ac9fb13c6010c005892f0192012461f860b137601540548091015a02ec4a989fd005a029c62c8a010a7e111c16780868153278c021860b0cba1c3c359891d135a150c4fc848518a901564dd89fb13c6010c02a8091017627f4219891c80ab278c021865d0e1e1acc62c8c5702e1009605283448017002c4a5402398261912005c00b011a1234005c025016e02d405980550046002c01280b5015602dc0a4860b0bae173c054804b057a034c0aa84310b3e2412054c0230016009405a80ab016e0524054860b0ebe1764218822081a7002c4ad8025016a02dc05980d300ab0bec02a40d3804a02ac05b80b3059a034c0d28025015602cc05b82cd0046002c0ff820302e6013414f422185a6029a101c60b0bae173c1d385a90eb60a7a0ffc00b004a02d405580b70292175c2e784310b52182c48241498c1618345098a2712460a0a012c025011a009460740898612265202aca371409009602a82bd0046009404481d70e620d1c34981808113015415e80230c1a0d14044802500aa0af4620804b0016018c011803f0282024432e870f0cce0554312814882ab05545134141844205040c1c62504c1050651384311441022602a82bd004618341a2802500aa0af40058063004600fc0c180910cb61c7c35d80890c4a05020c1c02500c600fc0c1809103fe289c2198a2a83ff196c38f86bb004a0154620800b00c609fc2198437044e29220c1c02500aa0af40058063004600fc048865b0e3e1aec3128089944e0224101402580aa0af40258023004a060c0eb82810e61060e02a82bd004618341a2802500aa0af40258063004600fc0c180910cba1c3c33381ff029228ac1ae8a208293310400580230c16183413085431246121401f89f9094612544c589ff01ae052409542618c1618344918a0083ff018c01f80550306024432d871f0d763104005860b0c1a18941304183804a01540058063004600fc30581830122196c38f86bb028228ac113853f0532288a0a0c65d0e1e1acc32d871f0d7619ac02a8c410016018c011803f0c1609fc2a1853f090a0a641d481ff0012050213fc00b00c628043558227149d060e012800b00c600fc30580910cb61c7c35d8625044e09fc511402580aa0af4011860d068a00940c181d7030210e45104183804a0154620800b00c600fc305860d0122196c38f86bb0306) (q (ReplayFast.packedGroup 6 0x274c19e8739064e0d4c0b781f5043a15440c686ef0e7a1b9462646578a2206340e146558aa20a6e14d8bbe8c6312445e3847089fb013402585770b490a6e36d86ec80df11440378bc7177d01be0798946800f02bc529400389fa0672000c3190536000c0be8001000e195a001c6710cde1a3c32a8631000601ba500c0c1036e020a165c3750bc5088e28783ef0d55010e03382230596010a4ffc60d0c4519661ed865907bd27f626e823493f7145c2b549f983c625a2237c5bd08de16324fbc33713dd27d631089f3838a070c018808693e315dc1b149ef80da27b62418507081d27ae29184f08c7318e420449e98b62020415a49e787120e6c00f40c9801e03224f2c5f51389278e12682b093c318ac2708bc893bf0cdc24449dd80be09ea4edc6d10db612424ecc21906a5275e2738bc893ab27545658401158927562018405162d274e589830716a527363158352939704a458181531505271e21e863e938b18ac14f49c192d615324dfc21906ad26f61bd85889377147421449b989be0fa24dbc05f09aa0eec1ed49b580be05aa4d7c3310b3305dc276859917d126b607681c69357144c2638722934f13b42ca81b0934b13044d0c45308e5267622884b708e5266616a8148932f186c4cac15b06a5264e23986d10dc6264629184f2931f11841d3498d84220d4a321c64308e5262e307873493130b541ab46f58dea12024c3c75f08e126162f286ce930717dc26b8bce92ff069c56a4237846e08e42f1497d8bc608e4195497b8a82025422640d181a211324bcc50f125925de12c8975821a0b32153c03101860a9c04340cd819a25ce0f280a68e0f1184383497184c209d2320c6410e3125be60184f292db008420180708caf0a6c0378657189525ae2c9848c92d30b0c05349678076007a4b0c1e701c204e2157c2af12bf030c043495d86a606f4311495b9706189a4acc4e50ad1253e4a7835692af10042a5495389ce11f24a6c525127a25344a8c33b1871223610c85131119253e342856e929b12cc5ee4949860a2c224a3c451096611ca49ec451127925162598525184e250e2a685930e6d24f62598c2708e61b5439a493b849a2ea249bc10905f524d61c3801e9267044417d492f8a260c02496c4610781049606d8194823f0494007811e92570e4c1b1492986c60de42384927860224962ee83629247116c11a492188b60c0248fc18d123b0b8c44ec61304fd224e315862291230314226488d8ade15a41ab868506a5222e18085d31791205e24187f38c8216ea3afc55509191d76291854c8eb7143422d83e88ea30864316856e8e631b4c37c85890b7a11c2396c45b05f91cae17182fe8e530b8c17d4727831a071a392c45906351c8e22c83e88e431364180471f873a0ca238ec62d0be6188a38bc62d042a0d4a387c5110e0d1c362bc83628e171bbc2a54707831a0f02380c397176113d629184f48dfb017c1ef46fb8dce1bd636a84728de7093413f46eb822a0bf2374c57b0af2007a370c43b0a951b7e21d86d989b21592367c92b0c011b3617182828d9708ac14746c985aa0d42363c43d08151b1631686228d87114c27b46bb85860c8c61b45d780ce175a35cc0c1014d1ace28783a68d5f00b404246ab8a6e11841bf46a98b6210aa353c4fd16fd15b627285678ada186c2b346a5826204e424c816c8d47036c0ef81b503290196032897480a30734028469b8872055234bc69705ed1a6602481ed014d1a560f781308d270d343114691804230ba346cb450b6a2d1a345c0ab0042319a344c343014d1a1615f81f102e11a0e1a486228cff047409280dd175119de2648459046919d606c813880a300840d180508ce72f3c3ed466b88661502334c59109e1199e34e84868cc718641ab465d8202090c00f465b86ca0552165c2cb0d05196621881548ca707b406c81308c9f006407182fb04bd18d60fe867d133e016220ec0c5083a021a317c29b00ca18d4001862e86d7033c10e436986d60da42f146498696188a31fc48d0c77164c2a546398a8e123231ac0610d2904f6030813c8c63019462d422780ce089a309c60d175d05ce0268172895b17b42564057807e015a2c6c5e70b1905f6031817c80e70184039417f80c605fa1d5c045075501be030806e87cf019c1f343af808a0eba1d6c045075904ae020812a87cb019c1f2407180c201c2204c43d08110bde2f582f688ef17a423b44758bd211d2239c5e908e50a16032828487d7019c1f544718bd211c22c7c5e70b1d16262f385888b17179c2c541758bda05d2307c7170e19182638b86de8c0f1c5c37d44898e4a1222302c7250d89180e39286728bb31c3c33145d78e3a30a22e3c71d0d71166635486a28b2f1aa434c45958d5219da2c9c6f50de5164637a86e88aaf1bd437045558dea1b622a3c6f50d91142637a86748a0f1c1c36345058e0e1bf2281c6a70d9d0ce637583388a031c0434d44ef8e0219fa276c72d0c1d1236395860e89131c8c30744878e42183a241c7290c1d1206393860e86731a9419c400d8c720032028c0b3007e01420c0c1cd030111fe2f6860688fb17b4304447b8bde164a17fc5f305fd099e0258266864f183419343e98be211f21e0c60b0a050ea63058504874f182c283437f8c161402098c049026104e60248138826b012409a4133809204ca1b1c5ef0b21) (ReplayFast.packedGroup 6 0x23ec4278913066632041fd83731957308c475866988aa12342948668990316b44f8890e95b308fc21e8c808dd712342c889ea802f14641ce82fd0b5a005c2ef857b06ea2eb41fe80db014610bc37581968b07242442e8917117208fc2c1852315b22d32654c5230a4d329e1878788994b07e40d64ca386161f32650c4e10f11327e19a83330fcd10364568819081a213a648c333047e324261ec5231879308e2658c22993b2f0c2df82f699370ccc3f44c998a52148c47646eb8a321bac00f8367085a06e417e4bad86562eb41934c978baa0c9a64ac5c113d532262e08c88992705bc19d829899231204644cbc30c0e0bdc644858c99170cdc6454c8f8af6091423d4c8d8bf2178a206c48d00da14242a3840c991701b4206c40d036232261bc80ed05f9321e286845b007600dc17e4c07980e189a642c28f185f0d0c1414b4b88aa20e256cc40715b129ae61784a48f1b0c3c3c64583866608fc5a585b5173d0bd62f48837115a0bd445545558bd2240442a82f5121511be10881c885eb2ebc1998b8885e317a442688751202242447d8333047e12fc535848d090632142aa850505e20bd423785830c6532164268875121223ec1998a26990703b417b4b8d8c1a2e32640c5231699261e229898698ff0dec3984c0b80be0f725e5c3e1109a213c5e5884909a630d2535c5e9181608fc2408bc30c0e1b5417b85bf0b8229ac2c54c0b909a302c4274c7d8b8a17242cf4c7b8b4609b41ec4c79887625aa63bc50f18b60fbc0c68a5f078217742f08613064e0ca4161841507420a3c0e28c2b002a27e263ac5df0c2531ce1828490930f17a44c34c2b80f2071461581c6981f303c17b41b380d206ca638c5f918df0eec2524c6b843215a2634c5d51389297e2888a5e85970dcc16548e7896a12fc4734a6b8bfe11ca534ca6914d6295c0c681c5038e0844090469785ba1a5a633c2dd05ed29a600c801b14d13196036848d0a8e1032631c42f0ac93186217856a98bf09441594b83891a15545c14c5b88d2064c1e0475f8ebe11da62cc5f90b3d315e29289c098ab0db421a83f6901f12d44074c51896a23aa627cb9d0b15312e0ad84a68b5317d42d44c4581320ff2621c103003d3106294852686230c443e64c3f87fa10bc2164bb38a9a2ecc3004c3d8a4a237a375c519073e1baa61cc0db023522162f285e7110930d62fb898317561294253846308ca0ff4619c0a302613096372870a802f005c6124c3191262372617c5dd0b3d30b6231801e85eb11dc23882f508dd081e10380a69857083c0904c29830a0712612c09f07f92c4e1ba83fc959b2c4c5664c238bee1292179c453097e2ebc17986e6983b119400f4c198bba17442524c15872627c2608c1e701c2065a607c5c108e52f2e5bc8bcb128d0bce36a82f308e52fde5fb890898172ebc22984bf0df5301e19d8bfd82de0c9a5fdc577178d2fde5c48bae97eb0b6c1934bf185aa094415c4bdd8a4201ba5e7c5f709a612925e3c5f50b3d2ee61058352975f114c4f54ba588ca178a5cac52911d12e46489852312112e1637186ec970712fc23b4a39947205aa449c5ed11252dee5d9855296a7309c4384b4784b60ca2593c30d12252c5e2588bce96270cb419a87fa961309441b04ae583ea0d3a571c2d505711e9e25c87a695ab0e5421649a78bd20cd407b89a6959b217c19887ee8d4b07bc352465d84a61972032c1d700c9193e06c864e800f0184003497b886625ea317c0af0c5d2b2e289872094cf14445334a498a1a2922510c1eb14411cf628e873c8e0f07b461146298a221c1a256c6290959000e0f580028e77132c39d46a783d61a9a160c2c11709295e52b8a6b010d0d561098354958b0fe41fb845b06ce0bf2535c011002629a614780a507ed299e0c683a894bf063452dc3c10bc20caa52bc09701320a3c00e83f694a310f42a54a4f8676189a525c21513f529260c68a2c8a0f120c283840a933b03cc4ce4a4589920c02445c4dd1115290e26a84a6947f177c2d24a3d85c60c9a51cc0a90cea05b251bc1f10a7d0b3e167825e912f16ac44b4a358b5624524bfc335066e20aa0d4c1a912fe2c9a517c51307d105460a88a6681d315dc2cf400381d2000a357c0bf0d5d28b622d83c0945707ac0924a298afe007a513c4bf1309288e1958344846308c45dc43818056161c1c04a21886e13fc29f4a1f8b3e17e409c4a198452099a50aca6b028e2b92509c4b7097612f44684a0b8a3a07220dbc1b70109281e229847092d725ac2a941a98352068456645d98bb219b2502c3631407177417e4759809a01242ee85d1095d101655b840514c91d4e2bb847a8b4f17742e884aa8b47169c2e885a28e831464391473d8b620204216463186be0f9204dc09b0c561cf414f85f509ce1d0204dc62b0e7a026c21d804d008e134c26e83d906f21cf4258829f0bea1d4c3ac8451025218c23b1c30715051cf604d843b0e791cfe22884708e7b013402383dc8e7717dc026804908b212aa04dc09b08f91ce60a58a6e8ce3050c533465594de04fc534455182a6053c0a38ae28137154404d809f09a6150426e84b10092011c33887630ea61d644e5845103ea19522a8c4e70aa119c6026804b0bea169a2a8c4b1013e026c39f862b138a17542fb873b0a82154419d863b8c4e18ec39b45518e7e026c049804b0092))) (q (q (ReplayFast.packedGroup 6 0xcc04382af06a911be085846e8e8b1b0c1b146eb8bea27c430c829e8d87146c2ee857b0af2310c17e466986c631d41b0463385760d3a2aac8fb061a244c1cb884f066617ac28d84cb11d614a422a82dd090e149c31986e3067615c4279890f02de17d42d082310531132e22c84cb0601005e00b8437144214fc284c0a103e22f1200bc2ef002d13de2d68c1488ff17bc2d68b8c881b16b41ce836285e70f64178c26b0b4506c60b784f6802f0bcc64f81b1002e17ac206847f05e21f9c07b84810daa251c424830d10ba0c2c4c1878885e3005c0d882f3081a11fc64f85eb07c20bc4284823f0902327c5e1855501ee319a2aac82113ca20942d58a268a1317ac40e80f70902123436a85090a8e251c36188ef1162118428783c102de06b40fc87d313060c3448b42f1802e06c4179840d08fe327c1f082f088ff327c2f5884f1032242c18680f7047e244c2408bc30daa0bdc2e0890f08fe11ca206c8d9061a279446e42a18a22071c0e18a5707de1ae20bdc5eb0902120c5e1817b05ee0a8403489ac85eb03b40fa81c285e706c400b86690eaa0bcc206837306ce1c3c1fc82f5085e0ccc42a8837109a10f41bd852316dd0bd60d883e1115a15541bd82f485e7005c0d886690eaa183428e88f306661d14179818d14be0fbc1e08bc10bc21bac19342f3866614741f082f310ba224c5e5841701da03cc50582110f1123ce28e801711e6063452f8c5b07de0f042f08327175a0b0c008801518561a22479c3e1002e06c4334875505e317ac24386e3175e24144f282f0915b06c447988ad109923ce2f583e1130e23cc25884bf186a2fda456cbab07c217ac2aa8481090e08fc30386e30b1a2ebc4828571178e0bc23aac5eb107e2354199823f115a144452f875514d122b61f08bab118e1204243848d0a46181c371859311b213c45bc844f0b7a23042c585f9094a16d4258854a8eab14743aa818d14be0fbc62d83c10bc20c9c5d6801118561bae1a189688cd30c34489850793ca243a23fc4b108fd135e2ee85a08363135c64f81b106ce0de400b85eb07c219a41fd88ad0a0e0f842f58c9f169a03dc5c186ea915b213c40c8c65115919a61c981b089af06c41b38017072610361fd851114d2297a0d8c40d193e005c2f583e10362135c3348507061a1bae62a8c9f0bd60f84240848d0daa151c5ad80f70dd6251c5bd86c3109211845e74b7b9152260c18587a496b712342c98825100218ac21e8175102627f625985250a951bae42e88b90d8710f4036840a8a0f20fc452880b087a01b42834669802e103464f81b10a1e16b418686690bd61834449882501ee24642bb8329047a1a5a334c5ad0a1e183461844d78362103464f80170bd60f84467884f103203dc240848d0daa151c26b8c55115a01b4205843b061a244c1ea84b109a611cc22888ea89af183428785ad061a224c489440d802e06c4204c51114be29a42d68c768363005c1f08bab03620c342f58409081a0ccc42e8bfb10b110362438bf70dc62fec5d78904881323745fd88d885e70ccc41f82f3109906c65d585eb07c2233c47d884f08a60ccc3348481090e23ac36a86e30d8605bc0d8830d122617dc25284b109ae11cc07987cc836317742f083730c260fec2d68328802f005c5248c9f0a1a17c42f583e1061a06c420686eb06f20e442d9848d0a8e10244fe88b8969b18e440049fd8c5627fa375c40d061a005c5248c9f0a1a116c1e0816f0bd60f8417e830101da2d3400b850d08b60bf407681b1061a292464f89fd0bd6217448b823f0d2d103618680171492327c286845b078205bc20641b1872e005c524850d08b60f0418686eb193e05bc2f583e105fa0c0407681b1169b123428485470b262d340d681f916b6322c650885c96b722e427087a4969b12c44008825087a132c2a58525102506c600b845b0a1a29241e0830d03621baa56cc52517c106c622d850d060216b425882fd01da327c0b785eb091a14242c98ad9036201a4216843b0a96149433b89fd11ed2b664fe88248dd7327c0b7850d08b610362f583e1122627f4206458382c60d4a22bcb7b0c01005e30683e117560c3400b845707f20fec04c842f003a004c1b9836704be021c2d98b5b0b06308c64086eb109a240445588e3047e10f42928b4c8dd717ac375845515b1320619a83331126146c3f34ad991de212456c88a896b717ac47d884f12260ccc65544578722115a479c5eb0dd612042de84550c0e23bc424823f0b19115e28c830d002e115c47982fd16b627f44844b5b81da0f844fe85eb10ba245c199823f0902121c5e186e3192a0bda479c3e10ba623cc48489e113d70c2c3e248f388b2174c22785eb0dd60ccc42e884913c2148c4f587890dce18245df4457861a2eac2f583e111f6213c489833319560c3448985d313c2328a00bc017073a01961b383fa802f2eac1f08c81002e0fe41fd80a5085e00741b9806512122fec4824065851e17ac032833310ba01ae4f2885880cb121c3718b7900ca2fec61188f280cb12342a384870dc621743b388b9087a148c4f584f508162d6c22b806b00da01942934017990216b400b89f11209005e28c8cad05fa0c040768cb10666005a658c4dd10b9005e2f584870dc612045e185ad07c227ac2e082f7047a005c38f4caf8c121b9a656c5ad124932065d585eb07c2) (ReplayFast.packedGroup 6 0x4a445e409383860714018812080df11444ed401780de06341d082af00de005c2048093031a222c28885ef0c1a0a7c2fb898308c214dc2f183a705d6148214fc5110c5606342848541086e0e9c2e9829e855f247c037429b8536152a125c46307660dda037c06f0bfa23ca037c06f049611ec43e424b88e211fc31582af0ed2092a238c749055e0b8c4848523002e237445c843d126e1f6c26084710e151d2600b806f0e9221d446382e30c5605d417d88e301da25323a4c01700de1d244318869087a18ac4a981750f2221c426087588e930b8c00b8925114a10f43158175175211f44608613096205bc3a4492585c6114c5d482fb08fa184c07684b102de264a479c2af08f70b8c5f543f9886e0fe2235c25506b9097621783f884970b8c2d6892503120974235836308f60e34125484d8a46114c17184bf0cd21b9c39a8849920a189c0b7833b147919a636a866888e3114c36986e5135a11c2334c66908e51d5637184f284bb044c12e82fe8cd303b417d406f802e0bbc3aa862b08fe01bc0c6851118d22eb447980110032254c090452187ee004c090892a80df005c17787550c56261c2908333109a20fc291817512a6212403787888a4319a400b82ef0eaa261c315847f0bd6121c24484810db61bbc36a89fd0a42231a4fec5eb09021b5424486ef090e1b6c315817508fe27f4290c52108f927f6471843d13f9289e37386d5140d22ae1e882768cd3005c1778755130e18ac23f88a5115620dc19985230bd6149c243833b0dc624140b78c970cd11d1e01a81c68a4312c40ba84e70e8e1e94229847301e61ef42908a508f4b23043d884550a422efa3a3c8a511522f743d246698bd6120436a84530a4619a430c8621179212c423982f5138119a63a3866887370e6c1ae49878a0e024a1d0c5ad07411d1e1bc8b17130d024e3aa88890e8e005c157818d01261d54204851f10d212fc3a68863087a152c3768b81144e0c3c31386190f220cec4c64747855e063404987550e8e0c3c513878b0c3208441ab82d913e91d560498017055e102428f830d1226063444588dd0eaa12cc48c89f111ed18ce21b83f688130634288840907510abe31988750c660abc44449298aee27c2157c0930c66005c43e886910c621ac22984bf087a152c37786ed110e1b4c3728b810aee11cc5038929120a189c07683790c4205bc19d835d055e071a524c4a5095e13540984a4581e62692513c9250cd20ba417589e682fb17e40be463381260c34484863312af0ccc42e4633944e255c2f58487170212342c8891309821f6c482852302de189c19d8bc5053208443194957944e17ac4c3848d0b26244c45c8bf70a46255a513c01711b9282e2bb835c935b0de423980ed135a05bc48249f1877631620bec3bb0b4900360be866f001926b64458613175a0ca400886211255264622984f29257070c0e380c1010d2496445861308f5241622989909043095c1b0446b8af615e441040938b5a024c1d0c88b1255024e2d6846b031a0e84049892a874314742d6801300fe0e843a248b185d20a0a049c189030a06342bd85791742024c410488b8bbe15ec5d6446b88d6063400b888b0a1214742d68541072610cc1f78422911716b463b8a668e1b10dc2a0446b872611aa145c761050508ee00a823b0516029a339c52500dd0126024804702d111ae2d6801709ee1c3423584e90bf6222c023865888d716b4386851d0e8a11ac27b82110bf6222c3398047009205940dc83630bbe2eb2445c51d0b5a1d14235807f0ce62082235c5dd0bc211ac19481890c25005e1cb801690d7148c43a47598a42152c37886090d851d26626852118491b0e4388791013e11545df40178a36005c22d8a49031a0c041d38509086e13242a044fd85c60bce08b82fa802f005c28d84dd11160c0430c8924813f1494291886a802f146c2aa8016812714fc3ac4017802e22c43a4810b022a045c444809f0126177c2ea82f3135a1d82179c30f0f1d027e4588749022a040c27e80930d8617bc30685e306ba17ec122801f076a0ddc1fc842f05e5024e023804d0126027c48249ad876a167a27ec7490bba174c00b811709fa0d723a4c51b05fa178417d874891e72eb40e181c70022084c0434749802e146c17e85dd06ba174c27ec8f309fa1d22482c44d07b123ce122825716f922c628d85ad11620d8c1b085df0af2184c0dc8744916316b428d8a04915b25840b248938ec20c9a410c761003e06245d6476185d20bac00f475797560fe461984ae8e8b30fc21542bb85760a3a00bc51b002e116c524818d074e10dc28485410e8a29123aac5eb1172217421e83330c7d1d161ce873b86ce0fda339c5ef0c1a0ba42bd85e28aab11645224017872e005a265c7c71736239200bc673002e026e199884c802f19cc18685550bd6146c00b89091156132c246843d11c6164c292854b120a12c42fa89f10c322f2200bc0170a3616b4215807f0e761d5404d87448eab1d843a2473b802e16b428d842b00fe14941b186c30ec21cec3ab4673861a155400b867306662174375c4dd08f919ce29185eb091a164c3aa85eb091a164c291851b0dd610f45ea854b0962055c18083250ba6042c33946eb91721bac45a47558a3616b45db842b0876152c2588301064a17742f081b90c261c7a1aac51b0216137c19242af8c32)) (q (ReplayFast.packedGroup 6 0x3428d80f905b617842f3801510ba0ccc0bd89090a46149c1888481060a0c2c2de86090fb61244284417b802a2174199823f001a146c07c85e10bce0634221870f074e14dc11c80ed0d2d035600680f905c6005444482e30a3617842fa8053821626e2006c0f905c605ec00684bf061a21a2006c17b061a03e40bd82e305b6179c0cf83150e9e1d2c434805310ea21ac22985ab0c021c4c38886d30dca170c3988b8108e624142b9857506fa189c06a81d70019014e07c82e310d205ec3a685e1031a14441d3862300a616ac4318317862e1802311c2e30be917061fc87568aff0ef42cf43118bce3242150c087038908e628d82fd038e105456240f9802a03e4150857f122608e45cd831084730a8407c857f0bce23ac4278333047223ec29485c08c1f17e42f185d98afa28a22e0c455091a31042c8833b17fa13ca2bfc17b061a0a821d0c57f04c6169211cc23907410a8615080f910fa24dc18787cc85eb0e2c17e42a181f20054150887e85e7268c24842a185e605ea07cc2a1061a03e213ec5c109e50606187877e81f30a8413e80f90972131425f88710f222e6c43440f985ea0a8413e80f90a460c3c3c88b9b0b5621a430084530e261c443728b81180e13ca07cc4eb033e0c54438809f0bea04ec10885ab0c0203e438988690dca146c0858121189903e622a86010e261c6c36986e50e62164c2398c4d06fa153406a80f90bb206022fac30f0f210bd6150827d05ea0c3411c887485eb0a8413e82f5074217d217ac2a104fa0bd42fac30d10e90bd6150827d031a0c9c186818d0a220cec17a45bf8842188a265c4b9097e20e2150c27d002a05ec26582a108b2146c2f38523111217d40b7885d047e0ccc240848d0b2216fc27945f58bce0c9c19d89570a4d0a86265801504fa17d40b78889054223da2fac5230bce0c9c19d86270e6612244ab8888854313ac15045bf8b7a3222265c17b002a09f42df823910ee121418584ca847306343098bad065608c411c45bf82f6005448483a188b6110a13ec2f302f609f442683a1126e0c3c3e2452189921c8a284cb9b11ed13861218253003d09f60bd8937061e1ec20bdc015002e245c00a8913002a05ec42e423b9316189a11cc18d065608e400e83270686144431484610a6e0e9c11d8bc107ed05ee270850902f60b6c00a85e70a420ccc11f848909da121c39985970dc60bdc07680f304fa24243ed8523120a189c108833b06a6186c0904521802a22220bdc4e10a1200542f3817b1112242419985230912121c39986e3180e24120bdc5e7031a0c9c19d8889047e05ea284c509002a244a284c4e1123e0b8c49b801512121f6c29184c10a121b4437689a5029a1532284c52317021b8c42445078a462414601862684fb08fc19985e7031a1444283829904fa1422283c33b02f714440c682dd066605ec293827d0a3e296a270c01511b9102602f83da862f31fc38942a18bce217448483330a41026e26184b50f6d024e22a831709e5005600a850680d71154294896f0c4d014e288818d07e210243b0401597a201ac00b80150136014c44185eb1202183c47740538126005603582a1002a17d428d84e113d6014c18587bc80a7148c2f384870dc6122439986dd08aa31345bc874902de014c13e85bf0a122efc3c445f58bce18ac24484810dba1ccc36a85f50a46189c19d860f118229144c687bc8c1f122439985230c4e0cec24386e30c5631343a4816f183e2f122fac8e3118e149461384b308a231ca270c51b09c116a616e860e854301ac1508015013e179c31584890a4e1b7419d8875131a1b0a00ac06b002e063422185e1064e0cac5d6801506860cec2f6862b0a2227fc0c685e70b662f044b483ef14ce155e28f8526854318ac171891d05f606340da80ed022e0d4c19d873511c624f4463412182de070a035cbd1002e01ac04d888306662152049c09b0c56110c2e985e108b611a44eb818d175a0054008832706820d0c19d832b0a2218ac049812103ea2f2415084b114ce147c445409b8c56005c1718bdb123a1e945d482fb02de063408b81b50a760d5c1a9826f0676026c61e86270e661b944c88c4d1179026e3e188df187a272a035c62b0b52026c39a806b0a46155c10883530676189c39986d30dca1d64199883710b217d44f08bc9107e12c444e475990e2218c3ac851b10d212cc44ec37b140d222e4a186268f4b258409a801905d62eb2035c5a901361cd4315851d0a46155c10883530676189c39986e50eb20ccc035475990e231340b78bd305e9155e2ab833306161e222abc5230c5621c436187910aae182425d87370de215344a88b5289c327842e984e08e6b18ac1718bdb123a0bec0b78117036a0d4c19d85230c4e1ccc39a86e50c1226443d2409b8b521d6404d88748eb316a431582e305f603b408b88e3129a231a2d4c62b0bda005c0c68511088627fc2ee85e108b60cac1938bad002a16cc1a1833b0462063448e8511178225a41f78a67087216a417a833310b10bd64388869128a0bd449e4053890e1b8c2448733184e3134029833b02de2fd23a4cc4d1926309a385c23d175114865c48c4c8a1308fc0bd44e1821613841f4447f8a4614943da44718c1a25f45d644438a22063438783a70a121c32204c10700fe071a1d0c18d11390c5e6578490855f110c18b429f8f5a) (ReplayFast.packedGroup 6 0x131445d4a45948a292a4b9c43712e52c0e30c8350953b284c54e88ec8ac7111c2b14a9d9426130446148e18b6a2a123d3c8e10a4a23e204dc09b0f9e1ecc25987be81371e9c04d87aa8f4f12fc3d34a8395062c0c0a38a9c9507054c0a18a828e732e9c2a0415782ae1ce258bc45910351c8e2668722961708f464149db8722276a361c6c306ad12462488164960307c42a04a9b8b62003239ac61b0c32108c2158159818a020a0a8c5b10e69052e2d782510ea504fe09f814b02b2054220ac4150d010af615e826694a30ff41fb850f078116762cd859d0bc528561d5800500ad0a9611582a5051d0a5611b829492cf07b409c40238756008c02c46bd86d2259a113c35f044e1af43b9ca3107550dce21b83728ee31dc43b984bf0ef5274e01b811c9243130c26288ca8927126c24985e2893f127c25082328e731ce454d814716011ce60ac87388e5f02cc3974809943209ea3d2c5110f491fb628e8422863309a41a7428586320a1201dc03b0749048e0188122806b00d42f785f106ce2942048c5ef0be2004404846fb9242274a32ac777101203cc3f644f983d613e40cc455188a61bec27840e781ce06520a6c551029a19521c9c39314292c2621e85528353114425a8472834706a40d14af38baa177c2cf4ae98b5e2fc251fc5d5147d2b9e28583a6958b11841404abf8b5a0d8a501c0ff025a13340b4471f8a320e74501871e883b006c23386b3083a0dfa168c0810b62062c0c3801f05a231b44f4419383260a241454193803e064c44942d18b620b4447283ef06fe05c421443a38b5e0e8c5a340c3856e030c0424a818af6092438f4a69849a0aca533c61706ad22062d5888094b708542b44a5785a60d42528c415074912a62e285cb03ca07842544a4b919a13143d74a45897e130c3e54a2f8b8a172c1db84a508660f7227dc21102d90dce1b984fb07f928b606e801e945328ac1bf4a2785120caa40dc519073a0c020f3c1eb03cd07660ea81cd03b22c0a020c03f0082011453d42f38b56206a057c2f30c4d00b601680ae942b16b41b049fd81b6037c1e048f58a360bf225bc8f50fb212dc46d49eb87e20dda4f0c1d1017619824edc5190649275e2f4848883472afc57381a315d1055e0a1815302ae2a024e5c019023504ae06b812a8b7f10442df49bb81ae05fa4dcc1d115e51cee1af83aa8ce3136451740e581ca04e22dfc42f0e7510760f58194829b05340fa85510ce1080e01a841d010e080c2df413383de2e3a070c0e1026526b621a836d02a9269606c8134934714bc631837e93270f041d3843706ce188c449498d8076097a479c769003e03f417d45a580be23ca1dec57d077a16924c5c451096a190a4c3c5ab130925f608884df063518ce2ee83c1074e0dd4319496f865e23aa448c4650955104e209889092b71bbc2da854a8d431a842794957850e00324a8c1df03290ebe1af83ae928b10f45ea49438a1a28b249acb55060e2c7a025c04d0096168a492c1771899014e28d8052891f11442474921860a0c0c585491f866e2e7248ec50d06fd190e3218600920b18ac5dc46a981021aa21bec51106f924063168a4a91fb16bc584471f8b5a1c7a0a7c511029d23ee2868920910b17ac442488d8bce2702213c62d111910962138621084923ce1dd84d507b923ae2f3848891cb0b5c16880a691bf03c437a48c786c6323c4f348bd85ce0bea456c4db18d522964ad8600913b148c31340bf8ba6175407540af817e021a000c0af00011aae28886aa90f322b40e0487789a2169a23ac45308e91aae34a83a70d5607ac053486b84260d5a42cc12f02d5213e0ef819c8e9332643a488fc909b118c1bb4849825a03aa41cca27175d06965c381a4871f0e3c22e82fc8d1317e45d2403d820e00f20f3c1f1064d053e0c586888267079c099413f942a053c09f8a80906f079c07081308f9b07a40ce47bd86ce007a328c65100511ede2f082fa81a7025406947b18bbe17442d3893705f612940f7810102611c3638683a68f4b061c1e0478d86ca1da23bfc101003d1da617282e7003d1d66300833b12b5107601a841c8eaf07bc0b5475588c21a523a4c52511c91d0e09884a68e6b02044dd473182120b3223fc47f0f8214a43db46ed8a22061c1d340dd81ba037c2f1420f83ca1502103c20f040d1b2e2f4863e8d53147435446c38c36070a34ac51106fd01de03b81c48d1311a41e0462386821a222e1c5170d8915d621c83dc8ae715cc25a84c30f7915ce46084bd0f61110e49184428a870ecc1ee45098d961b3227ec4ab0d2a1292248c9610385110e28b8391088e08d4192845d08861864216842303762e642b344438a2e15bc2b281bb173210921bec18d074d0b6e29482da86230eec26783da85d713845d442db88aa2ef211cc4ad001905ee3aa848681a702642a14017888e034a00ac45316950036006801702f6005448682eb001a005c0bd8015121a08e416d42eb85c60b6e1868878847300340bd8017002a243449b830f0f9105ee00b8015001a245c0bd84fd002e0054006891711aa08e400b8015001a245c48f817a84732404426817b861a220a07cc30d0f19035625c88bc801b005407c82e3001a2c9c43e400d81f20bac17485e1002a003428d80d509620fa4180810b022a05ec26283870e861d820bdc7691269035606a830d01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x15220ec3f10839104e0e7872e877f142c4d143bd89b2110a000c1d700010eb626f853c86df18b445643658c5a1b7a063c047018d0ce62fc857e85eb146417a43158bf20ef2168c42f082502160dd808484b71184355422389b6109a0e9c5eb0b5106de007864e802f145400b41ab86ca0dbc17e413388b22e6c48e8196818303040db412b83aa04aa090c20b069d047e292863a815f00342d88b8c80f702bc43e807b10e217d44c08889015e21f403d88710a4a1bdc43186ff110e1ce438d85930e2614cc45240e986f227da03dc11f10d203a4258845900f631c4443411f81d202bc43e84bf0982115a074c13317a2222437f888717a222242f280af0c021c4c37a8bd1111201ec0d587ef0266180438986d30dca1c6c2c9811f10ea11843d2875507e214741e0822301d21be43a685b10102239416889e9057230ec11e825b02fa220c2b8858a823f1474057887d0a4615340fa8121023d03a65e88889015e21f4300871b0b2601ec0d587ef0e961d3c18a800d0c520a5c43a85230a96153421f81d301d20ce432f414f85b221aa099c863026602bc43e843d03561fbc1d6871b0b26152c28f8523029e21d21d6c887015e18044ac8b8f01d106ae44385f9075a21d4230807b17a2222430186f103550eb6057887d0a4601ec1df8863110e02bc43e84850e961d3c5e888890c0615b40d5854b0a9a22944f084d507761adc1d68b70877f221c057887d0d9e01ec1df88750a461bdc09946cf910e04cc074c5f90bca03a436746f189aa31ba301c6f10e2a1bbc2f2860112b2277c41441ab815e21f43c881f90a9a154c28f8523087610f443a88630a1e19dc4348bd111121ce438987150c061b4c0d546b98a4a0cf429345358a4618ea22bc5351111053e1ff875518aa11843d2814f110e17e452443bf8bf211841df84a5096202bc43e843d171e13542698791111207e44ac8456877f0ffc0578b8f08c21d341df8c550eaa2b141bf8acd0322188430d88e506ae05241a083230d720ad203dc51f00f5196e1ef865b07b901ee03d80af10fa17d44a7888913032794443494f815e01ec43e86f710c61ce438987110e362e042c98c27110e14ce27b833b015e21f42a6853303ea2e3c42fc2d5069d1ce630086ff8ada221a37bc5e5015e21f421e854b176a1bbc4ac86f5971e12222fac4b9097622244a987908b13079439c453d821e0e6418d407b90e201ec4418929110d01ee438807b0b5604ca29ac9830f2104ce5e88888823f19dc434407b910e21c42fc83bb0b3e15c42f3807b090614142c4837908121e4418789e5111101ee44388710bf20eec2cf8571015e2e3c08f813305aa01ea099c871110e0eec057887d0e961d3c37b86f917021c0c31385bb087e0cfc52982d514620eb45b1411f815e2e3c14b887d0e961d3c164807b0dee1bfc5c085930c4e16e42a781d1180901ee05785890b160de411e840900f6132422c88fb07aa04cc255407b8f2202bc5c7887d10d226f443185b10572020403d87ef10be047c0fc80f1130214f4575453391d6220a057c0af095a22220bac5e90de902be2fa84e502ea02bc43885350a66179428f874d0c5a086409387ef0e9a0d4c1ab833b11ca149c19b8828824f18b428b894f0e2d02be4c58869043202bc09389b4815f18b425a845102ea147c4d480ae93df0e1c180498b89b61d34213417b82ee05ea090c453134213cc076812082eb18b40ba4959910e16ac525494b8bf20eec53540e98b560eec074888289c709441c9417589c605d444444e389c6252a46fc5e911bd252e4a5817582ea17d236fc51714b515b62d584f7110505d60ba821912b105d60ba86210a26145c28a88690fde218c10c85e906ae0b2416a8829066e0a8c4f7823d06f20dec1b0888282eb05d410c8175087615b20bac17510d2144c36f41758f2210ec236898b0aca145c28587ef023e21d407889fb15da14a44388175061e22224fdc4c3129711f444441ab8bd203c44a58473134211dc414844f10ea0de42d883c1085a05bc03481aa931712c43c884e3099e222443889fb131608543f7498b88a217a4078898b0dea16ac4438337173127ee3c8843b13f61fbc07885b513152e664148a4b8296220a122c2451495252e19b8480915b144c456485f8fde1834305894b10be05dc43a4b8f90520cbc19b885f001a1fba5c4c5af05aa317a5c3c69f170b0984141469181ee06b2030c061007e02ac3484b838bf212aa0e9c1d303a22292225c5390f490a8e19b806d08960a8a5bdc5190601036625580d909f92de62928bbe95630b7c19682f68d3f0b14133431d821205b213ec7330d3e1b9413e831c8f1b0cdc1988834809b01343c6475f8bd21d7a0cac195033607ac1bf4aaf9562100c5574b1593aa2c52433c1130202176232ac65510ce03c407b878e90cf1ebc077886693f318b44ff40c7818e27e25b7c1c50062070a5adc0370066071a5a9c0df18592d36289811107d2178422e845f09c20bfa1b1c3630af21d12514ca29131d2d2e06d8196810b030401880848ca317cc3b486510bc5015626a805489e315345c284f08caf063432b82a703892d1e00e829294971ba41ae440989aa1022463c113149520864638c8f0dd2279c4104b278ed20bfa1cdc57707352a7630d842c8aff15f42bf4a4b84b21caa509c5130add22ee5098a9d0986) (q (ReplayFast.packedGroup 6 0x1b54413805f0cd2251c3b480ed076a0b340b28a3f01c60c624bac3b507b1209e12989748fd70b5412689dc8ea313943a8439b84ae0e6a00bc62d0432005a3eec8270fba0cbc3f549718d5e25c2408c807035220421cac5f90729268e16a823d13b90e561dd840907420e141ca801f025a01524c9c5ab01a9262e264872491cf0e44216472b89be0fa426f89ef08850ea625f84b91181079e1ee83df076a0e920c8c1910e560ea42f081e68e5706441d3410d84b204343954809901209e206ac8e701a91e9e3d385231729248608b85208a8713542a1483198aa16fc1ed47f9866e214a3f2c7f90fca0cc441847f9866e0cbc3fc48cb9242232a4c0c0e703d2049417d4739822e1ce417d897387320e1c3b446818d0207224b4c11304a6090c41b44d78b46315426b431d80be0c724adc86901b113f62f082e709f9044e5d482cd02261da24acc1f103da129a26bc37f0ba6135a41bc7690eaa0bea298c20d0a611a9e2fc83bb07422eb441b8b830d4e129a4a7c0a1051e24ce1a186cc880b09cc13f8404904f0cdc1988826925f137c47d4927861e1f4248ec8930eb510362bb840c8d6721f417d450981420d0c284418f88d2063c35948f5866e0ccc3f5438d871a2afa479c0dd023920862d687010206208232cc39700be137c32c857908ba2ec2472c2d513b921ce16a852a86bb0d741b085dd10e5203e04b80a5089920160688bcd089914c6298856a83b3203c4024043965a2dcc5aa8b6716ba076402148bf899a2c5a25eca03003d12d625a88bf097a1eba25ac4c3096a1eea46fc33501ee05d2262c4c509721eea433c4df0eb6219c47d48cb8f9212fc3d648bb928610dc44948ad841214440c389f28897118422548a589b60864509489388b61434444c19501b60e9a443c5f10c16116c2f1488386fe187c2f140d581aa232a43ec11910f90e7e28c838b864a0fa4180838b08850c9628c845d0fde110c1cf832480f301e40534207840e041c0b2459b8bba166c257419b81b6066a43ec105003d21d622888de8ad3142c2b785690a621112102c4550a5208120bdc4550a5205ea433c38708850c8627281268317062c190460f8a4a1794244895a81fb1ca41718ba90486094c37985f30c1a21a443a860f10ce041407e887090eb21a464648738c420c02231c4630c1d086e10d8be290e30b8c5d482530c261ca406d811c8eff0de43a7c43d13ed09f6198833d113a148c0bb827c8e0b078c382821c8adb136c43844c7898e15b2348c16f0a2224b2203c0810a3a0712202c26506890b8619e8b810d3a189c28f82e102de250a1b2c62d137d049e10a812706c906c628e81b088030b6416980a685ff0bf417f845f08ba0964123801e8153078405441478d22051c3a784050802101c53141c78efe071a367c1ed095d012e02586ce8d43012c3504469809611a202ac04b00a915fe025857e8887012c22141278096049a438c04b169921b60258b2690d7012c4b9486980962d4a2ecc04b0bb1183e025860e90cf012c43346518096194235ec04b0d79064e02581928dd3012c374428b80960a2a431c04b11c9213e0258992908b012c479482180962082103c04b040d096e025825a8f7b012c3de46238096188a3b4c04b0ed10abe02582ae89c3012c270476180961d8241dc04b112520b602589e6819b012c0664829809625a2111c04b04451976025865c8d0b012c34240b5809602d20b8c04b02e1029e02580a6888b012c222401f8096007a3f7c04b16f919a622884b50cd11f7e0fa8c788363020435481c707c206c215bc5b101020ada3dbc5e106f91e46266875a87d703f4175c04b05d504de09b83ea848b012c122470f8096297c387828908d11dfe42781c88247012c091801f16fa1d961c58b7a8eab012c089877e8e9f2abc530404b80961d92320c5bb0c8218020a9ca8502a62c120a1c14702862a7a3a6c45102e91d1e31689d88a5718b429542ff8e8e0bfa3a5c33d11150816198817a8403114c46f408f840a023c100472d8a1a1cb2031c06700c62bda3a3c5e105f90ae604085b105711ce608b87b711e91b6628986d880ef084c03b472f80721d1a355c32f06621fa2024c4df0222012449985e10e5e1aaa14ac2c305291aae1d688f3070e1aaa397c2e512651c062d6839d0a32281237fc39709ba2f2430c861b124d1bde28d83248deb17442e984dd0e01132e2658845096a20ea04fcc3b0565011e04f804710e51bc62f385e911ad1b7e26c851306491b3e5be82fc8d6f0dec4f6435b86b61ad204dc8bb01351ad60228a328d43182c35046ab96fa25f2350c5e308d311a4350405580aa118c60e46a188ce007a348c9d5162a2b242038b1a8ac716c42b141d783ae07540e781db1645075e34881cd03ae2bea348c9b915e1197e12682cc864311a407540e783d20c8407340478a5221b2017c047005e28b2327c18f0a7224b231dc32d0fbd180e19b85268beb0cdc41645a98b6e2d9227cc50b0a5e0ea2001c003145613e41f4442988521ad421143d780be0f5a08dc45f023504f626f89da816302c409e45a182ee114c35082e08aff0904127801e834f069c000413d880604f22b6c459125d0a562ea85cd0bb6178414a453d861a01ea071c0e312cd14ce2ef85d5187616820cac195074d115e19e8626888703fc087801e884f0cd434840558bf2) (ReplayFast.packedGroup 6 0xc6618c83528bb31c4c369871508ee17642404703812e028410e46db8be60b8c35046d796420c1c5ab46d195761a2c56f44fd84f21a7c1a8448f86ae1c141a8421b8c5a086a239cbe717c6020a064c0c916d216e45ba4465814a1c22012c1f1004a2c0221fc0cf089900de5d482fb006e2e4a1adc3bb0bf213f42558ba905f611944e9417580922374228876b08e61b5c36886d30a0a1b6c3778175114209fc11e8525127a163c2a5848f0a9a074421f835a82eb0cc40ba45f58bea0b321c7c38f0e3d034e0698566871f0e7428c85ad071e1d14019804b1502020c04c80c507fa2eda0f0c4b9130905b61bc89ec81cb05b4392831b02d2078407246338a22063431941b19342281c07681b08de3042c3528442864b2a04192881a8d7b091c43646a7873a1cb2352c2e9051219c61958c2f1695195e1f883a68bff1f2c21e87a28b531cf43de815082f305e440e459b8baa13f41d9876887370b8c1cd45318a1614c22bcc5d10b3514f619788f4896f18b445244b58a221c9a20ec50f08390e362bc838c863f17943784295863e0a5217ac45d05e911ae288865686c717743d8431d8b5a0d8a175c461145106a625a84b681c70bac4138405067206a425882eb01c6084418e40e3835212c407182eb00921fac02f838909960cdc0ecc1d9097e12e440141a985d6209c202833905d6209c3f5805f03520c5e08486fc83530bac41380e3080a1fac20480490622015430087130da600741718729175a253c0768b4b08d615f418b817903520cdc41f446b8bfe20440d48337108d0bae17584b101b20bac258867101c617f429e846b024e1ce404d453d85d612c433882e304fe184c352853d0b511a9613f872901b6138428484b1022e2d2c1c388fa85d70bac33880e3194e0cbc187879a8beb00e433f45d98bb20cc42fa45d98fea0cbc3f04135934a22f409a431186220cdc19787fa88d711ac19b832f0bb111ae2358331061e1df2235c30f0ed90c4641983310fcd0bae33882e317d60bac235800c85d7038c17187290ce209fc30980db05d603f411e8beb00aa21c41ca86010e261c4437c86db070e2b2c18880550b1616f465383371032204c5bc87788ce3093449d80f9022614ce1da8af281f31bcc16a893b049a03e429945a98bfa16a22ecc30f0edd0c5e36988c118fe2684454857d11c505e602a8801062e202a0b0c93b0cbe1bcc12682d502f230ec14a827102c20d3a092c89307ee028c09288ba8b3b16741ec453384f614cc35789e281c7102407145bb84c22b2a2d4c00d09621a9c04d453d824e21c21e1c87d09c20b32071c0e300aa14f44138405076a006c02f81830be6179424489850e0612c41ed83dd06f20f0c2ea85f917520e2411e8b9f01a914f6071853c8ae715c42ef870b0b1514f602a8985096203642b944058ed21a921e1c43b078616ec1d082c913ba2bcc35e40e3872a0154071823509622612071c39500aa2614258840517520bec121887d070e038a202c97305ca038c18d43958bc2117c22e82ea84c30e641c3887d0fde19c2071c105023223ec43e87ef0bb20ed41bb825d07a903262da85a880ab038c064805506421f7a064c53d0b5603241ca826105e61e1444b43958a7a01540648395049a18b416a86c906ae083420243958e7e0e5407e866910e11bf6097851d0df901563ef805500be032413088970f2e003410882d5101209e4162834e8f2f032413088970b5614f417987858de61fe20d8c37903611dd6085851b0385015629e80550fbd014e3f7805280ab01542d580c90eea1bcc3c2833710391e162d588548eeb1fac39fc73f0fee0cdc417473f865e0cc43f145ff907a0cdc40342618b560cbc198832d10a60bcc440824d05aa25a4139801d04c21a7c5818a6889231bcc0064311861e1dd419b878481f316c418840d9877617e41d0882c819314f4064804901c616ac07c80c901c616ac06c84908b33146c49040d9861e03643e844918bfe124407185ab061e1f2430787b88adb16ac4934491819212442b6853c8923032407185ab0bca03e418787390c5a0e543ba83bf0f2e16643e1412f84221242064c0c90e7e04bc3e9457d8afa0ed41c2846713d51f4e2d580e30fa520b627e8ba905f6094c4ad446b88d625a42958447076a0e1463d40c98e7e038c06487df8b561f4e18787d28e7f038c51a471d812a22b237ec21110f20594043896117ca186c49540e3881214f202ac731126e25a41da8a3f04d20b9c084805f042201541a780e302c9150e26a805f0dfa302c2a1804d0d4b211400c82ea8cd3139410c874700be0c622d2c1f1089111ae28b82150a561c5c4b482d505b2006c00985b3010e1c7460481c4881309545d483eb8bbe0b94173882d08d50ab6156895e81b3116426480d8877f136447d892308b60efc48e838707ed0e5628984d90c5a17cc4ff86f304fe16cc12182530fde08d206cc5f90776036427e82fa8623093416a86f3127614cc15940c989ca017c1c4805f09ca0c442fc83bb0b4a0e54064859f0bb221dc60c80390ab61a921cdc3eb0e510e2610c8747063328e40f6816a825f14f40978577073611ac5f583890ed104be29e831907760e5420480c900ab17e41dd83a1104e01542ec812f143d0c6629e85ab1326235448588ef104e017c2f2848106321f7c36a86690e7e1da41bc89748633))) (q (ReplayFast.packedGroup 6 0x1b5c0ee81e5135a1a6c14041e58772029c0f2850f13fa07c40a941e5889a079a0eec0550e4d063e089801501f2138406d80df049a09540db824304a61acc13482d905a609bc11e8bd107760edc18f80a7053a063c24a84a103ca07c429c81570ca21db42b882f302a629140ee87d485e70c7c36b8771066e120c282858b11961f520c7c01501f2138406d82d305b2044c1db80a7053a0eec5e880df049a09540db824304a61acc134818f05e6294456242f3863e0a94177c055058307743e942a58f7a1b5a0c7c01501f2138406d82d305b2044c1db80a7053a0eec12182530d6609545e8831f05920be4126823d0be612c424d818f0d4225e415288af05470b0449388570546207a160c5ab10460a8c42d42a5802a0954126831f02821cfc2e08985121a10f440b4141849a15cc2828140853b0d0c51e418f863e09bc11e818f03ba249c3e941dd8b56208c48389af113d063e258831f0306124c2b881410a0a162c39f89850fa5050638c84830c021aaa089c01501f2138406d824d04aa06dc12182530d660b4c13780ed047a17cc0ee847d07b60f741bc83a508221064157841b0282063c3418693147a07cc29d835b0f7a044a0eec01501f2090c12986b3049a0a74274862b03ba16241a988710049077600a824304a603e4359824d10e2077214fc5e70f0e180c3bb41dd802a090c12980f90d660a7427489e50bfa12c427080db01be093412a81b704de03b411e82ef0d120a941ec837914a20a0416081dd03ea16d414f42c185821cfc3af88d485830c445cf42a58876294414081dd03ea0a7e3d3829f054a1f9444687ca853f1cfc485863f0d960a7c4cd42a58bce1f94244896b0dba23a416d88f883bb02f4134826f054a11fc18985010c961c243b181dc854b1e9c541429d8962005407c824d04aa090c12986b304d203b426985a3053a0de4438823d02250a7600a82690b4609bc1ec82c9123210ec02a864084e71fcc38c4113822615b4355875f11b506061798331112d044e2ec86ab0ebe2e7c46b40f9802a09bc17c82530be6006c08e8395070e03e423e83db0766044a07cc01505a60a9400a82530036047426484dd05a60e541c385f305f209bc08983d908f212c412a824d01f2183436689330d060abc2d94113876a26b41b885fb0282178a07cc2690b46027e3c487ac802b06041668ba904fe005413980f9057200bc04f40f984e62ea417280f90f0900be30c876a802b06042f982cd1752176c2ea85df05ca044c01785e104fe0a742628273002a144429982670d3e0284052834f0a821a8c1e0401584fe060413982c1053a1ce45d485d5138a131408982cd01da00542f982cd1752176c2ea85df05ca14cc01744c5975217544e281810be60b342ed85df05ca044c017805b05ce178413f83b30b3612c41398af304ce1a7c050834f026207d4257851f098a01543a544c58bea246214ecba90baa060416685df05ca044c02d85e104fe123c33f861b12e60c041e682730b3e1e120c0c4c50e722ea408985f3059a176c2ea85df05ca00bc0c0826d138a1c2c09a84e901361e2436b40158f12026c2748b5f169e24644c2829d00291c2e5d481130be60b342ed85d50bbe0b94017818105aa016c4e2827f0b3612c43c4877c8ccf11341ea44c58226016c3338ba9059a17cc2ed85d50bbe0b94017818104fe27143858919098a243a385c70b0f13015448c470b8fbe24620c0c3b50e15044e089827a802b06043218451002a210a3c0c911113e216c19789c08e9722843a589128beb18045d987111702115c44a411397520b4c2fa81130a661ec21f6c3ed07e60fea3bec919061e26143cd832f0f1117d616987b1175217544e2877d05a62e9c06682cd02b607d413f82d507d61e042fa831f0f7e13a404d83df0876038c355896b11da20643e7887511a11efe2ea85e118411df616987b104fe2ea416a83eb0efa04d43c084e9063e055c07186ab0f7e1e7435c87ce8f030b4c3d88ba905ca0b9c29983c28efb0b4c3d88ba90bbe27c23b6c76d0efa1e0c13e87808fbf0b543e847bd948a24623d6c311130a2462333cba9059a166c264867e848f06f432441ff8226091c12c88368027004c2ef85d50bc221342578a210a7e14441f8892a828f1eb40a388a2834b0cbc3338c00828300a40ff81a504d205023c6c7bd06d51aae355878d0ff91f4e40f8903135e226a3e8c31113091f0e0f883448f7b11244e645d98bca176430047a38f4612ba1fcc43707f214e405347b1975209dc17282668f4705742524797974e11941a747858d3e1c7c133468988ca2e9c4e645c18e7e261445943fb8b82006c1fd41a796d22cbc5af8b6d15de069c56f44638d12118c00f4471860218841944109821213ea11bc7850c1a17cc11b847112662d2a3c2c2e3175a253c5a5466184f213f4404869f0c5a1c7a09bc1370cc11de61f980a68e4f245c41288a10e4e2422294c7bf0a521f1a3b7c0bd17f11dae5818357010a0a5415847278bce26ba38fc703069d1ace3b486b28e2b1464215470b84da28fa384c0590d1602cc56b455f8416029a1b5c62b06ad00e601c88f2860f157c1b541dd954e2a8c0ee8a7282a7054c18383031621054e4a48b508287050c0a946d1849a090c413813b05de0b8c28486130e5228e433a8a0116421b4432585010626038c1838b8716ad) (q (ReplayFast.packedGroup 6 0x222a089c8f9119a1e9c2a84097802a093404a800d018e025c100847d1231025e04a81010226112c098801504a6093412187550766045c06380f904aa17cc12d84a7148a144402a851f0896025c4c786a304e5025e28f85110c160fc427f85b3051e0d14324809705410a3e02a834f03ea17d212dc51104a609341218869022e1d5412a84b100aa096c4c786950d46147c139c759069d096e25880550c021c4c1f88141130a08de44c832f10a9050602a88b518fe2362089c0c7022611f448c8113012a045c00a825504861d541d98363018e03e411e8a4500aa0ecc07686010e261be43698141109a0de42c7847711a50506076814106760d3c62584371745044e06381130403134c48c4113896200541268243012a1d5408b80c701f203b412a823d00aa180438986f904021744089833b028108861e88278828301540a0411389620154300871b0b261c4c36986f9076603b411e8b0302920d3c0fa81bb022621341bc83850b1e11dc4858b091145044e02a86010e36164c1b38113085a10ec2a9890e822701540894201802a090c1298869012a1d541d980f905f20954100865308ca28dc257420180aa17cc1a8834f0c2207d40ad85e3095e15cc28f811f9766242a089c6010e261c6c2c98113061e17fa089c553061e1e543e4896f0f05031e00a8095049a003400a80950cba0ce407c824d018e144423381870afa04140da834f004a0d1416284d6820b1c341e040c7812a1ce44f280150cba0ce4089409581f2005417c824304aa094c2f98095020a047406d811f018e17ec10085810d41087639a82af0ede1092100c0950a76041408f801505f203e4129811d01b6031c04d84e904861e1409a82010e9224d2100c09b09d200541218785026a09542b686d6818f0054121862b06d60d4424784fd174e031c195411f802a094c082811d01b6025407c82f9049a047c3098797091e186c4fe858916020d3a08fc105012a2794089c09b09d203e429d80e30e922d9c2db8b76820b025407c801505f2090c1268395020a0f0c1c3811f022611f418088fb0bf6186c11b848e8227047c26e8919012a047c26e85fb08f212c4082801504860f0c1ca80f905f20934100888706ea0154449837f0226147c3ac4201846e06f602a87d0823f041400a824307860e1c04a80f904aa09344f283b5037a12c4071820102260cec2d1826b07b210ec47b811f122508063938201069e2604012894284031a8c2c48942837b0ed41c382f107b5044e1a786cd0e060a3a04ac0f9002a093404a811310e1060641187d911b6241c19b82008283180438987110df21b4c5c081410c8626842de858b11fd0506466889d1189044e00a8243020a0f0c1c384c902260ecc47d861b06ae2e9c5d18c4a812b0054129824301f20be412a824d091e186c3158113023a00dc18f809506b61e140a0864f13fa147c330805d043a0d3c19d82a500aa096a0a0c11d0036123c315861b0c321e5c330805d0c7a05040c083cf0e8906061fe8428828311343de80c8812b03e4247862b002a0954121861b02260c7c17c803704a604743088869049a17cc2588095037a27f428f849711e60884330805d043a0d3c19d81410302096e3558526830306044c389268283095418f824d02821cfc293422181f2123c31580150486186c0898253023a17cc126825505f200dc0de89fd0a3e184424b88f30ae2125406d8869074e1e5c04a84b100360c7c11e83f701c61aac240848d0c0e164c110827904ca0d14157834f07b207d41bc854d0b1a242a110c61b0c3218f41e983d1085906f64348797091e186c315811d012a12c418f86110a7e08841e684af0bf206f2110c66104f215e42314095814202543278221143217e41dd84af02be07c41a7422189620c7c13c83cd0b4606f617787ac822704141e183870aa903e600a824d01f20034089419d8f7624f43d74185830a0a72089c01501f2197439c826905b20b4c1378255049a17cc0898135033a11f404d8221037a055c0f281870892054a0c3c4670a22061c32b871c837b08240de8693028e029a0f2c53b03c90676089801501f2197439c82d905a613a44e285d3033a144412d878d014e1a8c1f983a684b708243d281f11399067600a80f90e72044c27489c50b9e093412a82d30c5604d432e82d904de17cc0ce80150e7213a44e28b9713ca09bc10487a715061f5a0dbc41706ed067622480a712ba051e1d881470b65044e00a80f90cba040416c82d304de0ecc0b9811307b60f741c2844d014610cc3a1417388961de412d4113802a03e4134865d02e6044a0c7c9071222148c3c0417397a20c543c44113802a03e432e825307660404169826f05f2095412685f30306044c0518465033a051c15681550b6625720aac61b069a07120a3c385055e0f62089c01517a209a418a82d905a609bc16485f3014e082408981430fad044e0c184b1076612741b483d9087609cc300891881f3005413482d905a609bc076824304aa093412980bd01f2138435981b701be036c089818f02aa28f414e833b068e188c0b98435077210e414082f308fa0f1421287a715061f2c14f87b9127a051a179c4e90136055c0f2c47f126905560c7811301f207944f2868902a9079600a818f022603e427080db01be093412a81b70486094c359826905b20b4c13784e90136) (ReplayFast.packedGroup 6 0x160406e85fb099e017448c805b0fad017622385b3060d016e06484c311b10136000862d007200dc137835108ca0934121804b04aa12b418f833b04a6047406f80db0036038c355872715ce155c528403780720004121804b049a21c401c82530002090c025811d01b6093431682f9006e0d441ab8bbb03c6288c1628278806f00e412980010486012c08e824d05f200dc12a82d3009a016c02e82d30c5a16941a9855b0aea033202ec01b0c5a0174106844507be159428a83a480bb055c3eb405b800212b4169821b0c5a0174106856900b50176053844507720f7202dc0d9000218b41a981570676038c02e404d8072094c00082430096095402684cf095a246425685fb023a17cc2c0805503060372026c03904a60004121804b023a013422481f100b6142c4fe405b800212b412a8096809b133c258824300960954256831f05a60934076821b0c5a0d4c10685590ac2157405389fd07720f641bc80e30d561d7c461880d119205ec447404b8a2609841ca8720807300042f98ba904fe17842ed85d50bbe0b942dd804311e6016c13d82d50be62ea42ef80010bc20b9413f85bb0baa176c02188f300b600e44e2862d05920b4c0258135009a026c19d83470892055c2b481f10ace10ec02e80e300aa06a4320409b85a618b41a9820d088a0f7a026c00104fe17cc5d485df0bc20b942dd85d50bb6010c479805b05a6013422487b10be6000413f8ba90bb6010c1f585d5138a18b457983c90a62025e071872680bb1aac3bd85290f8e1ecc2d0879c809b000413f85f31752177c2f082e50b7617542ed804311e6016c1698039043618b41a98561041a029c1ec83b90f61012e26780d90f61010e10d852b05aa005631687170a56085428b85c3089207a40f881c513ea107c2b54013899e166a000c00105f617544e282e7002a093412987690bbe176c2f08729048617cc0098135009a119401285330d3e010c39c84e90136025c13c805d00960f2c064404b80961a541b383f10ccd012e3e686c30696012c28e88050191012e3e6892b038e19241c281b6808701340008729002a0bec1298769048614cc34f8013004a04d42ea89c50bc2095438280e7018e0db41408043091e186c0d5804b0136077436b404384de02f4021814d00aa1f62063c00105f6013407387290e0a005412682530ed2090c299869f0026009409a85d5138a1784063848f0c360f0402583e90136079409f863d03461b5c02a81810fd1012e27482210095031e00a825300021ca417d876904860134232853301ce1c1434f8013004a04d42ea89c50bc209bc06384e905e60f741ed85bf0501031e17a897300f303441ec404d8002004c09a82fb0baa27141738015049a094c3b485e10e52090c026873909d2026c299807906da0ec41498097069e05241048213014e1504163837f04d604fc23f8b6b060a2c7a04bc2d305b209a413780a7027e061c0f2407989d2025c1a781490412084c1498079014a0b1c135865b07b60e144074079813613a40538079010e071c1f9837f0cd6032204bc26901f101360008013026a0bec2ea89c505ce005412682530ed217843948243012e0a34063853304ce040413780f9027e01341d883df0636034404d841d03c904061a7814912a216241f483c10136079409f863d0f12069a07cc26f07b60e1c04d8152818f00043948015049a004c17d85d5138a094c3b485e1096213a417a897305fa186c0a4835305b209bc5d3844d07b20ed404f401380020bec1738015049a094c3b485d50bc21ca412a82430b360ecc063810108ca03e408984490262088400941138baa17840f886ce82030054121824d04aa094c00082fb0e521da4173859b018e17544e284b10766177c2f0823d0202044c05080a505a604c41a78013095e07d41bc851f0f12246430087130df2163c08f411382022714264831f0962099c0af82d904de05cc08981c70c360d4c0a181f500aa063a0a1c1431231057e1d9834f04420824109884d07da029a0a1c6010e261be41d9823d04de044c0e3851d130a0fec42683790b1e08da089c3b3055a0e1442682d107b104061d98c58818f17544e283b30bbe1784063810101f228fc3c44101938a132418f83b3047a015462c82c1083a22bc15182c9069e0524330895100ba057c1e040c78baa177c06340f98e0e0b143e184ae818f271425883b318b21eb204bc2d30e3d01e61c282af07aa26b41d880790849010e13783470085025640283d8808714ec0a1847f15c22af45a480511661000600a824d012a003404b8015049a090c04a8755018e03e417c82530be600043058511030e11a408286a3069e0dac01285fb05961a52000c097026a025408b8101002a09341218755033e031c07c82f90be614ec089847d013617ec0008385168e06d434f87cd011a0b2c02181bb0f4e2d9c56e862f16b9010e29d87a7008506d61a882010c220b2a000c5f3002a090c12a809501f2031c1268117012e04d4089847d01360404000869f0f9a079404685b3048e0d5c0ab861b005a0712000c1170136067c1a781b503760a4c0008b6116b218bc56d4001813614ec3128b5d16ce2cb40008adc84031474581834f037610aa089c097012a045c00a82430eaa031c07c80ed096213a431589c506d613f41a885d30ba207d41e883cd06760ddc1f081130f4e)))) (q (q (ReplayFast.packedGroup 6 0x4ec0d58aa515560c2453f41ab84ee06cc0d58a77060629ca0d9c6e9157d06ae0cf818703562ffc54b8309152906ae33e81a713622a245078a8a80570ffc09d826904da05ac258802b154229c45438a93034e2ffa015c02b03532aac1828a7e805700ac5ff819b952e0c14537402b80562ab41828a84805700ac546830514d900ae33d8c170cfa1ab428f81a714f200ac1c085870012066a0d3c67b182e19f462380d7025605fc24281a389d614ea0cdc3830aa205fa0afc15f12fe1fc20b1c4c102c5065e05b80b31675065630c8a9c831f0034148418981821d220c3c22b0002097a0c2c4d913b5060e22388e6830328c44cf8a1482f70b5412882b882eb05e40ba8aca82f316bc2bd8249065105d62ee83a30fdd05ce2918bd91341058e3ae8bd71341058641280f711b9057e4bf8c9a82bb07d40d941518e7a05441bc83e11071056e1f08b8a82b3251c5eb80a481c318b41df40c981c203240a441578a1614bc63084f882a7054c415832f10c1054e199832d106905262868148829b186c1a940558a32015438a414988b60412009c23f0bce004a0a3c289116105161c3857e823708d408d89da82871fbc395407f8a3a01fc56a40858752021209ac2110a3a02040e282d5026a217a009c481193a004a0a0c18901f6070a09fcc0d06a5037616a80dc826b1aec4f441258482110a091c51909be0e2a08fc4470a2a0e4436c84d915961b7c2b7837317ce109201cc21906de136c02f8038823b1884571411380220912084c45d0ec9040637a86fe81fb00c409140f98bd21ada073c60b1105038e3d087ff014a229a06fc62d09a231aa01ec07d00790376108835681b724743ad88fb06ce049206cc51b08dd035610a851713e503363ee853d066a18ea064c1ef1285023616a808c818f0de450540c388d2213a060c30d017b000403d40a589762b6204fc4cd0e49026e35780c102cd01365d6804d16fd01761f8805c8133045c17f8399070e1af400f403380660ab204bc841109612cc42840958d4e0e3a042cc51119d01e647b89130966237202ec3850d51016e3a2803102b2020c2118099162501560ac8422809b0284642404b90c609d2021c011002900e63ab8a38805f174c2e88376804b030c159401584f60af413b40138bce313a000c00100260d943a382d309ca017c10c816b03da209c1c484450a85004e0008049002611ec4a9831f09221bcc1cd82e3003a017c012801500aa00e4141833b006e00ba01cc2bb046209e2017c5270037244c29288f6802b0054000895312320054000801308f61bcc248839b04fe08f402f89e5076a006c25883db06f200bc01bc85d066e2092017cb9f122d006e00a80250002004c23d86f309220e6c13f872905c60124076801d00be1b440b1802f0676237400d890d127a23c2017c28305760d3a00dc913104a05d447b4015804a0004009847b0de6209c248839b04fe142400d82e30c26065c024801d0bca17f407185fb0db600540ec80d50996247c2b940158002012400984910de611ec13f882707361ca4284801b05c6184c0cb802501c617f400e85fb0db603b430087130df21b4c2b98811002a2612012c0010026260c07e87890002260c00980fd0de6209c248839b04fe1ca4284801b05c6184c0cb802f004a2462017c3f1070a00dc39a834114ad0096000801301fa012423d86f3092200943008713028226140bc8015866e2152009c02f05aa093402180390002209c202801d002a11a402f80130212006c138869f009900be000803900be004c084804908fa00bc48c40438002209c20283b30072017c0098109002a107400e8469059a2ea42ea84a50956010c34f85a504e1010e0ad8997069e0bac16982d907f100e60008827080a017c0098109002a107400e84690036102402485330672079c17d897b10620654140861b0d460c6200ac001002611f4024840900be042400a824d012e1c9c017c055004a1f4200ac0130002209c202801d00be0b345d48533005e1a7c1388349068e005418c402f97520b340008827080a007401c82d502c200bc6248085069d00e6000805f104e10140098ba90a6611f40248409063e042417787ad1232009648784bf11b1004e0008827080a007402f84d5002611a401c824d0096107402180251302119414083c106da0d9c30d8094808700042738039049a135402584b1037a010c48c404d869e052409089510209010e0008827080a0ed4021853305f5010e0b1834f04d2168a01cc001104e101400e801308d2017c1668ba90e6200e420e816300be160c1a7861b11120db41b383f300f1004e00084d500260934021804b904e017c18b40438002004c12684e70962027c000840909ce025a009c00109aa14ec4138405003a017c5d48013007314cc34f82768027000439882cd03362ea4413840500be004c05283b115e61ec201bc385043900562ea85e1076613543d184ab0b4a2652009c16302ba0d3c0f98400800300042f980150cbe0b3417d87290486094c2ed85d50026012c3b489c50a66010c48c805503521f4200ac03904aa09341218001043617cc01b87170a56145c3aa865305a609a41378015030a188c0a389f8802b051400a4037800200e4121804b049a21c4000862d007200dc137835106ae078c1a28bef049a090c0258255095a094c08e85f3009a) (q (ReplayFast.packedGroup 6 0x15142928a55000e273c2a7843f0dde10c421786e5148229344928226800f15140fc81fb03ee001c218842f148229341af80670d69001e22680d10196031450b893f12c600fc345899f000d03562f38204814b0cc40aa80e3014a0cc406a89e5122d038e052891506620552052c0a501c613dc080833102c62362071c0a509ee0cc406a8918814b02940ba8331033e149424284570e661cdc475859312a6038a052c17502d6040419e8c270e6e164c052813882eb0cc406a88b882d70cc40b1c52513ae1ccc22b41558bce1ae206ac0d503c104e64a9879e825712ec14d40ab831a02aa089c20b10b102d63cc89e5016a1e7206dc45b046a036a015c0f10055041e1cb817481f7006408940d7806211ca06ac4b90c1d01362f0804c81a703bc19a8ca480c71b4c372806281930e4433b84471596136408f819508b62fcc5f380d28177030426e84df0fb502d6000830d015902ce22d83c10e5a321c61c40ad81821e4c4f2878e81571edc195409d811e0274055830b061e000443f40ab8f9e0c34000878a813b0274185808f13ca1f2a04ec08f0002279443d40998a6e18a2037c06f1339024e0428088811f0214256808981821f6a042c001061601ea041c23d018d01fe0f48901088e035203cc28706820a62038c7450106311402a406388a606c2030c08500f1015e000886500ae0c2c4a987aa80af2344186800110c9013e1918a1c809316c4157807f0b5100ae0fc8162804f143402481170132166406482e70315008619e8ca8801700444e54009801210cc16980b5004e084409d819f05aa0b644a9805f02e21a140e581ef0e2e0d4c103816b089a186c1e484d507fe14ec27586ed0322174c234821f07420a44005802b008200841828b3680572aa41828a7a8017002c020802b00ae18c402786be80af0c1453e404f8cde013c31886c10d1e0c1453a828514d9013e54889bb14f90106059863480571e24556400b8336002c01080d702fe060433640218f122c12005c78916510026108800b0012017c54c85b5153d0026004802b004219f4518873a8043013c02f800b0276067c16a8bff0396073c02084d500422382020c05f0082302a027c02b00120d7c02f80410016013c05187730cfa015c26a8c0a80af04ec0cf808f0a8a017c10882d50042059453f81cf00ae07f41a480ad00c206e4532406180be01041088061038a144429d406192720b5416c81bf04060f6202bc3051555013e02f840103e207bc0d4400980be0104005800915650106013821105aa0b641698439080207c40f581ef06a605ac10386190c3605541e28088801302ec02f802b001604ec0cf82d50012028c21c804103fa023c0e7854914f62ad424c8020808310e405180bb00be010401084991815010633c8439008229ec0e785d6801302ec02f8027042204ec0cf82d505b20b4c20081cb03e207ac0f781fd0e2e0d4c0b582070cf618640aa84d5182e0894043853b07fe1fb427583c507ca2a3c004817e8057002c013805f156e16d455c400b8056002c02782d5004213542518c0a804304e433a800f0df9002e015804f004e084416a82d902ca041c00580b3015602dc5a28ad3010e10041ff843916860d7c1d586b1044a0f9a005c211009e059401580270276067c02c86450c8e304c31b8021001606e420084390d1a015c4b6873b1685015e39d8ace8017002c10881c50a22145c027816b09aa14ea005c02100ae04ec02c864d0a06191404e86650422013c0b584b102ca041c01580270a3e067c16a82d9010e10041ff843900162d145928afd168211040ea80d7025605fc24584f080170b54027821102ca041c16c8087037e04ec02c864518261cec005804f13861a0c21083d8804304ec02c864b09de191c31b86450b8e304c108804f02d612c40b281070056009c28f819f05aa0b640fe8413039a018457b84010872008457a8087075e0ffc049863080c304ec02c864b09de067c20986470c6e19146098211009e059401580270372100421c8021163616d458e402180421cec5634021804201c4201873b1631015e09d80590c9613bc32386370c8a304c027821102ca00ac013819f05b20b4c053843900ae075c0dc8061082607445618b0d12da2c3a030c06103b62bf457f896d1581018659c873b166d015e108813b00b2192c2778645009e0594013819f03fa015c0dc803f00c2175c56840578276016432584ef033e07f4108899f007e009c02b8b3b0b6a2cf2015c04f004e084409d819f05aa0b6416980a3039607c40f581ef0e2e0d4c0b582070c32055404383ff0fda0f1401580590c8a192c2e384ef03fa018c59c8b370c6213540d1406380b2267c01f8057860a018c529402b832e0c1405980b715fd009e21b840103e21c5c16a82d3031e10dc20081eb03e20a6416a813b04221c5c48283530c22185c30d8b6f05b20554043841505a200ac0f7804f02d6070c07d81b3004e0dcc02b82bd0466125c2fd40578002098c176859c804f013c0f781eb03e2072c0cf800104ee097c10f8027016e0164322864b183613bc6298bff16660c1457c4027804e2c3c1818b06804f009c6298b351656069c20940278d0e306c27786450826015c0138b3e8057017c1088437080207bc16a819f07c2072c0f881eb0e2e0d4c30d8b6f05b20554043841505a2070c07680fb0056) (ReplayFast.packedGroup 6 0x18b438b852b043604fc2d2807e8077017c10884fb02ca135437e812f001e00ea02bc06b11ed01561708022809b013c33440498642024a023c05d03fd00fe0c6846b0531004e2d88515002500c619e88a0803313040798172800b00140574013800a1b12004c6eb0182032c00580090722146426f813d02220c04076844f003216b42d880c1019a221427684810b2e245c03d801318ce16140e940138026217200cc019061a00fa00cc03f027a044400c8057001617941c8810f006201541f08009019a146426f8301089e008c33b8047171500fe09e811100f6015c0058391027a043c018805507c2002408880cd0a32137c180844f004617ac5c5801900ae19dc3a440318722048c0bc800b0012015c0608726803300fc0188018807f18642d8811e8063111c28c87508033061428c81830062136400580010235002e1c883550125002602b8009001600fc08b8018807f0e4454d851905ea00fa00cc0090016006400485190722002c02b804d022a040c18e800d00b2014402440599536255c15b82cf056901361c88a9b0a32007401fc74500330204006400b877a002602b8391001613640c28009159604242d885630d4a117c03280fc8017030400c85b10b5a015c33b80230e9201643ed89170bce00dc01f84b10016276a01fc48109121824377891317c20b6c40a400b803216b402c8057072216c428c83010bc201343388011001600fc13f405980ae19dc3a480190b6216b401183910a32137c09e810f02220c04084888502be113c24684870b222e04279816f149e20ea00cc01900ae19dc06087490002221402c80ca80cb046428c887d0d4a01c202cc5190722015c01184df027a043c09183010d4a113c0af815b00a9006602b86770a76000400c839111f9006627b85190cee196400c870080af0194491404b864a019a01dc9670299008e01d8bd1007612b4000803b12a6008c04280ac804700ec23e84dd12a6008c025808508fd012e01d847d0962012c02b87c1025201ba025c04b0ce61f12028c209185100ee0608908807302ec02f835d1616039200ac0f705ee08f402f8a0b01f6005201ac039096e131c21d80e8804702143da400981920612002c051001209e400280090c2e02fc11484fc800b024401180050b722962011c0050012286a002c0090c2e0994002808907722f942af8a66800b024400485b7126228441ec8a09016e0214011805906b200141af8647141a18dc01a8955001217bc2f885f304c609ec4c6803b052e0ffc0394091812202fe004827a8123185c004835706a2078c067809104520b141338c7d0862029a048c00904f1014602f8088801317b40048092808310cc21c8c0a80130b6416a82d300be02fc30f861d0cd201040518051018600240b88439086e10a41ec809101a1030e05f805f0cd2010402882d3018503462f785f3131a0052061c66900be17bc2e485c50b9a17c42e580d10186039c1f783f3135a10bc60583d9012200ec13388aa81a329742f6878880a30ee463e404185b20b54169813b017e187c30b85cb0802072c105835316021a640f481650782030c4e8894113660104028819f01ae2592061c5ed031102fe05f8089810a17b404440bf85a60b6426a805f145e029c25488588053130401440b381e20562014c5230051026e2f4852308a608ea046c153001a057a032c0850175018e031808512a61eea031c063000221ba031c30d1231016e288818d00ee05ec31985af17122ba4128828900fa030c194404f8a1614b406f404b810a1ea201fc2ab030d00be01f85470d8d00a603181510dde1b8200cc39d0b5a0d8455f8821071a02cc02d40038006132406840038006155433b84c9131624bc00c80ff0c3611644be83ad173623944c4857f116e0ecc01784aa803309741fa83d680072e6c00183970182132423e80db0e4d000e2648b9b0cee000c00c838708b20eb441d828b0326304414486f10286026c08e400380320e1c22c83ad00060a2c11589990285000e014838708b20eb426485f1000608bc00f8443025a04040b440039736132406d8145025a03fc05f80030332290c0ef83c702cd009600f8761144d00665cd84c90cee00644ac804b004a11940464025870e132400c89590096013c08884c9070e11641d68b9b0cee110c14486a5004a186403288b713110196253853717ca188a027c459075a2e6c33b85210c42009435d829505860d141448849003d012e00c83870096013c521812d0afd013e3c889ab0992256429f84331815012e1c38124803300641e38387048211641d684bc803319dc5cd83b700ca02341c38459075a1d8400c81430886007c310812d01d6013c0124019876e19dc22c83ad070e1d841e38c55005217c400c8289065604cc24f804a811b2fb4224891b10520ac2032c3c70992044a014c6770c1618542aa8065011a00a2080c3c707a22242071c14700190346060847d019702f418587da818b0304425409588aa04aa033c519021202541ce85ad021e23ec03840458a362f5431f81f50962072437b806902d900fe197848c800f0cc435c80a507fe10f42a28485000e14ec4bd84eb007e07ec0fb804516020cf45124045886e10e45238a3b00ce01141af8136807f12142a280070a7613ac05283ff12f610f44e4820f086e10e452382271475001e05283ff087a))) (q (q (ReplayFast.packedGroup 6 0x1814007816f038a1dd45b7806911ba018400f840b081e026c1f083790ae2092a007c0c1000e008c006800b10e6003c48940118182001c011800d001621cc4898011003a038c012833b02de003e02b850700062372004c0c1001a002c306813500121f6a005c0c10016003c489400b8182000403d88250bd60cd4003830b0fb6002c0b780230a4632a419d832705d2004c0b081a1138212c41cf89451171004e060800100f617ac4128335001a13b42cb859505ba0bdc11e86c905aa18641a7815d15c5002e060800100f6209419a8007001a17ac011800b001e244c65484ed0676165416a8ae50359003e000803880170304412800100f6058407787db04460304000807b02c2209419a85eb000e003424386e301de1f6c07a80ed00460a5c3b38913172232a4626800b067623dc0fa814d0e45002e2768487091a16543718593035e32a427a854f067e02c2004c0c1000e008c00680130012244c46e802900562092003c0c1019600344728007001a002c28680930482050a005c0c1047a002c48b85e7002a02f40608825066a058434b4007801a001c1278016800f030400a8825000201ec0038913001e05bc00589170bce0cd4276859501a61f6c0088866802f030400a8825000201ec007816f0016245c2f3833509da165400688dd134e109c03481f505aa006a003c007001a00dc00b400f801a001c007801780f6096413f400f81820034007801700ea0b5c18587db042e093c00dc66315c5005e0608007001a01e431180a7147a01ec18587db05aa0482007c0c1001e18b40ab82190195003e0608015104a0034489801b0a1a237400788f700c202cc2288016801f030400d850d11ba002c48b850f11720dec48980a3000e003c00a88250bce0034230853705020f8421a863912320cd42fc807b095e0434098401b8146006c29b892c803703044898015104a003447b81050292113c46e80610166005e46f87db12ee01ea00ac0c1000e00344398511031a244c03c8077002a005c463807d01721cbc03d8051096a00f405381150fb6026446e867311ed005e003800d002e02ac1be828908d1005e0068007031a01e4387851100ee10dc4358623080e00fc1a740158a22063403b807916b608b4387846906fa10dc4358623038a0aa414c400b8016001c00682d500b62ba41288b89029625c2005c4e30019001e06080070016000403d81611142209419888dd0bd200342768597010a2ac44d187da8017030400388dd0bd222840068511002a011c006808100f60cb4243869d005e002a00ac0c1001a001c43989130a2223742f488a1117210f40498211000201ec19684870d3a002c03489ed01f20de447e891680170cb40e2816f17d1001e06088a1001a001c43980270006244c03d88f7003617ac196800b117210f44e3804509760172003c0c1001a228441280e11226001c00188f6801b030400a800101260034450885d065e01ec48b823f002e00c441285eb135e00d2018c0c1104a0b7c2f5891309da121c2cb82f702c209f402a402f8422024a00bc0490182244c000807b10ba17ac00688a1065e005c35c88f6802b003400a80590182000403d85eb10ba0034450832f005e006c0188526805f005400bc0c1001a00c4000807b0bd62174450832f0a4e069428f869117210056060800d1142000403d885d065e209401788dd02c20054060885d104a005c45c806d005e2374049800d1142000403d89a702ee00d60268022802f024c00b80c1000201ec017816111ba209400688a110ba0cbc00ac015122500be0608093104a000403d85eb001a228442e803b117201b401a8913000e00bc47b83e100be224c027403b818220941ff88bf0096136c020400d800203040068913007301ec01bc0c106161f6c111803b06c9003605e80c10a8a00344128037007223740b0801581820b742f5885d09020c2c5e187db05ee08f411f8917002a0e4c45c40158bd61d3c1bc80148073030416e85eb007215140068037104a217422c80850fb61334276859700be03b407f810f05ee08f411f8917162e1ba445c877f08e1017e06084cd013e1d041bc874f117100e605e80c100ca23742a2800d006e209442e85eb05ba0c2c3ed8039122e08fc276859705ee03b400480bb00be22e43bf80e4807303042a2800d104a0c2c3ed82dd0bd6019446e803710ba12045e18919081a22e43a783790071019606088f70a8a003441284510966000446f807a80bb042c3ed404f8182244c011827d104901060608913014a23da01dc0930182000403d82d5009e010448b823f0076237419985eb00ba049c41280f70d2d0176272803a8083000403d82d5009e0ccc020404f81822172020c0c111ba017448c803b000201ec2f58481011e1b543348577009e05f40118269018e11d201dc0c111ba000403d891905aa023401d805d008224a4030405d818224642bb800100f60b5416c80ed01ee03cc41287db0422017412b826f04d205f437e405d8ea6282c31085ad0d0101062f584810daa2f0c3af8083181d00ee060800105aa023403d88dd1232010407680f701e6209401d87da8083030448b85eb09022f0c16a805d0962010404b823f18cd010616c89f10776252c2d385a303de024c02083e280bb030448b85eb09021b545e1875f0e9a303c0498379047e26dc0624059842a) (ReplayFast.packedGroup 4 0x3e0018005042207d405e85eb08fa12c44e289e50bee021404e80b5065a315c031400580060014315835713ca006400a802d0066010c007401580062f4400b862b12a627941a9833b002a070200cc0030c56262200bc0030c560d5c16a80030472000c315835318ba0d5a002c0030c560d4c1ab82bf095a001461b80030a3a254c315835313ca2f4419d81c3002b03b40098085033a0272009c6eb0005004643580a117bd0036004800c801f022c0a78086801b0f04011400b874e008a004c18d0045001e2888022800703040038023001222840078825000623742f489ae80070304006800b1226003c41280091142001c0118003020e23dc06a8916801703040038023001e002c412400f817a03040038023001a21cc4898009114217ac19680208017002413e88a08013030400488b9000e008c006800b10e6244c5c8800100f6003c3ed843d00322374001809511ed003e006800b01ba03040058211001222e4003800d10e62e4400080230c360504008800f02de004c46e80d900fa014a009c0c1122610f403d846d08a6264437386e503a61bbc2b8854b123227c4030400f801e0cec00580090c3608440e181c505320a9c1a7400f8182002c108861b0282004400688731226002445c843d000e008c5c8800100f60b7431385350e66)) (q (ReplayFast.packedGroup 2 0xc5e8800700c6000c0048953000e001400080130c5619544a640098006254c0098007010a1eba003c9e500050016003800504220272003c00317a227940078005042202a410a821303ea11f425889c50ba61754003888b067600245c286fa800f147c29180070019002600881a3000e002419385e10015) (ReplayFast.packedGroup 0 0x18953013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24890 : (runProg 6 (evenMask 217) (s24890,get4 s24890 0) p24890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h56 h63 h64 h69 h84 h94 h96 h100 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24890 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5008 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z781 u32 32),Z6484,(R Z781 u32 32),(R Z781 u32 32)⟩,Z1925,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z293,(R Z5403 u51 51),Z293,Z293⟩,⟨(R (R Z1046 u23 23) u53 53),Z6760,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,Z2187,Z3498⟩,⟨⟨Z472,(R (R Z5824 u53 53) u117 117),Z472,Z472⟩,⟨(R (R Z1340 u92 92) u94 94),Z7198,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2342,Z3823⟩,⟨⟨Z623,(R Z6162 u116 116),Z623,Z623⟩,(R Z1735 u36 36),(R Z2556 u117 117),Z4776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z6576,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1969,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5582 u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1101 u54 54),Z6801,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2232,Z3595⟩,⟨⟨Z490,Z5918,Z490,Z490⟩,⟨Z1485,(R Z7288 u116 116),Z1485,Z1485⟩,Z2402,Z3873⟩,⟨⟨Z653,Z6236,Z653,Z653⟩,Z1757,(R (R Z2661 u116 116) u119 119),Z4853⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5275,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z6641,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z2052 u36 36) u39 39),Z3335⟩,⟨⟨(R u71 Z362 71),(R (R Z5757 u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z6902,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2255,Z3668⟩,⟨⟨Z551,Z6018,Z551,Z551⟩,⟨(R u96 Z1581 96),Z7468,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2452 u127 127),(R Z4030 u51 51)⟩,⟨⟨(R Z699 u94 94),Z6320,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1817,(R u57 Z2947 57),Z4876⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),Z6723,(R (R (R Z940 u20 20) u23 23) u51 51),(R (R (R Z940 u20 20) u23 23) u51 51)⟩,(R u121 Z2121 121),Z3390⟩,⟨⟨(R u65 Z424 65),(R Z5791 u51 51),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7034 u116 116),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2284,Z3722⟩,⟨⟨Z583,Z6084,Z583,Z583⟩,⟨(R u1 Z1677 1),Z7701,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2498,Z4642⟩,⟨⟨(R u71 Z736 71),Z6392,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1871,(R u121 Z2963 121),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5016 u51 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z787 96),Z6506,(R u96 Z787 96),(R u96 Z787 96)⟩,(R (R Z1945 u46 46) u54 54),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R Z297 u69 69),(R (R Z5413 u53 53) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1054,Z6766,Z1054,Z1054⟩,Z2196,Z3505⟩,⟨⟨Z478,(R (R Z5833 u53 53) u117 117),Z478,Z478⟩,⟨(R u27 Z1358 27),Z7223,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2347,Z3833⟩,⟨⟨Z631,Z6184,Z631,Z631⟩,(R u100 Z1741 100),(R Z2581 u54 54),(R (R Z4780 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5204 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z6588,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1974,(R u126 Z3302 126)⟩,⟨⟨Z334,(R (R Z5721 u53 53) u117 117),Z334,Z334⟩,⟨Z1108,Z6849,Z1108,Z1108⟩,Z2238,Z3620⟩,⟨⟨(R u27 Z503 27),Z5968,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R Z1497 u94 94),(R Z7305 u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u63 Z2413 63),Z3877⟩,⟨⟨Z663,Z6252,Z663,Z663⟩,(R (R Z1787 u36 36) u39 39),(R Z2665 u119 119),Z4860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5281 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z6656,Z897,Z897⟩,(R u100 Z2069 100),Z3353⟩,⟨⟨(R u71 Z366 71),Z5766,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z6911,Z1182,Z1182⟩,(R u100 Z2270 100),Z3677⟩,⟨⟨Z555,Z6036,Z555,Z555⟩,⟨(R u96 Z1641 96),(R Z7486 u116 116),(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2472,(R Z4294 u51 51)⟩,⟨⟨(R Z704 u94 94),Z6329,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u100 Z1849 100),(R u121 Z2951 121),Z4883⟩⟩,⟨⟨⟨Z247,(R (R Z5378 u53 53) u117 117),Z247,Z247⟩,⟨(R u84 Z997 84),Z6733,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2128 121),Z3441⟩,⟨⟨(R u65 Z431 65),(R Z5797 u51 51),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z7078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2291,Z3739⟩,⟨⟨(R Z596 u92 92),Z6104,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1694 65),(R Z7728 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2503,(R (R Z4714 u53 53) u117 117)⟩,⟨⟨(R u71 Z745 71),Z6424,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1895 u39 39) u53 53),(R u62 (R u57 Z2971 57) 62),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5023,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z796 96),Z6514,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1951,(R u126 Z3195 126)⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R Z5561 u51 51),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6773,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2212 u59 59),Z3531⟩,⟨⟨Z482,(R Z5845 u51 51),Z482,Z482⟩,⟨(R u28 Z1410 28),Z7261,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u126 Z2384 126),Z3858⟩,⟨⟨Z641,Z6204,Z641,Z641⟩,(R u100 Z1749 100),(R Z2607 u116 116),(R (R Z4795 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5230 u51 51),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z6612,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2010 71),Z3319⟩,⟨⟨(R u7 Z338 7),(R (R Z5739 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),Z6858,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2242,Z3644⟩,⟨⟨(R Z540 u91 91),Z5986,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u62 Z1510 62),(R Z7395 u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2431,Z3881⟩,⟨⟨(R Z677 u46 46),Z6276,(R Z677 u46 46),(R Z677 u46 46)⟩,(R u100 Z1792 100),(R u126 Z2818 126),(R (R Z4864 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5296,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),(R Z6668 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u57 Z2086 57),Z3373⟩,⟨⟨(R u71 Z370 71),Z5772,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1210 96),Z6940,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2275,Z3707⟩,⟨⟨(R u28 Z562 28),Z6052,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7601,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R Z2479 u64 64),(R (R Z4406 u53 53) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6338,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1859 100),(R u121 Z2955 121),(R Z4889 u51 51)⟩⟩,⟨⟨⟨Z269,(R (R Z5386 u53 53) u117 117),Z269,Z269⟩,⟨(R (R u84 Z1017 84) u92 92),Z6750,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R Z2157 u46 46),Z3447⟩,⟨⟨Z453,Z5805,Z453,Z453⟩,⟨(R u28 Z1291 28),Z7173,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2316 u46 46) u61 61),Z3760⟩,⟨⟨Z602,Z6120,Z602,Z602⟩,⟨(R u65 Z1701 65),Z7827,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2507,Z4741⟩,⟨⟨(R u71 Z751 71),Z6440,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1902,(R u126 (R u121 Z2997 121) 126),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5038 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z803 96),Z6524,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1961,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5573 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z6788,Z1077,Z1077⟩,Z2222,Z3570⟩,⟨⟨Z486,(R (R (R Z5864 u51 51) u53 53) u117 117),Z486,Z486⟩,⟨Z1461,Z7273,Z1461,Z1461⟩,(R u126 Z2391 126),Z3862⟩,⟨⟨(R Z649 u69 69),Z6220,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u100 Z1753 100),(R Z2612 u116 116),(R Z4821 u51 51)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5268,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z6632,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2021 71),Z3323⟩,⟨⟨(R u7 Z342 7),(R (R Z5748 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),(R Z6872 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2248,Z3661⟩,⟨⟨(R Z545 u91 91),Z6010,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1521 u32 32),Z7455,(R Z1521 u32 32),(R Z1521 u32 32)⟩,Z2440,Z3994⟩,⟨⟨Z683,Z6300,Z683,Z683⟩,(R u100 Z1797 100),(R u56 (R u55 Z2888 55) 56),Z4870⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z5303 u51 51) u53 53) u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z907,(R Z6682 u116 116),Z907,Z907⟩,(R u121 Z2112 121),Z3382⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5779 u51 51) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6956,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R u100 Z2279 100),Z3713⟩,⟨⟨(R u28 Z566 28),Z6068,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1659,Z7656,Z1659,Z1659⟩,Z2487,(R Z4602 u51 51)⟩,⟨⟨(R u7 Z720 7),Z6356,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R u100 Z1867 100) u116 116),(R u121 Z2959 121),(R Z4896 u51 51)⟩⟩,⟨⟨⟨Z288,Z5397,Z288,Z288⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z6756,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,Z2175,Z3469⟩,⟨⟨Z461,(R Z5818 u51 51),Z461,Z461⟩,⟨Z1322,Z7189,Z1322,Z1322⟩,Z2325,Z3776⟩,⟨⟨Z615,Z6140,Z615,Z615⟩,Z1712,(R u121 Z2541 121),(R (R Z4747 u53 53) u117 117)⟩,⟨⟨Z771,Z6468,Z771,Z771⟩,(R (R Z1921 u69 69) u117 117),(R u121 Z3058 121),(R Z4974 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5012,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u32 32),(R Z6488 u116 116),(R Z783 u32 32),(R Z783 u32 32)⟩,Z1928,(R Z3118 u116 116)⟩,⟨⟨(R Z294 u69 69),(R (R Z5404 u53 53) u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1047 u23 23) u53 53),Z6761,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,Z2188,Z3500⟩,⟨⟨Z473,Z5826,Z473,Z473⟩,⟨(R u28 (R u27 Z1346 27) 28),Z7199,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,Z2344,Z3827⟩,⟨⟨Z625,Z6172,Z625,Z625⟩,(R Z1738 u36 36),Z2563,Z4777⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5049 u51 51),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z6580,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1971,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u71 Z331 71),Z5711,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1102 u54 54),Z6811,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2233,Z3596⟩,⟨⟨Z491,Z5942,Z491,Z491⟩,⟨Z1487,Z7298,Z1487,Z1487⟩,(R u63 Z2404 63),Z3874⟩,⟨⟨Z654,Z6240,Z654,Z654⟩,Z1758,(R (R Z2662 u116 116) u119 119),(R Z4854 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5277,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),Z6644,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u100 Z2057 100),Z3337⟩,⟨⟨(R u71 Z363 71),Z5759,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z6908,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2258,Z3670⟩,⟨⟨(R u28 Z552 28),Z6020,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1582 96),Z7469,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2453 u127 127),(R (R Z4034 u53 53) u117 117)⟩,⟨⟨(R Z701 u94 94),Z6322,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u100 Z1845 100),(R (R (R u57 Z2948 57) u59 59) u61 61),Z4877⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5369 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z6725,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2123 121),Z3415⟩,⟨⟨(R u65 Z427 65),(R (R Z5792 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z7038,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2285 100),Z3733⟩,⟨⟨Z585,Z6089,Z585,Z585⟩,⟨(R u1 Z1678 1),(R Z7716 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2500,(R Z4654 u51 51)⟩,⟨⟨(R u71 Z739 71),Z6404,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1876,(R u121 Z2964 121),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5017 u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z790 96),Z6508,(R u96 Z790 96),(R u96 Z790 96)⟩,(R (R Z1948 u46 46) u54 54),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z298 u69 69),Z5534,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1060,Z6767,Z1060,Z1060⟩,Z2204,Z3517⟩,⟨⟨Z479,(R (R Z5839 u53 53) u117 117),Z479,Z479⟩,⟨(R u28 (R u27 Z1397 27) 28),Z7224,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,(R u126 Z2377 126),Z3835⟩,⟨⟨Z632,Z6188,Z632,Z632⟩,Z1743,(R Z2582 u54 54),Z4792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z6592,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1975,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5728 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,Z6851,Z1109,Z1109⟩,Z2239,Z3632⟩,⟨⟨Z515,Z5972,Z515,Z515⟩,⟨(R Z1498 u94 94),Z7327,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u63 Z2417 63),Z3878⟩,⟨⟨(R Z674 u46 46),Z6260,(R Z674 u46 46),(R Z674 u46 46)⟩,(R (R (R Z1788 u36 36) u39 39) u51 51),(R u56 Z2677 56),Z4861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5283,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z6660,Z899,Z899⟩,(R u100 Z2074 100),Z3355⟩,⟨⟨(R u71 Z367 71),Z5768,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1198 56),Z6912,(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2271,Z3689⟩,⟨⟨(R u28 Z556 28),Z6040,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1642 96),Z7541,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4297 u53 53) u117 117)⟩,⟨⟨Z705,Z6332,Z705,Z705⟩,(R u100 Z1851 100),(R u121 Z2952 121),(R Z4884 u51 51)⟩⟩,⟨⟨⟨Z263,Z5382,Z263,Z263⟩,⟨(R u84 Z999 84),Z6744,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2131,Z3443⟩,⟨⟨Z436,(R (R Z5798 u53 53) u117 117),Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z7080 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2295,Z3756⟩,⟨⟨(R Z597 u92 92),Z6108,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1695 65),Z7791,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2504,(R (R Z4715 u53 53) u117 117)⟩,⟨⟨(R u71 Z746 71),Z6428,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1897 u39 39) u53 53),(R u62 (R u57 Z2972 57) 62),Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5025 u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z798 96),Z6516,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1954,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z5562 u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6779,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2217,Z3545⟩,⟨⟨Z483,(R (R Z5848 u53 53) u117 117),Z483,Z483⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z7262,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,(R u126 Z2386 126),Z3859⟩,⟨⟨Z644,Z6208,Z644,Z644⟩,(R u100 Z1750 100),(R Z2608 u116 116),Z4797⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5231 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z6616,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2012 71),Z3320⟩,⟨⟨(R u7 Z339 7),Z5741,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),Z6864,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2243,Z3645⟩,⟨⟨Z541,Z5988,Z541,Z541⟩,⟨(R u62 Z1518 62),Z7414,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2432,Z3882⟩,⟨⟨(R Z678 u46 46),Z6282,(R Z678 u46 46),(R Z678 u46 46)⟩,(R u100 Z1793 100),(R (R Z2821 u117 117) u120 120),Z4866⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5298 u51 51),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z904 84),Z6676,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u57 Z2089 57),Z3375⟩,⟨⟨Z387,(R Z5774 u51 51),Z387,Z387⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6941,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,(R u100 Z2276 100),Z3708⟩,⟨⟨(R u28 Z563 28),Z6056,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z7602,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R (R Z2480 u46 46) u64 64),(R Z4570 u51 51)⟩,⟨⟨(R u7 Z714 7),Z6340,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1862 100),(R u121 Z2956 121),(R (R Z4890 u53 53) u117 117)⟩⟩,⟨⟨⟨Z270,Z5390,Z270,Z270⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z6751,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R Z2159 u46 46),Z3452⟩,⟨⟨Z456,(R (R (R Z5807 u51 51) u53 53) u117 117),Z456,Z456⟩,⟨(R u28 Z1300 28),Z7179,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R Z2318 u46 46) u61 61),Z3762⟩,⟨⟨Z605,Z6124,Z605,Z605⟩,⟨(R u65 Z1703 65),Z7837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2515 57),Z4744⟩,⟨⟨Z754,(R Z6444 u116 116),Z754,Z754⟩,Z1908,(R u126 (R u121 Z2998 121) 126),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5042 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z804 96),(R Z6526 u116 116),(R u96 Z804 96),(R u96 Z804 96)⟩,Z1962,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z327 71),Z5575,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z6789,Z1079,Z1079⟩,Z2223,Z3585⟩,⟨⟨Z487,Z5878,Z487,Z487⟩,⟨Z1464,Z7278,Z1464,Z1464⟩,(R u126 Z2393 126),Z3863⟩,⟨⟨(R Z650 u69 69),Z6221,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u100 Z1754 100),Z2655,(R (R Z4822 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5270,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,Z6633,Z859,Z859⟩,Z2030,Z3325⟩,⟨⟨(R u7 Z343 7),Z5754,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R Z6879 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2249,Z3663⟩,⟨⟨Z546,Z6012,Z546,Z546⟩,⟨Z1553,Z7456,Z1553,Z1553⟩,(R Z2448 u127 127),Z4014⟩,⟨⟨Z689,Z6304,Z689,Z689⟩,(R u100 Z1799 100),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z4871 u51 51)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5305 u51 51),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z909,Z6692,Z909,Z909⟩,(R u121 Z2115 121),Z3384⟩,⟨⟨(R u65 Z418 65),(R Z5781 u51 51),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z7005,Z1235,Z1235⟩,Z2281,Z3716⟩,⟨⟨Z573,Z6072,Z573,Z573⟩,⟨(R u1 Z1663 1),Z7679,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2489,(R Z4630 u51 51)⟩,⟨⟨(R u7 Z722 7),Z6368,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R u100 Z1868 100) u116 116),(R u121 Z2960 121),(R (R Z4899 u53 53) u117 117)⟩⟩,⟨⟨⟨Z289,(R Z5398 u51 51),Z289,Z289⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z6757,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,Z2183,Z3470⟩,⟨⟨Z467,(R (R Z5819 u53 53) u117 117),Z467,Z467⟩,⟨(R (R Z1336 u92 92) u94 94),Z7193,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2332,Z3778⟩,⟨⟨Z618,Z6144,Z618,Z618⟩,Z1729,(R u121 Z2542 121),Z4749⟩,⟨⟨Z773,Z6472,Z773,Z773⟩,(R (R Z1922 u69 69) u117 117),(R (R Z3069 u91 91) u127 127),(R (R Z4975 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5014,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z784 u32 32),Z6500,(R Z784 u32 32),(R Z784 u32 32)⟩,Z1931,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R Z295 u69 69),Z5406,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1049 u23 23) u53 53),(R Z6762 u116 116),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,Z2189,Z3501⟩,⟨⟨Z476,(R (R (R Z5828 u51 51) u53 53) u117 117),Z476,Z476⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z7200 u116 116),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,Z2345,Z3829⟩,⟨⟨Z628,Z6176,Z628,Z628⟩,(R u100 Z1739 100),Z2564,Z4778⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5052 u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z828 1),Z6581,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1972,(R u63 (R u55 Z3231 55) 63)⟩,⟨⟨(R u71 Z332 71),(R (R Z5713 u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z6813,Z1103,Z1103⟩,Z2236,Z3603⟩,⟨⟨Z492,Z5956,Z492,Z492⟩,⟨(R Z1495 u94 94),Z7301,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u63 Z2407 63),Z3875⟩,⟨⟨Z655,Z6244,Z655,Z655⟩,Z1763,(R Z2663 u116 116),(R (R Z4855 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5278,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),(R Z6648 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u100 Z2061 100),Z3351⟩,⟨⟨(R u71 Z364 71),(R Z5763 u51 51),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z6909,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2261,Z3672⟩,⟨⟨Z553,(R Z6024 u116 116),Z553,Z553⟩,⟨(R (R Z1605 u91 91) u127 127),Z7474,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2454,(R (R Z4238 u53 53) u117 117)⟩,⟨⟨(R Z702 u94 94),Z6324,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u100 Z1846 100),(R u121 Z2949 121),(R (R Z4879 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5375,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),Z6726,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u121 Z2125 121),Z3422⟩,⟨⟨(R u65 Z428 65),Z5794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z7049,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u100 Z2286 100),Z3735⟩,⟨⟨(R Z593 u92 92),Z6090,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1689 65),Z7723,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2501,(R (R (R Z4694 u51 51) u53 53) u117 117)⟩,⟨⟨(R u71 Z740 71),Z6408,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1893 u39 39),(R u62 (R u57 Z2966 57) 62),(R Z4932 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5019,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z794 96),Z6510,(R u96 Z794 96),(R u96 Z794 96)⟩,(R (R Z1949 u46 46) u54 54),(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z303 7),(R (R Z5538 u53 53) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1070 u69 69),Z6770,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2207,Z3519⟩,⟨⟨Z480,Z5841,Z480,Z480⟩,⟨(R u28 (R u27 Z1398 27) 28),Z7259,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,(R u126 Z2380 126),Z3837⟩,⟨⟨Z635,Z6192,Z635,Z635⟩,Z1744,(R Z2585 u54 54),Z4793⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5225,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z6596 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1976,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5734 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z6854 u116 116),Z1114,Z1114⟩,Z2240,Z3635⟩,⟨⟨Z523,Z5980,Z523,Z523⟩,⟨(R u62 Z1507 62),Z7392,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2428,Z3879⟩,⟨⟨(R Z675 u46 46),Z6268,(R Z675 u46 46),(R Z675 u46 46)⟩,(R (R (R Z1790 u36 36) u39 39) u51 51),(R u126 Z2815 126),Z4862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5288 u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),Z6661,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2080 u120 120),Z3359⟩,⟨⟨(R u71 Z368 71),(R Z5769 u51 51),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z6928,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,Z2272,Z3690⟩,⟨⟨(R u28 Z558 28),Z6044,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1652 96),Z7558,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4298 u53 53) u117 117)⟩,⟨⟨(R u7 Z707 7),Z6336,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1853 100),(R u121 Z2953 121),(R (R Z4885 u53 53) u117 117)⟩⟩,⟨⟨⟨Z267,Z5383,Z267,Z267⟩,⟨(R u84 Z1002 84),Z6748,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2136,Z3445⟩,⟨⟨Z440,Z5800,Z440,Z440⟩,⟨(R Z1282 u91 91),Z7167,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2310,Z3758⟩,⟨⟨(R Z598 u92 92),Z6112,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1698 65),(R Z7792 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2505,Z4734⟩,⟨⟨(R u71 Z748 71),Z6432,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1898,(R u126 (R u121 Z2992 121) 126),(R Z4947 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5027,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z800 96),Z6520,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1957,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z5568 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6780,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2220,Z3546⟩,⟨⟨Z484,(R (R (R Z5853 u51 51) u53 53) u117 117),Z484,Z484⟩,⟨Z1447,Z7266,Z1447,Z1447⟩,(R u126 Z2388 126),Z3860⟩,⟨⟨(R Z646 u69 69),Z6212,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u100 Z1751 100),(R Z2610 u116 116),Z4819⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5233,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z6620,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2016 71),Z3321⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5743 u51 51) u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),Z6865,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2245,Z3649⟩,⟨⟨(R Z543 u91 91),Z5996,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u62 Z1519 62),Z7418,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2434,Z3883⟩,⟨⟨Z679,Z6284,Z679,Z679⟩,(R u100 Z1794 100),(R u56 (R u55 Z2884 55) 56),Z4868⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5299 u53 53) u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z905 84),Z6677,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u57 Z2095 57),Z3376⟩,⟨⟨(R u1 Z392 1),(R (R Z5775 u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6942,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R u100 Z2277 100),Z3710⟩,⟨⟨Z564,Z6058,Z564,Z564⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7627,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,Z2484,(R (R Z4574 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z6344 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R u100 Z1865 100) u116 116),(R u121 Z2957 121),Z4892⟩⟩,⟨⟨⟨Z285,(R (R Z5393 u53 53) u117 117),Z285,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),Z6752,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2161 u46 46),Z3456⟩,⟨⟨Z457,(R Z5809 u51 51),Z457,Z457⟩,⟨(R u28 Z1302 28),Z7181,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2319 u46 46) u61 61),Z3763⟩,⟨⟨Z606,Z6128,Z606,Z606⟩,⟨(R u65 Z1704 65),(R Z7844 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2516 57),Z4745⟩,⟨⟨Z758,Z6452,Z758,Z758⟩,(R Z1919 u69 69),(R u121 Z3046 121),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5043 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z806,(R Z6528 u116 116),Z806,Z806⟩,Z1963,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5577 u51 51) u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1081,Z6790,Z1081,Z1081⟩,Z2225,Z3589⟩,⟨⟨Z488,Z5886,Z488,Z488⟩,⟨(R Z1470 u61 61),(R Z7281 u116 116),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2394 126),Z3866⟩,⟨⟨(R Z651 u69 69),Z6224,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1755,Z2659,Z4824⟩⟩,⟨⟨⟨Z87,Z5271,Z87,Z87⟩,⟨Z864,Z6636,Z864,Z864⟩,(R u56 Z2044 56),Z3326⟩,⟨⟨(R u7 Z344 7),Z5755,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z6881 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2252,Z3665⟩,⟨⟨Z548,Z6016,Z548,Z548⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z7459 u116 116),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,(R Z2450 u127 127),Z4018⟩,⟨⟨Z691,Z6308,Z691,Z691⟩,Z1805,(R u57 Z2945 57),(R (R Z4872 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5308 u53 53) u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z910,(R Z6702 u116 116),Z910,Z910⟩,(R u121 Z2117 121),Z3385⟩,⟨⟨(R u65 Z421 65),(R (R Z5784 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7031,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u100 Z2282 100),Z3718⟩,⟨⟨Z576,Z6076,Z576,Z576⟩,⟨(R u1 Z1666 1),Z7682,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2493,(R (R Z4633 u53 53) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6376,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R u100 Z1869 100) u116 116),(R u121 Z2961 121),Z4921⟩⟩,⟨⟨⟨Z290,(R (R Z5399 u53 53) u117 117),Z290,Z290⟩,⟨Z1023,Z6758,Z1023,Z1023⟩,Z2185,Z3471⟩,⟨⟨Z469,Z5821,Z469,Z469⟩,⟨(R (R Z1337 u92 92) u94 94),Z7196,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2334,Z3780⟩,⟨⟨Z620,Z6148,Z620,Z620⟩,Z1732,(R u121 Z2547 121),Z4770⟩,⟨⟨(R Z779 u32 32),Z6476,(R Z779 u32 32),(R Z779 u32 32)⟩,(R (R Z1923 u69 69) u117 117),Z3071,Z4977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5015,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z785,Z6504,Z785,Z785⟩,Z1937,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z5408 u51 51) u53 53) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1051,Z6765,Z1051,Z1051⟩,Z2194,Z3503⟩,⟨⟨Z477,(R Z5830 u51 51),Z477,Z477⟩,⟨(R u28 (R u27 Z1349 27) 28),Z7222,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,Z2346,Z3830⟩,⟨⟨Z629,Z6180,Z629,Z629⟩,(R u100 Z1740 100),Z2576,(R Z4779 u51 51)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5194,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z830 1),Z6584,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1973,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5719,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1105,Z6815,Z1105,Z1105⟩,Z2237,Z3613⟩,⟨⟨Z493,Z5964,Z493,Z493⟩,⟨(R Z1496 u94 94),Z7303,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 Z2411 63),Z3876⟩,⟨⟨Z657,Z6248,Z657,Z657⟩,Z1765,(R (R Z2664 u116 116) u119 119),Z4859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5279,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z6653,Z895,Z895⟩,(R u100 Z2067 100),Z3352⟩,⟨⟨(R u71 Z365 71),(R (R Z5764 u53 53) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1177 u119 119),Z6910,(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z2269,Z3675⟩,⟨⟨(R u28 Z554 28),Z6032,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1640 96),(R Z7477 u116 116),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2463,Z4286⟩,⟨⟨(R Z703 u94 94),Z6328,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u100 Z1848 100),(R u121 Z2950 121),Z4881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5377 u51 51),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z969 u91 91),Z6731,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 Z2126 121),Z3425⟩,⟨⟨(R u65 Z430 65),Z5796,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z7064,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2288 100),Z3737⟩,⟨⟨Z594,Z6092,Z594,Z594⟩,⟨(R u65 Z1692 65),Z7727,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2502,(R (R Z4713 u53 53) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6416,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1894 u39 39) u53 53),(R u62 (R u57 Z2970 57) 62),(R (R Z4933 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5022,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z6512,Z795,Z795⟩,(R (R Z1950 u46 46) u54 54),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z304 7),Z5549,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6772,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z2210 u59 59),Z3524⟩,⟨⟨Z481,(R (R (R Z5843 u51 51) u53 53) u117 117),Z481,Z481⟩,⟨(R u28 (R u27 Z1404 27) 28),Z7260,(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,(R u126 Z2382 126),Z3854⟩,⟨⟨Z638,Z6200,Z638,Z638⟩,Z1746,(R Z2586 u54 54),(R Z4794 u51 51)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5229,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z6604,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2007 71),Z3318⟩,⟨⟨(R u7 Z337 7),(R Z5738 u51 51),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,Z6857,Z1118,Z1118⟩,Z2241,Z3642⟩,⟨⟨Z526,Z5984,Z526,Z526⟩,⟨(R u62 Z1509 62),(R Z7393 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2429,Z3880⟩,⟨⟨(R Z676 u46 46),Z6272,(R Z676 u46 46),(R Z676 u46 46)⟩,(R (R Z1791 u39 39) u51 51),(R u126 Z2816 126),(R Z4863 u51 51)⟩⟩,⟨⟨⟨Z141,(R (R Z5294 u53 53) u117 117),Z141,Z141⟩,⟨(R u84 Z902 84),Z6664,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2083,Z3372⟩,⟨⟨(R u71 Z369 71),(R (R Z5770 u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),Z6939,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u100 Z2273 100),Z3696⟩,⟨⟨(R u28 Z560 28),Z6048,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z7562 u116 116),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4299 u53 53) u117 117)⟩,⟨⟨(R u7 Z710 7),Z6337,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1857 100),(R u121 Z2954 121),Z4887⟩⟩,⟨⟨⟨Z268,(R Z5385 u51 51),Z268,Z268⟩,⟨(R u84 Z1008 84),Z6749,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2145,Z3446⟩,⟨⟨Z452,(R (R Z5803 u53 53) u117 117),Z452,Z452⟩,⟨Z1288,(R Z7168 u116 116),Z1288,Z1288⟩,Z2313,Z3759⟩,⟨⟨Z599,Z6116,Z599,Z599⟩,⟨(R u65 Z1700 65),Z7809,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2506,Z4737⟩,⟨⟨(R u71 Z749 71),Z6436,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1899,(R u126 (R u121 Z2996 121) 126),(R (R Z4948 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5032 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z801 96),Z6521,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1960,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z321 71),(R Z5572 u51 51),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,Z6784,Z1076,Z1076⟩,Z2221,Z3566⟩,⟨⟨Z485,(R (R Z5858 u53 53) u117 117),Z485,Z485⟩,⟨Z1455,Z7267,Z1455,Z1455⟩,(R u126 Z2390 126),Z3861⟩,⟨⟨(R Z647 u69 69),Z6216,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u100 Z1752 100),Z2611,Z4820⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5264 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R Z6624 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2018 71),Z3322⟩,⟨⟨(R u7 Z341 7),(R Z5745 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),Z6869,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2246,Z3651⟩,⟨⟨(R Z544 u91 91),Z6008,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u62 Z1520 62),Z7454,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2438,Z3885⟩,⟨⟨Z680,Z6296,Z680,Z680⟩,(R u100 Z1796 100),(R u56 (R u55 Z2885 55) 56),Z4869⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5301,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z6680,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u57 Z2102 57),Z3378⟩,⟨⟨(R u1 Z398 1),Z5777,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),Z6943,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2278,Z3712⟩,⟨⟨(R u28 Z565 28),Z6060,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z7628 u116 116),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,Z2485,Z4590⟩,⟨⟨(R u7 Z719 7),Z6352,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1866 100),(R u121 Z2958 121),(R (R (R Z4894 u51 51) u53 53) u117 117)⟩⟩,⟨⟨⟨Z287,Z5395,Z287,Z287⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z6755,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,(R Z2162 u46 46),Z3458⟩,⟨⟨Z459,(R (R Z5812 u53 53) u117 117),Z459,Z459⟩,⟨Z1313,Z7182,Z1313,Z1313⟩,(R (R Z2320 u46 46) u61 61),Z3775⟩,⟨⟨Z609,Z6136,Z609,Z609⟩,⟨Z1706,(R Z7849 u116 116),Z1706,Z1706⟩,(R u121 Z2535 121),(R Z4746 u51 51)⟩,⟨⟨Z762,Z6460,Z762,Z762⟩,(R (R Z1920 u69 69) u117 117),(R u121 Z3047 121),Z4973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z6572,Z811,Z811⟩,Z1966,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z329 71),(R Z5579 u51 51),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z6791 u116 116),Z1082,Z1082⟩,Z2226,Z3591⟩,⟨⟨Z489,Z5898,Z489,Z489⟩,⟨Z1484,Z7287,Z1484,Z1484⟩,Z2401,Z3868⟩,⟨⟨Z652,(R Z6228 u116 116),Z652,Z652⟩,Z1756,(R (R Z2660 u116 116) u119 119),Z4849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5273 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z6640,Z882,Z882⟩,(R u56 Z2050 56),Z3328⟩,⟨⟨(R u71 Z361 71),(R Z5756 u51 51),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z6897,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2254,Z3666⟩,⟨⟨(R u28 Z549 28),Z6017,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z7463,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,(R Z2451 u127 127),Z4022⟩,⟨⟨Z696,Z6316,Z696,Z696⟩,Z1808,(R u57 Z2946 57),Z4874⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z5336 u53 53) u117 117),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z915,(R Z6704 u116 116),Z915,Z915⟩,(R u121 Z2119 121),Z3388⟩,⟨⟨(R u65 Z422 65),Z5790,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z7032 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2283 100),Z3719⟩,⟨⟨Z577,Z6080,Z577,Z577⟩,⟨(R u1 Z1672 1),(R Z7683 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2495,(R (R Z4634 u53 53) u117 117)⟩,⟨⟨(R u71 Z733 71),Z6380,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R u100 Z1870 100) u116 116),(R u121 Z2962 121),Z4923⟩⟩,⟨⟨⟨Z291,Z5401,Z291,Z291⟩,⟨(R Z1044 u23 23),Z6759,(R Z1044 u23 23),(R Z1044 u23 23)⟩,Z2186,Z3472⟩,⟨⟨Z470,(R Z5823 u51 51),Z470,Z470⟩,⟨(R Z1339 u94 94),Z7197,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2336,Z3782⟩,⟨⟨Z621,Z6160,Z621,Z621⟩,(R Z1734 u36 36),(R u121 Z2548 121),Z4774⟩,⟨⟨Z780,Z6480,Z780,Z780⟩,Z1924,(R u28 Z3091 28),Z5006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24890 ok24890)
