import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2031755) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 14227947604) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 7674584199774221926408) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449862207) (lf 7969903274725300846660) (lf 7449862207) (lf 7449862207))) (node (node (lf 352267) (lf 136352864206888) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1130494775330652172) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7453232280287582666764) (lf 52232641372183) (lf 52232641372183)) (lf 3178801)) (node (node (lf 1728659) (lf 12080332852) (lf 1728659) (lf 1728659)) (node (lf 4228341815) (lf 1130507971080994852) (lf 4228341815) (lf 4228341815)) (node (lf 123709890961617) (lf 84666153697306) (lf 123709890961617) (lf 123709890961617)) (lf 3539301)) (node (node (lf 4228128799) (lf 15033122874) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 1130517868833275972) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 891803990382542886) (lf 15906676909) (lf 15906676909)) (lf 12214919222))) (node (node (node (lf 1204359) (lf 85769020981276) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 125359358771290) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 7231889363602151653384) (lf 7449731147) (lf 7449731147)) (lf 3326217)) (node (node (lf 112711552835717) (lf 737320) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 1130494776001740822) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076770979996205891734) (lf 738672804677025814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473723)) (node (node (lf 116560313417860) (lf 900825490804768822) (lf 116560313417860) (lf 116560313417860)) (node (lf 4765294659) (lf 1103500667102363686) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 107756703383584) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 1335331) (lf 14228652116) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 1130525566220091472) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040902830) (lf 999892582073303082) (lf 16040902830) (lf 16040902830)) (lf 954873081225707592))) (node (node (node (lf 4630814725) (lf 105564659351592) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 2031840) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329734800) (lf 7305766411889671651336) (lf 123159329734800) (lf 123159329734800)) (lf 3522841)) (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (node (lf 169328549208100) (lf 1130496975293464602) (lf 169328549208100) (lf 169328549208100)) (node (lf 136903762026697) (lf 747680005273993238) (lf 136903762026697) (lf 136903762026697)) (lf 3342663)) (node (node (lf 5973155863) (lf 918834386655871030) (lf 5973155863) (lf 5973155863)) (node (lf 55531042054213) (lf 1130507971886301232) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 1071975465952673824) (lf 56631493189671) (lf 56631493189671)) (lf 98965106622504)) (node (node (lf 29140078370853) (lf 112163608428616) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013001) (lf 5682272789415183171592) (lf 119311039013001) (lf 119311039013001)) (node (lf 2056371) (lf 972881979022753848) (lf 2056371) (lf 2056371)) (lf 112159515033676))) (node (node (node (lf 1122439) (lf 6040272936) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1130500272620437512) (lf 3288719399) (lf 3288719399)) (node (lf 186922882998340) (lf 8191291192222633558024) (lf 186922882998340) (lf 186922882998340)) (lf 3326245)) (node (node (lf 3288604689) (lf 819754094268170292) (lf 3288604689) (lf 3288604689)) (node (lf 855784546461073558) (lf 16844783648) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 1071939182068695062) (lf 14832803997) (lf 14832803997)) (lf 3539285)) (node (node (lf 85232590957989897410068490) (lf 112163071557690) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 134703730999352) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 999889283538419748) (lf 16711999717) (lf 16711999717)) (lf 105564659351559)) (node (node (lf 1026919682161262724) (lf 116561923440716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13691871370) (lf 747672307484590088) (lf 13691871370) (lf 13691871370)) (node (lf 16712130743) (lf 972891874627551288) (lf 16712130743) (lf 16712130743)) (lf 1835143)))) (node (node (node (node (lf 286731) (lf 774704901707366428) (lf 286731) (lf 286731)) (node (lf 31338833174537) (lf 14362034262) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 6272640657369000624136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3219847) (lf 7969930297422576746566) (lf 3219847) (lf 3219847))) (node (node (lf 1400971) (lf 1026932871938015272) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 134699570102284) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 882782497342423052) (lf 119311441748119) (lf 119311441748119)) (lf 3375413)) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (node (lf 864796144030826654) (lf 1130525563267301412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958062288) (lf 882790193923817498) (lf 123709958062288) (lf 123709958062288)) (lf 3359083)) (node (node (lf 6375596059) (lf 1835066) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575462789254) (lf 1130534361507938372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449960551) (lf 999890383050047526) (lf 7449960551) (lf 7449960551)) (lf 9060433978))) (node (node (node (lf 1335435) (lf 105563586117660) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 16644833370) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 7453277314084833198088) (lf 1712209) (lf 1712209)) (lf 3293453)) (node (node (lf 7527046280383705464964) (lf 16644833320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 137998776074262) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603593) (lf 882787994900365334) (lf 48934106603593) (lf 48934106603593)) (lf 3309887)) (node (node (lf 118209782145171) (lf 123158188703798) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 1130500274902138922) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 122052099375136) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3383707)) (node (node (lf 3422871587) (lf 15033958490) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 1130534363252768862) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666396739890462770) (lf 882802288551723056) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123158724673543))) (node (node (node (lf 13221568645) (lf 94565113888808) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 16644882534) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 7453367386077380771848) (lf 6107603027) (lf 6107603027)) (lf 3277083)) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (node (lf 34638441930791) (lf 1130511268944838682) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018962530504) (lf 6494019608349008805910) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3375437)) (node (node (lf 5973155849) (lf 116560447045686) (lf 5973155849) (lf 5973155849)) (node (lf 97926681115941660810297348) (lf 1130512369932877872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911075) (lf 7453232293481722200100) (lf 16040911075) (lf 16040911075)) (lf 112159514787880)) (node (node (lf 88255274378863047984037892) (lf 1008923977697640520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 675614714654539784) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 909834881834975288) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14227767307))) (node (node (node (lf 1122313) (lf 116561118134312) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1130511267736879112) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 6051207673089068548108) (lf 121510599237829) (lf 121510599237829)) (lf 3309863)) (node (node (lf 11879456909) (lf 123158188687412) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220062870) (lf 138002265882656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087639) (lf 7453367393773962166294) (lf 6376087639) (lf 6376087639)) (lf 3440987)) (node (node (lf 86871821664394) (lf 15033958458) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670170696942895236) (lf 134704670638136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354878750920) (lf 8781541981979301953572) (lf 136354878750920) (lf 136354878750920)) (lf 819754097288069172)) (node (node (lf 88858040197222780681601030) (lf 126457528238156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 891787497707929608) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130777) (lf 1071975465952673848) (lf 16712130777) (lf 16712130777)) (lf 16644833419)))) (node (node (node (node (lf 548899) (lf 7527091322972686172188) (lf 548899) (lf 548899)) (node (lf 31339370061833) (lf 15034138710) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854107422429315212) (lf 7305658325498614562824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293443)) (node (node (lf 42334217805837) (lf 116554273030184) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 1130512367516958732) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441649815) (lf 972854491232010252) (lf 119311441649815) (lf 119311441649815)) (lf 3506485)) (node (node (lf 12147990661) (lf 16644472884) (lf 12147990661) (lf 12147990661)) (node (lf 864796144030826654) (lf 1130500274633703462) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 747687700647411744) (lf 7181475939) (lf 7181475939)) (lf 3539307)) (node (node (lf 10671579287) (lf 868410) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 1130522267014070342) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960495) (lf 7674728331454972461094) (lf 7449960495) (lf 7449960495)) (lf 1138746))) (node (node (node (lf 1597603) (lf 918820091930968092) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 868442) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 882780298319167496) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3244303)) (node (node (lf 253969) (lf 868392) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 1130514567211335702) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 1071939182068498454) (lf 123709622509781) (lf 123709622509781)) (lf 3195205)) (node (node (lf 963870385950048390) (lf 12886392886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161600707) (lf 1130512369530224682) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 936856480001851424) (lf 15369789637) (lf 15369789637)) (lf 105563585478663)) (node (node (lf 12013838499) (lf 1835200) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 6124949611188743929864) (lf 14564270279) (lf 14564270279)) (node (lf 2007251) (lf 972874282441310256) (lf 2007251) (lf 2007251)) (lf 13422878792))) (node (node (node (lf 1351813) (lf 98962086723624) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 1130488177992351752) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 8781532959386884407304) (lf 14295916739) (lf 14295916739)) (lf 3440925)) (node (node (lf 1187857) (lf 1035922479141044268) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1130522264061280282) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 7010555464011580047382) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244369)) (node (node (lf 32437539397651) (lf 100062672404534) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747289283) (lf 1103500667773452336) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 792723698129174564) (lf 16040911047) (lf 16040911047)) (lf 15032713227)) (node (node (lf 125906229436579) (lf 109958277054536) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 7674521149379438624776) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007221) (lf 1071964470836232248) (lf 2007221) (lf 2007221)) (lf 123159664312331))) (node (node (node (lf 79791760605864921497911300) (lf 12885770280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 1103500665089097736) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 7231799293808627335180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195179)) (node (node (lf 14027202705) (lf 109963242962996) (lf 14027202705) (lf 14027202705)) (node (lf 3825655849) (lf 138004682096672) (lf 3825655849) (lf 3825655849)) (node (lf 123710025162911) (lf 7674737329858134196246) (lf 123710025162911) (lf 123710025162911)) (lf 3162463)) (node (node (lf 156132597514252) (lf 1572922) (lf 156132597514252) (lf 156132597514252)) (node (lf 56630687899719) (lf 1130511271360757822) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644882632) (lf 6494019617145101828134) (lf 16644882632) (lf 16644882632)) (lf 12080021515)) (node (node (lf 88859811120685952352403462) (lf 1117010369559838804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 1071931485487104008) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007277) (lf 7969876249829001691198) (lf 2007277) (lf 2007277)) (lf 126453166194790)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (node (lf 58826892337187) (lf 126458199326806) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 8191102041038283653128) (lf 6376005711) (lf 6376005711)) (lf 3211529)) (node (node (lf 81000834017453136398098442) (lf 123159664312360) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 1130534357749841932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 8191264172823892541452) (lf 122609976533143) (lf 122609976533143)) (lf 3424567)) (node (node (lf 98966516678788) (lf 100061598400566) (lf 98966516678788) (lf 98966516678788)) (node (lf 12953567408) (lf 1130511269750145062) (lf 12953567408) (lf 12953567408)) (node (lf 15369789603) (lf 891803990382395424) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 14966579351) (lf 13423345736) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 1130517869235929162) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958118) (lf 792726996664057898) (lf 1958118) (lf 1958118)) (lf 1572999))) (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 126458870448230) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 972852292208754696) (lf 123709085524113) (lf 123709085524113)) (lf 3227927)) (node (node (lf 647215) (lf 1008905284120641580) (lf 647215) (lf 647215)) (node (lf 1387139475112869924) (lf 1130534358420930582) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136904298930391) (lf 738672806019235862) (lf 136904298930391) (lf 136904298930391)) (lf 3211591)) (node (node (lf 3825475607) (lf 7822338321638029361206) (lf 3825475607) (lf 3825475607)) (node (lf 8338874188302428700867) (lf 1130525563669954602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 972886377069330464) (lf 15906676901) (lf 15906676901)) (lf 85771235967004)) (node (node (lf 15235080355) (lf 15436611686) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 7231754255613330292744) (lf 14564270277) (lf 14564270277)) (node (lf 2023635) (lf 882809985133166648) (lf 2023635) (lf 2023635)) (lf 963882476215304203))) (node (node (node (lf 73735) (lf 100059450884136) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 1103473177297993736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 8191246156226359771144) (lf 1744981) (lf 1744981)) (lf 3277089)) (node (node (lf 5435957261) (lf 1117018063456993324) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 137999849668640) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 891795194289520662) (lf 15101305045) (lf 15101305045)) (lf 3391829)) (node (node (lf 50031738707987) (lf 126456051843126) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840344261) (lf 138001460478008) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 882795691481956388) (lf 127008828350631) (lf 127008828350631)) (lf 1105960)) (node (node (lf 125906229436549) (lf 126457259802696) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 693629111553441800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986798647) (lf 999907975236206648) (lf 7986798647) (lf 7986798647)) (lf 9329000538))) (node (node (node (lf 109960357789828) (lf 954873077803057192) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040468655) (lf 1130485979237498892) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 8781325796003048243212) (lf 52232775720983) (lf 52232775720983)) (lf 3326251)) (node (node (lf 5570256915) (lf 963869282344288308) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 1103478676735262756) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 7969930271034297679894) (lf 123160269340830) (lf 123160269340830)) (lf 3375461)) (node (node (lf 120956816408716) (lf 1035940071326974010) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821735768226848774) (lf 1130522266477199422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 7969786164642314584102) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100064886734902)) (node (node (lf 1035923583015338118) (lf 15034122324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 738665109437841416) (lf 114912724082829) (lf 114912724082829)) (node (lf 974943) (lf 8781623061066245931070) (lf 974943) (lf 974943)) (lf 1138794))))) (node (node (node (node (node (lf 155653) (lf 918820090991149084) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 136353669791828) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 7969732104954111623176) (lf 121510062301325) (lf 121510062301325)) (node (lf 3162371) (lf 7969930296323065118788) (lf 3162371) (lf 3162371))) (node (node (lf 614411) (lf 954875276826345512) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1130496974353940492) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 7453250294686092181516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211569)) (node (node (lf 10403111059) (lf 1026943872423198772) (lf 10403111059) (lf 10403111059)) (node (lf 11732412989545260630046) (lf 1130512369127571492) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1013431976714764496) (lf 747682204297248794) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359079)) (node (node (lf 6375612447) (lf 126450683035706) (lf 6375612447) (lf 6375612447)) (node (lf 963880284776317062) (lf 1103500669115629636) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906480301) (lf 909818389160460326) (lf 15906480301) (lf 15906480301)) (lf 12214951990))) (node (node (node (lf 1335431) (lf 10469457948) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 126458870415450) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 7674611221371986198536) (lf 6375989319) (lf 6375989319)) (lf 3178765)) (node (node (lf 112711552966797) (lf 125359358771240) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 1130496975025029142) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 747680004065984534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522875)) (node (node (lf 1237015) (lf 954868686333313078) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1130522264866586662) (lf 5033730115) (lf 5033730115)) (node (lf 55531981545509) (lf 108856349229088) (lf 55531981545509) (lf 55531981545509)) (lf 3187075)) (node (node (lf 2617548835) (lf 136353670496340) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 1130534362313244752) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040902830) (lf 7969876238833885413418) (lf 16040902830) (lf 16040902830)) (lf 954873081494143048))) (node (node (node (lf 9463472261) (lf 94564040146984) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329702032) (lf 7674701293364533772296) (lf 123159329702032) (lf 123159329702032)) (lf 3162395)) (node (node (lf 1433745) (lf 105564659466284) (lf 1433745) (lf 1433745)) (node (lf 12148170917) (lf 1130500273828397082) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930377) (lf 7231871356900223533078) (lf 136904298930377) (lf 136904298930377)) (lf 3162443)) (node (node (lf 3825475593) (lf 112162400469046) (lf 3825475593) (lf 3825475593)) (node (lf 55531042086981) (lf 1103489672657010736) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 6272640672762163413028) (lf 61029808136231) (lf 61029808136231)) (lf 100064618266664)) (node (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399305) (lf 675614713043927048) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 999903577189630008) (lf 1859795) (lf 1859795)) (lf 13690830859))) (node (node (node (lf 1237127) (lf 126450682773544) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 134699301666824) (lf 4228259887) (lf 4228259887)) (node (lf 14564368595) (lf 8781587002582412951560) (lf 14564368595) (lf 14564368595)) (lf 3162407)) (node (node (lf 5436088337) (lf 100067638165556) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161190) (lf 138001460477984) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832738461) (lf 7969849206241004863510) (lf 14832738461) (lf 14832738461)) (lf 3359063)) (node (node (lf 711654513434574986) (lf 116561118134330) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670172896167502018) (lf 138002265882680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023753) (lf 7969849213937586257956) (lf 15504023753) (lf 15504023753)) (lf 963864884028997643)) (node (node (lf 1026919682631049348) (lf 963882476483821644) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112163810721930) (lf 74770549047304) (lf 112163810721930) (lf 112163810721930)) (node (lf 16577781975) (lf 999913472794427448) (lf 16577781975) (lf 16577781975)) (lf 1835019)))) (node (node (node (node (lf 548875) (lf 864785696924467228) (lf 548875) (lf 548875)) (node (lf 31339370061861) (lf 136353803878486) (lf 31339370061861) (lf 31339370061861)) (node (lf 8117504253868195217548) (lf 6494001586253917896712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3227907) (lf 8191291226307494019142) (lf 3227907) (lf 3227907))) (node (node (lf 1663115) (lf 112157300195368) (lf 1663115) (lf 1663115)) (node (lf 26941055115281) (lf 137998104985612) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881991) (lf 891789696731381772) (lf 122610110881991) (lf 122610110881991)) (lf 3391797)) (node (node (lf 12147990675) (lf 1117018063993864244) (lf 12147990675) (lf 12147990675)) (node (lf 105565935550638) (lf 1130534359360454692) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709823844560) (lf 891797393312776218) (lf 123709823844560) (lf 123709823844560)) (lf 3441003)) (node (node (lf 4228112407) (lf 15301640250) (lf 4228112407) (lf 4228112407)) (node (lf 1035945575395639430) (lf 1130514570432561222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076833871) (lf 1071947978161717286) (lf 61030076833871) (lf 61030076833871)) (lf 9328869434))) (node (node (node (lf 1597579) (lf 900805693421453340) (lf 1597579) (lf 1597579)) (node (lf 95669055742090) (lf 15301640282) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396576851988690042896) (lf 7969786148149640167432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326221)) (node (node (lf 7527046286980976582794) (lf 15301640232) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 1130507970141470742) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 936831191234117654) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 118209782210711) (lf 1026926280371372086) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161584323) (lf 138000118251562) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 130849266139168) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 109960223064075)) (node (node (lf 6644097059) (lf 12885770330) (lf 6644097059) (lf 6644097059)) (node (lf 119311039013063) (lf 5534653800828964536328) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023669) (lf 891809487940681776) (lf 2023669) (lf 2023669)) (lf 123158725189704))) (node (node (node (lf 1155205) (lf 11543085096) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 2031722) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 7674728314962298044424) (lf 5704933395) (lf 5704933395)) (lf 3293467)) (node (node (lf 1433735) (lf 1117004869317263404) (lf 1433735) (lf 1433735)) (node (lf 34638441930775) (lf 1130512368456482842) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117015867454570696) (lf 765694403783507990) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3490125)) (node (node (lf 1261056277933637640) (lf 1008923976489680950) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 97926681115943859833552900) (lf 1130514568956166192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007367) (lf 7674593222366639472676) (lf 15504007367) (lf 15504007367)) (lf 116557561364520)) (node (node (lf 88255274414891845003001860) (lf 117661166649416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033081294923) (lf 7010438362724686807048) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040053) (lf 936856480001851448) (lf 2040053) (lf 2040053)) (lf 14228217940))) (node (node (node (lf 1140924421) (lf 12885639208) (lf 1140924421) (lf 1140924421)) (node (lf 7449468971) (lf 1130512367248523272) (lf 7449468971) (lf 7449468971)) (node (lf 14832836821) (lf 6272568601973985820684) (lf 14832836821) (lf 14832836821)) (lf 3326247)) (node (node (lf 14026940557) (lf 1026926280237154356) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 138002668584992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087631) (lf 7674728322658879438870) (lf 6376087631) (lf 6376087631)) (lf 3473755)) (node (node (lf 1286173) (lf 125357211287610) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 138003205521464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16644882660) (lf 8781587017975575740452) (lf 16644882660) (lf 16644882660)) (lf 954862082686615563)) (node (node (lf 88859811084653856798556166) (lf 16644669516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 936823494652723208) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708437720) (lf 1071978764487606328) (lf 136905708437720) (lf 136905708437720)) (lf 15301640203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740900128636956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606218145828) (lf 136354475982934) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8707854109071898083468) (lf 7453232278088559411208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3318163)) (node (node (lf 80999653353768227677749252) (lf 1026937269984591912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369121227842846736) (lf 1130514566540247052) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 135804250415255) (lf 7969876222341210996748) (lf 135804250415255) (lf 135804250415255)) (lf 3522869)) (node (node (lf 14295474309) (lf 105565330554934) (lf 14295474309) (lf 14295474309)) (node (lf 105015575691422) (lf 134701314932774) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 90163711868960) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 12819095707) (lf 2031674) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1103503967784779846) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927759) (lf 7969876236634862157862) (lf 7449927759) (lf 7449927759)) (lf 16644137018))) (node (node (node (lf 7158066364012550996100) (lf 918820093004709916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 2031706) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010118275088) (lf 891787497708126216) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3260687)) (node (node (lf 385041) (lf 2031656) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 1130517865746268182) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 6125057705276382412822) (lf 119311441764553) (lf 119311441764553)) (lf 3227973)) (node (node (lf 963870386419851398) (lf 136352328237110) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15235342531) (lf 1130514568553513002) (lf 15235342531) (lf 15235342531)) (node (lf 15369789605) (lf 972885277557686304) (lf 15369789605) (lf 15369789605)) (lf 918820090991050763)) (node (node (lf 15235063971) (lf 16644833472) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 6272523563778688778248) (lf 13490512009) (lf 13490512009)) (node (lf 2007219) (lf 1071953475719856176) (lf 2007219) (lf 2007219)) (lf 13422362635))) (node (node (node (lf 1613957) (lf 123157382332456) (lf 1613957) (lf 1613957)) (node (lf 792728653582860428) (lf 137997836353544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7453376393276635529224) (lf 14295916691) (lf 14295916691)) (lf 3490077)) (node (node (lf 1140957193) (lf 94565114265644) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161703) (lf 1130525562596212762) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558297154224275482) (lf 7969786155846221561878) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260753)) (node (node (lf 50029725442067) (lf 15033876534) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840311491) (lf 1130522265537675312) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 7969786163542802956324) (lf 16040911015) (lf 16040911015)) (lf 125353654517800)) (node (node (lf 99517413499013) (lf 13422510152) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979607107) (lf 7969669054559328321544) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 909835981346619448) (lf 2023543) (lf 2023543)) (lf 15033122827))) (node (node (node (lf 79174032212100) (lf 1572904) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 1130522262853320712) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 7453160222693544607756) (lf 1761367) (lf 1761367)) (lf 3244331)) (node (node (lf 1204243) (lf 918833286070501428) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 1103473179177041956) (lf 3825639465) (lf 3825639465)) (node (lf 15034212566) (lf 7969885235038023893014) (lf 15034212566) (lf 15034212566)) (lf 3277151)) (node (node (lf 156132798865420) (lf 16644571194) (lf 156132798865420) (lf 156132798865420)) (node (lf 98530627489893313900199942) (lf 1130512370872401982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644866248) (lf 765703199876530214) (lf 16644866248) (lf 16644866248)) (lf 12080734260)) (node (node (lf 127005875298467) (lf 14227816532) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495237412451287052) (lf 6125057697579801018376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007261) (lf 7674737351848366751806) (lf 2007261) (lf 2007261)) (lf 15435874315)))) (node (node (node (node (lf 1335429) (lf 900805692213379100) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 14362165334) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8781397851398063046664) (lf 7449747535) (lf 7449747535)) (lf 3227913)) (node (node (lf 95118293082253) (lf 14362001448) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995961004) (lf 1130488178931875862) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798002144061571270) (lf 8781650055176219508748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277113)) (node (node (lf 116558702723204) (lf 1035927976698921014) (lf 116558702723204) (lf 116558702723204)) (node (lf 12953567408) (lf 1130512369261789222) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 972868784883023904) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 14966841503) (lf 123158994092108) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 1130522267282505802) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040902830) (lf 891806189405798442) (lf 16040902830) (lf 16040902830)) (lf 1572875))) (node (node (node (lf 4630585349) (lf 10469851164) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458404) (lf 15436873830) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123159329734856) (lf 999873890375630856) (lf 123159329734856) (lf 123159329734856)) (lf 3277079)) (node (node (lf 81605370723245044590002182) (lf 98967589650476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328549208114) (lf 137999044313114) (lf 169328549208114) (lf 169328549208114)) (node (lf 136903762043081) (lf 7010501420816051503126) (lf 136903762043081) (lf 136903762043081)) (lf 3227975)) (node (node (lf 5972959255) (lf 918834385582129206) (lf 5972959255) (lf 5972959255)) (node (lf 1613893) (lf 1130534359763107882) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 999907975236206624) (lf 15369543845) (lf 15369543845)) (lf 10470121500)) (node (node (lf 12013887651) (lf 1572970) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 7305541231908302716936) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023603) (lf 891817184522125368) (lf 2023603) (lf 2023603)) (lf 123158993657932))) (node (node (node (lf 188423) (lf 105565330522152) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1130494775062216712) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 8781541966586139164680) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326241)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 138000118136864) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 936831191234314262) (lf 15101305037) (lf 15101305037)) (lf 3424597)) (node (node (lf 85231410240267290920763402) (lf 12214681654) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 134703328297016) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 891802890870915108) (lf 131407143297191) (lf 131407143297191)) (lf 327691)) (node (node (lf 810742502000967812) (lf 13422641224) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 693629113164054536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 1071965570347876408) (lf 7986667575) (lf 7986667575)) (lf 737291))) (node (node (node (lf 109960827576454) (lf 1026930672914726952) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745452199) (lf 1130488178260787212) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 76969572302860) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 1237139) (lf 1008923976355463220) (lf 1237139) (lf 1237139)) (node (lf 1414164371814629418) (lf 1130500274499485732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967029918) (lf 8191291199919214952470) (lf 14967029918) (lf 14967029918)) (lf 3424613)) (node (node (lf 1302559) (lf 112157300195386) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1130525565012131902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 8781442903887011250214) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 900819990092513334)) (node (node (lf 1035927981061849222) (lf 136354475966548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 7231862342004387381256) (lf 112713566560397) (lf 112713566560397)) (node (lf 909407) (lf 7674737355146901635140) (lf 909407) (lf 909407)) (lf 16644137066))))) (node (node (node (node (node (lf 286725) (lf 85767947091996) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 16644735060) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323533) (lf 8191093033839028895752) (lf 130306155323533) (lf 130306155323533)) (node (lf 3187075) (lf 8191327254005001420868) (lf 3187075) (lf 3187075))) (node (node (lf 1155211) (lf 112156226453544) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1103478675124649996) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 8781442889593360089100) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260721)) (node (node (lf 12013723795) (lf 15033860148) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372719) (lf 1130514568150859812) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958095064) (lf 8781415875692177211418) (lf 123709958095064) (lf 123709958095064)) (lf 3408231)) (node (node (lf 2080595991) (lf 7114276922) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 1130522266879852612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307430383788) (lf 936839987327336486) (lf 130307430383788) (lf 130307430383788)) (lf 12885377031))) (node (node (node (lf 1597575) (lf 900825489059938332) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 15033253978) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 7969759126551875895304) (lf 7449731143) (lf 7449731143)) (lf 3195149)) (node (node (lf 6346382602072256233604) (lf 126458870415400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 1130500273559961622) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 82467130441750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244351)) (node (node (lf 5838921751) (lf 963875885588070454) (lf 5838921751) (lf 5838921751)) (node (lf 5033746499) (lf 1130525563401519142) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542276) (lf 114354578456608) (lf 195719848542276) (lf 195719848542276)) (lf 3219847)) (node (node (lf 2885984291) (lf 14362869846) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 1103512765085892696) (lf 119310502125765) (lf 119310502125765)) (node (lf 811059) (lf 8781541985277836836906) (lf 811059) (lf 811059)) (lf 963880277192015879))) (node (node (node (lf 1122437) (lf 123156845396008) (lf 1122437) (lf 1122437)) (node (lf 130304007577771) (lf 15301689444) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 7969849198544423469064) (lf 1728595) (lf 1728595)) (lf 3195163)) (node (node (lf 1302667) (lf 94564040261676) (lf 1302667) (lf 1302667)) (node (lf 134152566751396) (lf 137999044509722) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008925627905638600) (lf 7305658333195195957270) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3195211)) (node (node (lf 5972959241) (lf 1117004869988352054) (lf 5972959241) (lf 5972959241)) (node (lf 97926090784102505085681668) (lf 1130511270421233712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 6494001601647080685604) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 109960223064104)) (node (node (lf 55528894308389) (lf 1117009269242888264) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270217) (lf 6051207670890045292552) (lf 14564270217) (lf 14564270217)) (node (lf 1859763) (lf 1071961172301299768) (lf 1859763) (lf 1859763)) (lf 13691347020))) (node (node (node (lf 1368199) (lf 475176) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 137997836550152) (lf 7449485359) (lf 7449485359)) (node (lf 14832804051) (lf 8191327221019652587528) (lf 14832804051) (lf 14832804051)) (lf 3227943)) (node (node (lf 5436219409) (lf 12080070708) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 138001863180320) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008927826794610844) (lf 8781505945485701529622) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3408215)) (node (node (lf 86871888846986) (lf 117660629778490) (lf 86871888846986) (lf 86871888846986)) (node (lf 7822338331541218279556) (lf 134704133701688) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999689) (lf 8781532974780047196196) (lf 16711999689) (lf 16711999689)) (lf 94565113888779)) (node (node (lf 30239724216359) (lf 1117010369022967884) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624688778) (lf 855758700152094728) (lf 13624688778) (lf 13624688778)) (node (lf 16577781943) (lf 1071971067906097208) (lf 16577781943) (lf 16577781943)) (lf 16644833415)))) (node (node (node (node (lf 286739) (lf 7379472334386467536924) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 1026943874704900182) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707800064226900869260) (lf 747672308692598792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3252619) (lf 8191327255104513048646) (lf 3252619) (lf 3252619))) (node (node (lf 1155085) (lf 13690830888) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1130507969470382092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 909804095509299212) (lf 122610110881943) (lf 122610110881943)) (lf 3424565)) (node (node (lf 14295474323) (lf 126455917625396) (lf 14295474323) (lf 14295474323)) (node (lf 105565935550622) (lf 1130496976098770982) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859683) (lf 936833390257569818) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 6375596055) (lf 126450951569466) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 1130517868967493702) (lf 1646665) (lf 1646665)) (node (lf 61030076833839) (lf 7969849215037097885734) (lf 61030076833839) (lf 61030076833839)) (lf 126452897726522))) (node (node (node (lf 1335443) (lf 1008916278163341340) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 126450951569498) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396576851988690042896) (lf 8781442887394336833544) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162383)) (node (node (lf 7527046286980775231620) (lf 136354743484456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170915) (lf 1130511268676403222) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 972859988789952534) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 1035933479626129462) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 1130507971483648042) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 972881979022753824) (lf 195719848296484) (lf 195719848296484)) (lf 774704900767711243)) (node (node (lf 11208532131) (lf 1572954) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 630578716770140168) (lf 14027399367) (lf 14027399367)) (node (lf 2056437) (lf 909823886718599216) (lf 2056437) (lf 2056437)) (lf 1026930675532202056))) (node (node (node (lf 11074117765) (lf 136350984929320) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 1130480481410842632) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 7969876220142187741192) (lf 6107619411) (lf 6107619411)) (lf 3326235)) (node (node (lf 1433759) (lf 1008922876306948140) (lf 1433759) (lf 1433759)) (node (lf 31339772698647) (lf 1130514567479771162) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454554312) (lf 8781415873493153955862) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178833)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 1103496269726875696) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007335) (lf 8191102056431446442020) (lf 15504007335) (lf 15504007335)) (lf 117656804573224)) (node (node (lf 99517413499043) (lf 1117010368754532424) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 7231799291609604079624) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007269) (lf 972885277557686328) (lf 2007269) (lf 2007269)) (lf 117656804606038))) (node (node (node (lf 2751602697) (lf 15033958440) (lf 2751602697) (lf 2751602697)) (node (lf 4228243495) (lf 1130514566271811592) (lf 4228243495) (lf 4228243495)) (node (lf 14564368581) (lf 6493929530858903093260) (lf 14564368581) (lf 14564368581)) (lf 3457321)) (node (node (lf 11879456905) (lf 12886376500) (lf 11879456905) (lf 11879456905)) (node (lf 31339772813353) (lf 138003205521440) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054863) (lf 7969876227838769135638) (lf 6376054863) (lf 6376054863)) (lf 3490139)) (node (node (lf 18143888236557) (lf 126456722931770) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167501956) (lf 138003608223800) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15436906696) (lf 8781623046772594769956) (lf 15436906696) (lf 15436906696)) (lf 963869282075574283)) (node (node (lf 88859811120682653817520134) (lf 963886874530332756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 972852292208558088) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 7305793463174249873470) (lf 2056429) (lf 2056429)) (lf 15301959780)))) (node (node (node (node (lf 1106053) (lf 8486322014807327686684) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218129416) (lf 125358687682646) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436465227) (lf 7674593206973476683784) (lf 5436465227) (lf 5436465227)) (lf 3350935)) (node (node (lf 81000833945388945089052676) (lf 14227767336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 1130517865075179532) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 8781532961585907662860) (lf 122609976631495) (lf 122609976631495)) (lf 3359031)) (node (node (lf 14295670941) (lf 900819985864540214) (lf 14295670941) (lf 14295670941)) (node (lf 12953567408) (lf 137999849816102) (lf 12953567408) (lf 12953567408)) (node (lf 15504023779) (lf 882795691481792544) (lf 15504023779) (lf 15504023779)) (lf 3309935)) (node (node (lf 14966579355) (lf 1026930679088971848) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 1130525565549002822) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927727) (lf 7674737338654227218470) (lf 7449927727) (lf 7449927727)) (lf 12886040666))) (node (node (node (lf 1089541) (lf 85769021243420) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 15302656100) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 909801896486043656) (lf 123709085556937) (lf 123709085556937)) (lf 3293455)) (node (node (lf 385055) (lf 864790096044785708) (lf 385055) (lf 385055)) (node (lf 819754100241744018) (lf 1130522263792844822) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136903762043093) (lf 6272631657866327261206) (lf 136903762043093) (lf 136903762043093)) (lf 3342661)) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161633475) (lf 1130517867088445482) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 999906875724562464) (lf 125909316706469) (lf 125909316706469)) (lf 85767946993675)) (node (node (lf 11476983971) (lf 15302393956) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 6493884492663606050824) (lf 14027399365) (lf 14027399365)) (node (lf 2056439) (lf 7969849220534656024624) (lf 2056439) (lf 2056439)) (lf 13422911560))) (node (node (node (lf 13221798021) (lf 12080021544) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 1103472077786349576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 7674737322161552801800) (lf 14430134467) (lf 14430134467)) (lf 3178785)) (node (node (lf 2214731789) (lf 1026943871886327852) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 1130534358689366042) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224209946) (lf 855766396733685782) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342673)) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 1130525564072607792) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 8781442902787499622436) (lf 16577781959) (lf 16577781959)) (lf 126450682626059)) (node (node (lf 125906229502117) (lf 15034024008) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 8191029983444245594120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974951) (lf 936857579513495608) (lf 974951) (lf 974951)) (lf 15033524314))) (node (node (node (lf 900799099506311300) (lf 16644571176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 1130525561388253192) (lf 11879702695) (lf 11879702695)) (node (lf 48934106587207) (lf 7674521151578461880332) (lf 48934106587207) (lf 48934106587207)) (lf 3260715)) (node (node (lf 1812127763) (lf 1008918478797242420) (lf 1812127763) (lf 1812127763)) (node (lf 1405154423445291048) (lf 1130494776941264932) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 123160269340830) (lf 8191246163922941165590) (lf 123160269340830) (lf 123160269340830)) (lf 3318163)) (node (node (lf 10537361549) (lf 109957203165242) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 1130514569895690302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 792724797640802342) (lf 61030076604459) (lf 61030076604459)) (lf 136351522578484)) (node (node (lf 127005875364007) (lf 136353669660756) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 6272631650169745866760) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941725) (lf 7969885257028256448574) (lf 1941725) (lf 1941725)) (lf 15436177510)))) (node (node (node (node (lf 1597573) (lf 918820090991296540) (lf 1597573) (lf 1597573)) (node (lf 32438747488291) (lf 136353804009558) (lf 32438747488291) (lf 32438747488291)) (node (lf 5302214727) (lf 6494019600652427411464) (lf 5302214727) (lf 5302214727)) (lf 3260681)) (node (node (lf 112710479126669) (lf 126450683035688) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318457409680) (lf 137998775877654) (lf 97318457409680) (lf 97318457409680)) (node (lf 8191327264458147414166) (lf 693636809745448982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3359035)) (node (node (lf 116560313417874) (lf 100062672142390) (lf 116560313417874) (lf 116560313417874)) (node (lf 1581232) (lf 1130514568285077542) (lf 1581232) (lf 1581232)) (node (lf 15504007331) (lf 972874282441244704) (lf 15504007331) (lf 15504007331)) (lf 3391859)) (node (node (lf 999903581552459926) (lf 136353133625420) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120437257) (lf 1130525565817438282) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040902830) (lf 936842186350592042) (lf 16040902830) (lf 16040902830)) (lf 16644571275))) (node (node (node (lf 2483134469) (lf 136349911695388) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 1835114) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229187940496) (lf 1071931485487300616) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293463)) (node (node (lf 1187979) (lf 1116991675177533484) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869924) (lf 1130493676758532122) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709622493385) (lf 7453223278585886048278) (lf 123709622493385) (lf 123709622493385)) (lf 3260743)) (node (node (lf 3825393673) (lf 8412634131997808754742) (lf 3825393673) (lf 3825393673)) (node (lf 46734412161093) (lf 134701986021424) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 972891874627551264) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136349911965724)) (node (node (lf 15235113123) (lf 16644571242) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 7453115184498247565320) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 909831583300042808) (lf 2056419) (lf 2056419)) (lf 1026932874555457612))) (node (node (node (lf 319495) (lf 12214255656) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1130496974085505032) (lf 1433647) (lf 1433647)) (node (lf 186922882998354) (lf 7674755336560062316552) (lf 186922882998354) (lf 186922882998354)) (lf 3260709)) (node (node (lf 3288473609) (lf 11543593004) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 138000520839200) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 972859988790149142) (lf 15101304989) (lf 15101304989)) (lf 3473749)) (node (node (lf 85232590831888008332066826) (lf 16644489270) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 134703462531128) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 936838887815708708) (lf 135805189808295) (lf 135805189808295)) (lf 1138728)) (node (node (lf 1026919682631049378) (lf 136352864485448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13691871426) (lf 7969687068957837836296) (lf 13691871426) (lf 13691871426)) (node (lf 16712130791) (lf 936859778536783928) (lf 16712130791) (lf 16712130791)) (lf 125359359058020))) (node (node (node (lf 106507) (lf 109958276907048) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 137998104789004) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 8781388846397831544844) (lf 52232641470535) (lf 52232641470535)) (lf 3457325)) (node (node (lf 1269907) (lf 117659824472116) (lf 1269907) (lf 1269907)) (node (lf 1414162721943142426) (lf 134701180715044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212113) (lf 8191327228716233981974) (lf 123710025212113) (lf 123710025212113)) (lf 3457381)) (node (node (lf 2214846491) (lf 123159530078266) (lf 2214846491) (lf 2214846491)) (node (lf 118210990497987) (lf 1130534361105285182) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630361895557480490) (lf 855775192826708006) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 123157517230134)) (node (node (lf 1035927981531652230) (lf 1035944469642133588) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301381) (lf 7305649318299359805448) (lf 121510062301381) (lf 121510062301381)) (node (lf 909375) (lf 7969885260326791331908) (lf 909375) (lf 909375)) (lf 2031751))))) (node (node (node (node (node (lf 548869) (lf 10469310492) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 117654858448982) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8781388844198808289288) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 8781560015069509140550) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 123158993141800) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 1130500272888872972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 855760899175546892) (lf 119311441748167) (lf 119311441748167)) (lf 3309873)) (node (node (lf 14161207443) (lf 136354475704372) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 1103500666968145956) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095056) (lf 855768595756941338) (lf 123709958095056) (lf 123709958095056)) (lf 3424615)) (node (node (lf 4228112411) (lf 737338) (lf 4228112411) (lf 4228112411)) (node (lf 8486466154191170060422) (lf 1130525565414785092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 972868784883171366) (lf 1957999) (lf 1957999)) (lf 116553870163979))) (node (node (node (lf 1204363) (lf 105563585986588) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 1835098) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 792708304966385672) (lf 7449862223) (lf 7449862223)) (lf 3244301)) (node (node (lf 7526974222789667537028) (lf 1835048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 134700241190934) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 855766396733489174) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 84023517546408279781031942) (lf 105565330817078) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 1130534359494672422) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542244) (lf 118753161838624) (lf 195719848542244) (lf 195719848542244)) (lf 3416479)) (node (node (lf 2886000675) (lf 136353804714070) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 1130534362850115672) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 855780690384846896) (lf 679987) (lf 679987)) (lf 963880280480464968))) (node (node (node (lf 11074084997) (lf 1035922479140667432) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 16644866148) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (lf 3244315)) (node (node (lf 1433739) (lf 1026926279700283436) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1130507970409906202) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 7969741119849947774998) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3342667)) (node (node (lf 5973155873) (lf 954863182601158710) (lf 5973155873) (lf 5973155873)) (node (lf 97926681079912863791333380) (lf 1103490772168654896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 747687701855387684) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 112155286634507)) (node (node (lf 55528894341157) (lf 963880277460566088) (lf 55528894341157) (lf 55528894341157)) (node (lf 7969930299079227113608) (lf 6124994647185017716744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1728691) (lf 891820483057057848) (lf 1728691) (lf 1728691)) (lf 123159530496084))) (node (node (node (lf 1630343) (lf 109964048269352) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 1130507969201946632) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 8781623031379431981064) (lf 14295916741) (lf 14295916741)) (lf 3260711)) (node (node (lf 9731940489) (lf 105565196599348) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 138001997414432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 7305793441184017317910) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 85772310036618) (lf 12885639226) (lf 85772310036618) (lf 85772310036618)) (node (lf 8412634141899923931268) (lf 138002668585016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983305) (lf 7674737337554715590692) (lf 16711983305) (lf 16711983305)) (lf 11543085067)) (node (node (lf 56628540153895) (lf 13690945612) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 882780298318970888) (lf 1679437) (lf 1679437)) (node (lf 16577650871) (lf 999917870841004088) (lf 16577650871) (lf 16577650871)) (lf 16644833291)))) (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 123159664476246) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 7231871349203642138632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260675)) (node (node (lf 24740152582149) (lf 136353132675112) (lf 24740152582149) (lf 24740152582149)) (node (lf 11215841098488869093392) (lf 1130511268005314572) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 936825693676175372) (lf 135804250415303) (lf 135804250415303)) (lf 3473717)) (node (node (lf 14295670931) (lf 12080463924) (lf 14295670931) (lf 14295670931)) (node (lf 105565935485086) (lf 1103478676869480486) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913040483) (lf 999883785980280858) (lf 6913040483) (lf 6913040483)) (lf 3506539)) (node (node (lf 6375858207) (lf 15435874362) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 1103500669249847366) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960527) (lf 7305793449980110340134) (lf 7449960527) (lf 7449960527)) (lf 475147))) (node (node (node (lf 1597587) (lf 1117002669220233244) (lf 1597587) (lf 1597587)) (node (lf 95668988559498) (lf 15435874394) (lf 95668988559498) (lf 95668988559498)) (node (lf 1513254010252525584) (lf 855758700152291336) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3211535)) (node (node (lf 139271) (lf 15435874344) (lf 139271) (lf 139271)) (node (lf 12148170899) (lf 1130512368188047382) (lf 12148170899) (lf 12148170899)) (node (lf 5973385289) (lf 999881586956828694) (lf 5973385289) (lf 5973385289)) (lf 3178821)) (node (node (lf 963857191810515078) (lf 105565330948150) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624729795) (lf 1130511270018580522) (lf 13624729795) (lf 13624729795)) (node (lf 15906676963) (lf 891820483057057824) (lf 15906676963) (lf 15906676963)) (lf 85765799510027)) (node (node (lf 11476967587) (lf 125359359524964) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 6051162634893771505672) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007267) (lf 936845484885475376) (lf 2007267) (lf 2007267)) (lf 109960491778120))) (node (node (node (lf 13221601413) (lf 105565196288040) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1130485978969063432) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 8191237149027105013768) (lf 14430150867) (lf 14430150867)) (lf 3375389)) (node (node (lf 783713206245867654) (lf 1117010366875484204) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 34638307680295) (lf 1130517866014703642) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 792716001547780118) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 50029859676187) (lf 1035927976699183158) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111478853827) (lf 1130517867491098672) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577847527) (lf 8781397866791225835556) (lf 16577847527) (lf 16577847527)) (lf 15033491496)) (node (node (lf 125905692565667) (lf 123158724821064) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 7305586267904576503816) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007253) (lf 999906875724562488) (lf 2007253) (lf 2007253)) (lf 123159664713814))) (node (node (node (lf 4899282953) (lf 125357211287592) (lf 4899282953) (lf 4899282953)) (node (lf 7449468967) (lf 1130517864806744072) (lf 7449468967) (lf 7449468967)) (node (lf 14832804037) (lf 675616913677795340) (lf 14832804037) (lf 14832804037)) (lf 3162411)) (node (node (lf 14026940553) (lf 136352328220724) (lf 14026940553) (lf 14026940553)) (node (lf 3825655861) (lf 138003608223776) (lf 3825655861) (lf 3825655861)) (node (lf 12913148743045081579550) (lf 8191237156723686408214) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539291)) (node (node (lf 156132798865434) (lf 12885770298) (lf 156132798865434) (lf 156132798865434)) (node (lf 1630279) (lf 138004682096696) (lf 1630279) (lf 1630279)) (node (lf 136354878750920) (lf 8781650068370359042084) (lf 136354878750920) (lf 136354878750920)) (lf 1026919680415924276)) (node (node (lf 88859811120685952419553286) (lf 117661971955796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 999873890375434248) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056413) (lf 7674728344649111994430) (lf 2056413) (lf 2056413)) (lf 136354743804004)))) (node (node (node (node (lf 1138821) (lf 819740901202378780) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1035945569153761366) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 7969741112153366380552) (lf 5436465223) (lf 5436465223)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 117653784674344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 1130525561656688652) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 8781541968785162420236) (lf 118211661586583) (lf 118211661586583)) (lf 3408183)) (node (node (lf 14295670917) (lf 918834384642457654) (lf 14295670917) (lf 14295670917)) (node (lf 1581246) (lf 1130507971215212582) (lf 1581246) (lf 1581246)) (node (lf 15369789635) (lf 91263223513120) (lf 15369789635) (lf 15369789635)) (lf 3342703)) (node (node (lf 12819095703) (lf 109964048547912) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 1130534361642156102) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 7969930279830390702118) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 125357211607140))) (node (node (node (lf 872488965) (lf 136354475507740) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 136354744500324) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 936823494652919816) (lf 123709085556881) (lf 123709085556881)) (lf 3326223)) (node (node (lf 647199) (lf 810742496966901804) (lf 647199) (lf 647199)) (node (lf 1482805) (lf 1130525562327777302) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 6493992586751244533782) (lf 123709622509769) (lf 123709622509769)) (lf 3162439)) (node (node (lf 2214780937) (lf 1117002670965063734) (lf 2214780937) (lf 2214780937)) (node (lf 15235375299) (lf 1130522265135022122) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 936857579513495584) (lf 15906676933) (lf 15906676933)) (lf 85771235835932)) (node (node (lf 12013854883) (lf 136354744238180) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 630578718380752904) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 7969876242132420296752) (lf 2023651) (lf 2023651)) (lf 954875280517398604))) (node (node (node (lf 1105927) (lf 136351521865768) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 1130493675550572552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 7969885227341442498568) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 137999715434528) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 882787994900561942) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375445)) (node (node (lf 50031738740763) (lf 1035927976967716918) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 1130534360165761072) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 855774093315080228) (lf 15503777959) (lf 15503777959)) (lf 9329000488)) (node (node (lf 125905692565637) (lf 136354475868232) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 8781325793804024987656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974935) (lf 972886377069330488) (lf 974935) (lf 974935)) (lf 126453166162010))) (node (node (node (lf 900799099506311300) (lf 918844280247222312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 1130534357481406472) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 7969669056758351577100) (lf 52232775721031) (lf 52232775721031)) (lf 3309867)) (node (node (lf 3422773267) (lf 116560312827956) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115739) (lf 1130496975964553252) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212510) (lf 7674755344256643710998) (lf 15034212510) (lf 15034212510)) (lf 3514795)) (node (node (lf 14832345229) (lf 13422362682) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821732469624815622) (lf 1130517868430622782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 58830516477995) (lf 7453277330577507614758) (lf 58830516477995) (lf 58830516477995)) (lf 100059450884103)) (node (node (lf 819750800901554310) (lf 123159530258516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 6493992579054663139336) (lf 130306155323595) (lf 130306155323595)) (node (lf 137455329968348) (lf 8781541996272953114686) (lf 137455329968348) (lf 137455329968348)) (lf 868363)))) (node (node (node (node (lf 1138823) (lf 85767947239452) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 16644751446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 765686707202113544) (lf 6375989323) (lf 6375989323)) (lf 3293449)) (node (node (lf 112711552868493) (lf 7114276904) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995960976) (lf 1130493676490096662) (lf 105564995960976) (lf 105564995960976)) (node (lf 9076798002144061571222) (lf 7969687076654419230742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440955)) (node (node (lf 116560313335940) (lf 12214288438) (lf 116560313335940) (lf 116560313335940)) (node (lf 1597507) (lf 1130517866820010022) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 104457765847072) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3252619)) (node (node (lf 1297054836638056464) (lf 1026937276158738516) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 48933166948361) (lf 1130534361910591562) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958062) (lf 972870983906426922) (lf 1958062) (lf 1958062)) (lf 918844284475113544))) (node (node (node (lf 4630618117) (lf 16644276252) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 16644833386) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912656949392) (lf 7231979435594699227144) (lf 114912656949392) (lf 114912656949392)) (lf 3408153)) (node (node (lf 1187975) (lf 864791195556429868) (lf 1187975) (lf 1187975)) (node (lf 169328347856932) (lf 1130494776270176282) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930389) (lf 8781388851895389683734) (lf 136904298930389) (lf 136904298930389)) (lf 3293511)) (node (node (lf 5972877321) (lf 8486421108292781178934) (lf 5972877321) (lf 5972877321)) (node (lf 55530505183301) (lf 138000520904752) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 999917870841004064) (lf 1892455) (lf 1892455)) (lf 94560953106443)) (node (node (lf 1351717) (lf 2031808) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 7674476113383164837896) (lf 14564335817) (lf 14564335817)) (node (lf 2056403) (lf 936853181466918968) (lf 2056403) (lf 2056403)) (lf 112157300195339))) (node (node (node (lf 581639) (lf 12885377064) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1103478674856214536) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 7969930263337716285448) (lf 186922681647172) (lf 186922681647172)) (lf 3309861)) (node (node (lf 5435957257) (lf 16644407340) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 16442130464) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 999881586957025302) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 85232590957989897477251082) (lf 109964048269370) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311429) (lf 138001997414456) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 972867685371543588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 16644137000)) (node (node (lf 1026915284114751620) (lf 16644636744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112163810721930) (lf 738665108095631368) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712130775) (lf 999910174259494968) (lf 16712130775) (lf 16712130775)) (lf 126458870685798))) (node (node (node (lf 221195) (lf 13422362664) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1130493675819008012) (lf 16040452267) (lf 16040452267)) (node (lf 65427317907527) (lf 747674507715854348) (lf 65427317907527) (lf 65427317907527)) (lf 3522861)) (node (node (lf 1466515) (lf 123157382643764) (lf 1466515) (lf 1466515)) (node (lf 1564735) (lf 137999715598372) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 8781623039076013375510) (lf 123710025179345) (lf 123710025179345)) (lf 3506533)) (node (node (lf 2214846487) (lf 117653784674362) (lf 2214846487) (lf 2214846487)) (node (lf 127008023060679) (lf 1130512371275055172) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676941) (lf 882796790993584166) (lf 15906676941) (lf 15906676941)) (lf 123157516566539)) (node (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 7453223270889304653832) (lf 130306155323589) (lf 130306155323589)) (node (lf 778303) (lf 8191246189211708604484) (lf 778303) (lf 778303)) (lf 2031627))))))
set_option maxRecDepth 524288 in
private def p31481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a34ec7290d393d060458e4b07c22a441fc8b8c9e7f038406e8a529e7b05fc0c28aba9e7708cc53f4f39963a150c5c546838d06025a79bc7250c493cd61638ea29e672afc56685431c962b2a798cb8d1dfe2e82797ca911dfe2a5a796c5271d6b16a475a86f89e5703ac794c04d01491836041860d00ba065c77f8b3903123a7c0cb8eff1672133c0c4808300ba182405d860d81a2039406e8b3514ba0ebc79046098462020c02e862f0c62182430686450d8a19940f781eb058e00340088e91062605741ea80c702d60f9c04880ab1505392658e8a6d1e1603747244f2782fa05b405d80951e4b18b439186229e47021402180a49e43018c78fc04500e93c76210842517153bde36086158176185431b46138cc619a430286130c2e1afc77b4f1b8c1a3c6631880ba9e2f02ec31686310c0a183430b86bb1def3bdc0384f1581760dd43188f138e3e1aea788c6690dea1afa787c05d00be2c6a786c1a1045d3c2e0d381ea9e132d24783c5431e0b0c941bd4eb3810a3aca781c21b131d3c0613e822e9dff126427d4efb88421094545cb4b1c962d2246ec575064a133c1ed480b91b6162446e46879c962e52057c0af1dbe078c3438b2b063a2b6c18582dd02722a8a343c0af1dbe0a0403285ef0d0e0c74185830f05ba03040c981791516202c5548b3f1df5202e11a8eff153a2a6c0b6880a9dff04e459f8efe9deb2b2c7258acc95172a2c53e813914f138d60238e3485230a4405d4e8181260a34341c6250e4a1a0a59fc04500e51a1e59f831d15ba0c2c16e8139154902be05782811dea1a1c0cb8e809dff04f45294efd937616244dc4e819d020c744394efb95c204dc5324ef98c721c7c3184e81809a019474080731df23bec529813914c93bee108813715c13a0656e8aa502722cfa343c2811d010a4631a82910c261a1a77ccaa90422293a77bc00706e93bc62ba8ab091a701fc0408ac0815f0a040578e808ec32b0c0c28aa48cdf2b040c28aa2815f019406081970cde02bc7568ef68cdf019454f8ad7026e3ab452b40af832e03040578add154a04dc530804300ca01ca057cecd050202147788ef9034a064c0cd817b0bda095411980af063a19ba057c085015e038407288d315d63acc574466f84d6020477d86810c0a18b433782210ec2163c05d4efb84d60a3277cc19715462b6c09c8b2a8c931c4c32448d384d60204210857511a6088433886090c5e02ec0708abb099e2bba77bcef714c2083c59f4ef7841a082c5324ef581823a02779c21b0b12218a778c1b5045d3bbe0d2808108020fe45c48b9f00820c8c0094eed808601da775c2c71c8d3ba624d812e9dcf098402e8e9e9d733ae43314ee585020b9a723c28d1c8e07a2771c7230cc53b860288e549dbf17b412b825b011209f476d4edd84b63b6e0d7822e9c530f9c72583fb07f22e5c5c48ba300be105c190838f1dae2ea427d84731c513b6639186b69daf105c02f81891dab02ec31686051da71b342154ed18c8a3b3e392862e9d9b2dbc5788ecd032e04e455c4ecd95e23b1c5b7814314ee011474180729d633ac431a4e9d81763a7432a4165810e059274dce9b02da021454c4ecb86163b26189827706393b1e2e085b500c601941738e929d8b030414c4ec3826e2ae2760c0e700e53afe0c9830c9d7b03ec0964ebb8e26199a75cc7230c2d3ade1f383d49d6b1ca438d41e38112078a759c3f907c13ac60f48eaf8c2619a2756c04300e53aae07e81689d5309dc074829c9d4f19a405d86130c69078e13e822a83bb077400d81e29d4b0eec7434ea1810e3a82751c1a703d13a8608181689d3f0a3405d86811d3b1c8c3164e9b82d605b454c8e998096029274bc423083e3a565cb8e4b173d3a4e06480cb06253a460608e8f81860c4a746c06505023a2e0d681f69d13065c0964e8780c201e2742c065050206b40fc4e83818603b4740c31d061d39fe2f685bd0b5a011c024853c9cfb007401881da9cf701241db4e7981ce01da73bc0ed05390c36043816886170c34066830a9cd7173c1ab84df08e117ae735869c8373173c25a85ea836f06dc0dc85c89ceb05540b7468b8e4e1a2a739c5e11ce3172c2f54e6f836600ca736c04d03bd1a5639486949cd71ca43444e698892117216ac12505a91b9e32886db8e421b6a327c6e70e52193a733c6d71ccb1ca43734e6389ba05e2730c6d70dc71ca43714e5d9cba1722346c7210d19397e22684d29cbb00b4017851e813b138c04e81789cb716f42d78e14844f09f41134e5984f608a272bc019005e0d9272ac06101da01ca729c0611ca30f1403c4e4f858603fc08c4e4d865e0f7a725c08b065e0f92724c28f1c8f198c39186809c8b1c4c31d4e43870a39062a585550b9106ce0d881b30b9138fe03383829c7b022c1f24e3b80c201ca378c7230de138e607d811a9c6f136c2094e3580c238ce1e180769c63160c2fb4e2f8ae615b42ee85ea9c5b018407680769c5701841de80769c530dcc713c42b1c4b1adc711c7230d99128e13c85a087bf022c1ef449d894616e424e4e218886030427b4e1f94da133c53a4e1d81160ca470e43a380ce0e8c1938384876f018407783b700e938761fa83de9c37115422b85c70b620b1470cc1d903a200ca70bc5bf0b62385627185f69c2709fc1154e1189b617da707c439019d114e22884530065) (ReplayFast.packedGroup 6 0x6840d3822f1545164e02c806b0332066c5558f9b15362a8454e80db0b2609b433187230d0218a41498fee8c5306640358a9d01b63e6c54d807f1542066c555826d02f6016433486f50c6a02ec332871f0ce618a406686671546069c17c82250b1e3e62333cf9b03322a6c03f8a9d01b60334062822b1fbe08c480a8a788b2701fc136817b019a031478686690cca1bd438f86350d4a02ec18182f9154608bc01883e5156210847cc406b82f6033402c85c10b6a048c09b8fe300d60bfc13682d105d6164c7da8fc901a63f2c333900314fa19947ef871f15b61a9480d4fc982f60b4413685931f6a01fc0668059200619a437a863501763f24497c421084a3fe2333c2d11f6a0bfc18c89270cce24ba80fc23104553ed67cd8aba8b273e6c55d8203040e0b44136817b019a016403f8add1f6a3fec0d382f906061a94353871f0e2619942c981f1202e2bc27a9c57516591846137805901ba3d4a035c0cd026e3f545778fe3203e18447cd8abb00d60b34570501f84122b827eac19b15c53aee1c2838d00e11c76393864b8e3a16a2308c26f1f9101ae02c80f51d762ba4267841f00fe048c0bd80c900d2400c33486f50c6a184431e864b0176049c0ae8f3f01be01ac55a8473090205ac5758ae71faa0eac0d18383063e004a75dc17b019a031472583e515ce00c4240822f024e2b6c31d82671d763a8a333c2d104da048c034866715694076118821e8ccf03d403f817b0182033402c901d15ce408457584ff09e611cc093863b0e26199c80f502182f60304066805901be105c05d86310e3e199480fd003040e0a7c56e501d80fe05ec02c8e4b09162ba427983d1079e13fc57580df017618b431887230e3e1b34332842b00de400a493c9270602259a80dc2f906054066066859e9f17033406281a1034e3e2a80ac0372029405e29f85a2a02b05b4049501396762bb4585501184d2097c5a0500f819a10742108b951752156e2ad85a2a01b15d45ce500b84e22cea804c13715d1401e1c98374a00b14fc0fc4ff5819a3dd2786c0cd018a3a8c0f48f0d15453e6e7fa8f9aa00703340628ea303d23c3456d5001826e2bba74bc4271d2d3fe65748e4b15cd3fd67fc8ff49fff180459d4ffd8e261a9a7fdcadb15da2b5a7dac0c1019a036c0698ad71f6a29f27fcc1951f97033409b8fca9fef0304066829e9f373a840c98aab019a3e6a7fac1931fe704dc5714ff1883e02ea7f7cb4105a22a9276dc2771ef93b3e00980bb1d9e181a33bc6f50ced2bee57d8b2901123b6a7f6c0fb1fd13f9e7f38ad495db06bc5764feb84e6167a7f4c063033212340974fe785f22cea359c71f0d653f961dc83648d831aac3604fe3826e2b627f0c17d15b13f7e042824304553c9679280ba9da30be405d8ed102b53f7605d8e238862388c3164fdb96520be45a04fd981123eaa576c089048208b255acaed15693a2607d80631d113f5e17c815a9fab036c0698add15ae3ca453e4fd39e92189a7e8c2f9043d3f3e0328e8a9f9b020410f4fa59f4a02ea7e3c273045d3e567e08fc7032606540668f9515c63f2e57786011f93167c5784f958326033409b8f9b1f293f1e7b28fc19f820c744dd4fc58aa60a0c2cd4fc3953604fc5684fc19f7a3efe0308f8e9f7b29447ddcac51f73050c55d4fb781d23ed6125829c9f433e8454d4fb38daa1aac3154fb1861e030414f4faf8cee1bd43144fad81d2092c14c4f29810a03a41258f288c2b185436a4fab836a09ec1174fa98cee004c37a86109f373a847cd4fa784ea07da109c2130cdb1a3c38c866c9d3b3a740cf4fa58e2618ca576caed153a05145274aed827e04ec5294ab5956a2bb409b8a72941f17bc28285b50b7e127c5508b25164611e45074fa380c2011403980ed06313e8609b8aba9f3f03040648b3e9f3b09e42cf4f9b832a2adc3008f998b3e2ae2745c2751d153e5e31a80ba9f2b2b1c7508aaa9f272aa47508ac48db31c9c36c4f91854a0aea7c7c0ed167d3e361f28b749f1708bc5964f8992de0c044974f87844a19cc38f86651f0b3c2c7c1c53f0b313e0615282b89eff2dd42108b7c9ef7021c7bd4f7d83260c4a7bdc22d045600b4066830c9ef306841164ea183223a827bbc08701fa05d40b3480b9016212a57fcac10aea2b32405c2891ed602bc7668ec70b7a16d457f82050416084457a8a5b008e3a0c4054aff85123dac0578ecd1d8e2c540ff820715fe29947bb8e8381823a0a7bbc0470b7a16d4405c0770766157c4054e1f9c3e29427bac5530b353dce2408f7181ea3be27b7c0fd1d7d3a6606080c51d313db67ab8ada9ed70a142cf4f699eca3cf27b3cae902fe2ac27b2c0fd06193cf679e8a9b02fa2a727b1c17b15b605f40bf8ac11d422a8a2c9c05d0c66199c05d859303e13d2e11080bb1d9e19c279dcf4b1e762a0a729c0471ca53d8603080ef078601ea7afc3af00f539e62128421083601847a08f1d15262e641d780431cf13d7609b8ab09eb704dc5574f599666392c5984f57826e2a8a7aac05d04ca3d4e05d86058c5a181434082929dcf022413e822b04623b9a7a8c3e11e820f9c01b80949e9f069c2a181f09e9b017475181ef0a862cc27a5c239046a2bda7a4c71f0c353af60318ebc9e8f29b47258a6a9ca301840228e509e8b15d458e4f438842109458e8e4b16353be602d80bb1df2)) (q (ReplayFast.packedGroup 6 0x4dc8014aad91ba40bc09b88dd204601ac06680c9018a2adc2678ab107ca40141948aac91bb2a3c8118fcb1f3601ac7ec88d302f60164091819720062cb45be826b017618bc39286c5207223745ba50399f3601ac7ec88d3204605ec02c8a8f1f962df4596826b0176033406480c51f1b0f94802832916e105460a88f8ca06f09ac5518b39090216445034f8d9f1a40ce0cb9031a05e04dc554c143155140be570813d15393e360b58a8f20463f2c4dd8f9b00d63f64469817b00b22cb45be8ae304d605b405d8a8d0c5e3ca474c8725160208c430386711f192a3e8118fcb1f3601ac7ec88d302f6016480580bb151e40868118fcb00d63e6c06680c9018a40b41f2900506522b22547c06b1fb23f2c8108a8f1f3601ac7ec88d3204605ec02c8fcb201602ec31787250ce219144dd80c1019a0be40ad800d043e08c414e502788562a561f383e0951f40cc0b590271f3601ac7ec88d3204605ec02c8fcb201602ec31987130d4e18bc39286710c8a0304062903905f240bc0b09037001e0034547821f046202948188397152940e60b590271f3601ac7ec88d3204605ec02c8fcb201602ec31687230d9a03040628b3515b60e5c0b68a830096029c1f3842aa06701ac7ec8f9b11a63f2c805902302f6016405d862f0e4a19c40aa86330e261a9c817903702d640cc0cc8f9b00d63f64469903b026e29f456d903915ad40ee5518a79153e40e674c901d834a407281bc16d15b62b5c0d28237043d40ce7e590231f3601ac7ec88d302f6016480580bb0c661c4c3538155205e05ac17f819d206e05b42d685c101f62a3c1628118951f01ac7ec8fcb2016408c7cd88d302f603340648053009640cc547503780d63f647e5900b05fe408c7cd88d302f6033406480c515e22b6c57790330c222b9419483e4a05f01ac7ec900b02f6033406481ad205d409e0358fd91f96409c810cb3b20422b6a813cfcb204e40b47cd806b1fb2234c811817b00b2402c05d862f0e4a19c417c9039043e08c481b50399f96409c81682f91f3601ac7ec88d3204605ec02c900b017618cc38986a7019a03240d08fd9201640be81781f6a06f26ec81ac0c1019a0a72818cf9b00d63f64469902302f601647e5900b017618cc38986a70c621c7c35d80cd019240c2819c059017618cc38986a70c621c7c35d8393064240c61ba853f03fa40be1638302a05b01ac7ec8f9b20573e54814caff15a90f6e2ba83da9eaf01ac7ec8f56a01709a48055027a0463f2c7cd806b1fb2234c0bd80cd0192031402c83e107ca0fd475983e7204e2cec5978271200a02ea813d0231f3601ac7ec88d302f60334064805904d202ec8028ac9151e00dc7938ae4a00b18c438f86bb063e00c402c8393200a0dd2811cfcb084a108c5d481991d873b0c5784ff587ca2cca4ddc06b1376408c5a08ff5015d206e0b6881aa04b09a417c800f002205841e98224a04726ec0358ff516ae2b743008b55033204dc55249bb80d63fd44dd4f1780b23c5a4ddc9bb00d602bc571806b1fb202bc7e489bb1f36234c0bd805915e224bc05d863115762b6c18c871f05f225bc35d8575125e031402c858915d2392c1f28ae7063e0ca41ba839315c940567258b9c9f1b01ac7ec8b2d1f36234c0628059007206940098221063e15d47c649bb80d603342cf80af06323f6480a89711376086c59d8b2d2043180459c8f5783323d5a80ac06b1fb203342cf80af1f920c647cd817b00b2234c14889711376163c7f38b7ca00f04dc5554f1d9e3a2e5c20e8b9ea0072dec0cc8aaa9ff318b405d4fef9d662dd27f1c2f911853f2e7fa806a9f9340441318b2c80d703342cf806a9f6b0be44b44f9991a62b040d385929deb107c2118ef49e1b15445a44b6f85f226022c5c41f08462dd47258b7280d701ac0cb858b0c5318a41378271162d18a6593826d16f9162e2c58af102862dba2c5c62900d6065c2c58f9b0bf62c945bd8ad31e1a2ce417c8f9908421094343c68717393e667868b39034e3e6c569807f02f6031402c80bb0c5e18c4392871f0ce21aec1128575173a392c1f28b95063e0ca42a19007170d3c367cd8ad300fe05ec06680c9018a01641178031034206bc1f28b09173a080c01c84210b2602ec29f85430c5a2e543918eba851f08c41474ebb8c2e3aea753c60116591a962a190068ccf0e5c21546118c222b8a31ac575130918a603581970b163e6c06680db01ba034c06f8abb15c62bbc5788add14fa2bac7ef8eb315b6184657482f90aea133c4c245939d4e07aa035c06b019a3e64035858b0bf62ada2c5c06b1f3617042da819b03320bac5558a9b1542162c1038203154a2a7c5768aa305f2406455c859303ce162448e459380d60664550858b040e2a9480c8f9b1536066c5558203153e2bb455182f90c5201fc1368a9d01b605ec02c8593157216f42da8225131a19c42af87251c9618bc55884210175164e0cc806b1542162c1038aa520323e6c54d819b1556080c54f8aed15460be44c785bd0b6a2ae42af85751c962ac22c5c06b03322a843148f9b153601fc0cd8aab04da2a7406d85c10b6a0bac0bd80cd00b2164c0f5853f0b16168c5528ab90a862abc7258ab1084202ec316862f0e461c9431186710cce2a8c17c85750449162e7cd8a9b00fe2aac0bd828906323e2480c8ab90b161842314c0cd018a) (ReplayFast.packedGroup 6 0x164a801c05917322d2c58e80df0832069c10390019f06164a0acc59f04fe032c267818902b13ea6044822f00463ea27faca9304ae3fce11a8fe29f5317b4044822b045e033c0d78ff29d170dcc305c473025d05667458f58803f0564800815502ae01fc02c801f0c1610a42cf825d04f20a1413f8223165a162c5a080d3006e08d476bcf2501253ac601280ce8c17007c03f85ef0bda182c04583e107ca0f9c1948413011a167c12e828504463b5c54746258466202a305c4cf02b2087680483ca803f133c17c8fa90046007c01280cb045e3fd20acc159043a3dac5bd421d85f23a6c59c415980c63ea40ac8f6b151d05660318fa9099e05640aa815700fe016421190031d6210a47b5822316ea034c01b808b07c20f941f3831f012a189c312871f0e4a182c3178013043a02ea758c157099e018c7d48423200601fc2f785ed1d62022c1f083e507ce0ca4209808d0b3e09741428f5704453ac6035805916ea2e6414280df06262d8c16382dd163a099c0d382091d6202ea801ce9b1ed62cb27d4c2f91f523a6c46e4ff381d6096a7f7c08904fe3f2e117803107c93ea617c81571d17108c267807f00b23a2c2148e9b16662b6c059808b07c2036c01b83e71e4e3e6e12e859e9d3709fc2cf4e8b8846133c03f806b0bde17b4745808b07c20f941f380310652104c0468e9b1eae02cc13f822e9eaf01fc76bc0df072e3b5a74dc25d04c6033c11780e916513a2e02c8ae916662e6406d80891f5609fc1178397163a06bc1368b050176080c01c81518c623d24038406b819a3e6c0a880d301be01ac53d8acf1d66167c8164ae59752120455c4ad7952e3acc5d0461195323acc5d1422396f62ddc54684cf1fdd02ce59c8a83166a133c7598b3280d7054406d806b032e40ba035c15101b6034c53e80df15d63acc574806b1fb22b6c80c8af10aea2b8c05982f90646261457283cd080225ea059c15101b6034c53e80df15d63acc574806b1fb22b6c80c8af10aea037456e80b31f36234c06485c10b6a2b8c30882f915de066454e80f504462b5c1728e8a8447016401c81a51f5208920a8c06b1f3603340a882231596392c2ad902c955b2ae45be80f513770be40b04223844605447cd806b1fb2234c0bd80cd00b2400c0cd81991dde3f2c4dd8aad1c963d5c7f986450e4a18bc74d80ba9fe705740af80f505f22aaa4ddcfcb200606640cd822302a240344dd8e991c963a6e7ad8f7f05f226142c7813715e13a665cb8ae71e3a106c0b68f40937740347e580cd00d60544801819b1dde066411189bb1f363f64469817b0182016405d862f0e4a191433886c51d363a64725900f01ea058417c8ff2a01f2aac558902507b53a665b982f91d3140367ab900382a201ac7ec80cd1f96400c77781972071400e7e5806b1376054480782231f363f64469817b00b202ec819862f0e4a1b14338864511a605ec801815f02ba003c7ae82f916e62df472583db16e9400e0bd80c1018a05ac7ae8e9b20062dcc5718e4b02da2dd4546857500960f641f380a6a0070be474c89851c963f5e300900c9d372bc45be8e9b05f208c40b0800d043d3d765968fff16712aa631b80ba87972adc2678ab08447054403580cd1552066c0cc8eef04462ab4725855b1eb604dc1e54f5b957210845584aad83322ab2778cfd91662156c8104eef9dde09a41358b730ab62df2777cfd9165a2cc42ad900a8447088c5548199033605447cd806b1fb2234c0bd80cd00b202ec31787250c8a19c47778e4b0ab63d5c7ad815b001a03d41128ef115713d6e5548f570336139c17c900315c53d5e0358fd91eae2b6a777caaf16622dcc07a8fd684472aa40cc8f5b1f96088c1e5c92f15e1088e0358fd902a240844dd8f9b11a6030402c816d0446106c2108f411eb9088e0b680b902a6055474a8e9b153210541e883cb0462092c5d1897b04462c2c777867320471c7c30550219eb2108459d4f5b9552066c0358fd91f963d6c80ed00b207d3d6e55481991f9605540b5815113763e6c0358fd911a605ec06080c500b202ec31787250c8a19c43628f5b1d32392c80e8af11faa2ba4812857507ae088c1f38091046202ac53e501d82aa05ac0cc89bb1f3601ac7ec88d302da04dc53c8f2920753a660b58ae702da2a447948e99203a2c0a7adc06b1fb23db2554caa91eb640068008ab69eb72aa42678aad1c963d745744aad82a23d6c5734aa980d605448078fd911ba3e6c469817b00b2065c54782f904d202ec556862f0e4a19143388fcb02b600341128aa9172a2ea4725900c95530544554500f819a167c74b8b95201e4052556c16b00d63f640a888dd032e2a3c13482f91f36234c0bd8059017618bc39286711f962ab45ca8ba915de392c0b68b9d152e15d474c823104452ab65478aa9899e180474a4a8f96e62dec72584cf16e923767ac84cf167105467cd806b1fb2234c0bd80591f96408c0a88ad51582408413580ba82a30544556898682a3054446e8a8f20463f2c7cd806b1fb2234c0bd8059155a2aa405d904106de16d42df84a5033a40dc7664aa991ba3e6c0358fd911a605ec31787250c8a057407a8aa915392ab646e8a8f20463f2c7cd806b1fb2234c0bd8059155a02ec81e9041833640fe596826b16f940f60358fd91f36067481ccecd04d63db2556ca8f155a139c0cd8fd52007))) (q (q (ReplayFast.packedGroup 6 0x2e54212806b00b216f42da8b250abe069c2a181f10f1a0de416382d108e604cc55b4fdf9c962e541c98397170e38745d04b0b964a2ea42de85b5172a157c339c54313190f8e1398fde803f007c1e6cb6d02862bba111c17d15dd05665858093079a02ce0a98012803f007c035815901660f8c802867301b6034c06f822305023ffc05746738166007c0ac83e3200a2374135808b1d2e062403f8059017618b431887230e3e188c36686bb201a02bc5a08a8f0ce62a54111500d803e3a5c03f8189016605641f1900511ba09ac02c80bb0c621c7c35d862d0e461b3403582751e3640347ff814316cd40be02c902d817618b439186cd072e10c2802c18900fe401413a903b200a09d48175005a05a09a4802902f8c023a5c1348059017618c438f86bb0c5a1c8c36686231c962e5c5ab86730116184454ac235152a2c2a802c60100d63c6c74b8059017618c438f86bb0c5a1c8c3668e4b172e19cc5d14f87807201c2352c31f07c90f8e0ac801f07c6401435280dd01a6037c1118277206d1a9600f815901660f8c80288dd01160f94194831f04ba392c74b818900fe016405d862d0c621c8c38f86170d761a9413b8f872072150c5888b19162a00ec1c9821100e11a9600f88dd00b22a3c58b86a516e1401604583e506520c7c12e8e4b1d2e062403f8059200a02ec816c0d301be180430850058c0218c438f86bb1d2e01645cb8b89072613a41b943e382b201ac1f180db01ba037c81b8fff9e362baa1f1c0b3003e0f8c46e826b02b2392c74b818900fe016405d862d0c621c8c38f86cd200a3e1c33286bb04d6022c03586731ffe38741f083e5004a0c7c0679033086e162451e4f8791ba2c6c7c38b48a00b007c74b807f031202cc1f188dd04d6016405d86310e3e199435d862d0e461b340ac8e4b00d63c6c802900d9c9619cc573814316bd40167ff8b8c9e37022c78d4fff84d601ac02c8b1f16ee069c2a18313058e07c21f1c01f02b202cc0c4807f05f218041f14f57865203a420943e387c6034c06f861087c72c9c0d382691c96022c74b8059017618b431786310e461c9438f86170d9a19c435d821f1eae2d5c801823506522a641fd83e29eaf392c5cb808b1d2e01ac3398ba31e3703c4758ceb107c919ce02c8397011613a41b9842b063e0f9c1f140b380d602cc3398fd9165a0a0418982dd1ed919ce00f80b311ba05640458e97031201fc3398f1b04ba09f413983e5151e2c5c5a083290a860374103902d16e13c6e339815916fb022c7e548dd9d9a2df2339c0b302b2392c00f8e97031201fc02c8b3b161a2cb413788dd201a3c6c33948dd803e2cec586826f01662cb446e8159011609dc1f083e507ce0ca47ab902e8ce71994137806b06260b1c7a68209165502ce0ac808b003e3a5c0c4807f00b217b4339825d07c20f941f38031003a0c7c1948fff1fb209d446e8b2f16523d5c01d839301ba02cc05d808d0c5a095c39186230d5e025c1a38f3b0a42077a7ffc1590ce609747ff8273200a40ee06e80df206f40dc7598b4ea00b007c0ac8e4b01160f941948e97031201fc02c80bb0c5a1c8c30b8601200701645938b9716ae2e24103803b072601c27ffc01f1ffd19ce0ac808b003e3a5c0c4807f00b2403433980651fb2237480580bb20063874597900507c9400e7ec900b0116400c59a500d811601ac06880d301be02cc1178023019d19ce00f82ff0c52056474b818900fe016405d862d0e46188c3008672961700dc04b4673811601fc0358b3b045608bc1188031035e0f8c58583e71c5200e404b8a9882b3133c00f8e97031201fc5cf81590ce62dd4140827720764032339c4cf003e054210ec4730265056600f84cf173e3a5c0c4807f00d601643398b3304d618045ba8313207602ec318871f0cca08740ac503b81b62ba2339c01f099e2e7c74b818900fe19cc06e80d316963f7c549500d963a2d2c7c3c2071ea93aee103829282b309ac0358b1d0c022dd418982c702b119ce02c80891f5608bc58e8023006206840d7826f160a02ec10180390c5a164c391853f1d763ce210ec2dd0439056602c8ea304122d8a0a8c601173d007e03f8059003e05647c3808b1c963fbc1f28b9516720ca45c3803b072605445d08eb3152e034c2cf825d04f20a0c5aa8b25046a069c103821f00e23d24339415180fe016406f84170b3e097413c8283050a2d545928b7b040e061c0a84f8782b2007c03f8059173a167c12e827905060a1413f8b55164a2dec59c80dd034e081c0c3900d07a23e1a806c05920010fd620a8059064a0fd2275c05907eb0e5c1ba415982b210a42cf827f050609e412e80c7099e062403f900d1c960f8475983f507ca0c7c817903700b2166429f9039163613ac5a4503980b2108c78d9032a06f03740698a86a067016435d866506ea0e4c58c8b45034e081c0f5502f899e062403f805901662ca47ac8b0d165e034c01b8423040e40ba806c27f050609e412e805916662d2c58e80dd09d7081c0d385990a7e13ac2c941598b3e0a1412e80c7099e05645478b7516ee400e1f083e71ead05662cf828304f2097406384cf031201fc0ac90031c960f841f283e706523e0c806502f872605460a880baa01b062403f900d163e2d3c5c68b81040e0374211902d87263c5a806c18900fe016406f84191eae2c6c5a481a7040e) (ReplayFast.packedGroup 6 0x2cc134807f030e016405d862d0e461b34318871f0d76199c5bf803b0c5e1c943038623034e1a940098aaf02a612347a88b91074210aa333c0590cce0dcc1cc8393170a13fc5c041ef803e01ac0f784fb173640fc5c58eff09162b5c558455b8506156a81fc01f016607bc5cd82f908420f4481f8fc5201140fe03582ff0b8216d48058f9d1e3a2cdc5938eff05a20bac48e500b85fe0c644b74b9b80d613dc20e8417173213fc5748145173507be2fe81ee95af04fc5cd41ef83de007c8048fc515ad402603584fb172e2cdc245813f174d3f4e13a859e95af007c03584fb08e602cc134807f030e0be414781a70d4a2cdc56b8f879d861662786cf3115653b0e02c853f0b26081c7864ad784f22b5a59bcb971dfe2ae2352c18700fe1a9256bc2ff00d617042da859f172e019c77f8a7f05d62ae4168877883df17f40f7428787320e5c5cd84ff173107be14381ef1f8a2e7a0f7c0b304d201fc0c38059017618c438f86bb0c5e1c943388645003e01ac8128ad7050613ec27b847306e60e641cb81ee850f2cdc059826900fe061c02c80bb0c621c7c3328287173e2c745a58b19840e3e12143c0b304d201fc0c38059017618c438f86bb0c5e1c943388645042e0bfc00f806b204a2c6434184fb050e11cc7c1837a95af02cc134807f030e016405d86310e3e1aec31787250ce2191400f806b204a2b5c3414b37966e3e745cf4b37816609a403f818700b202ec318871f0d7618bc39286710c8a007c035902516321a0c27d84f704f211cc5d1837309fe2c8e1cc8ba6963301ac02c8ad7872e40fa341c06b00b213ec27b847306e60dec1cc853f0b4607be5d184ff174d02ce0c3801f00fe02cc1e4808b1c960f841f283e700620ca40f788251f563fbc117822d04e608c456b8e9516362d245bf841b040e00ec7a0868320892b5e7258425082e2e24308900300763f4c04b482581160f94194806b09ee0f841e482ff029a17bc7ac8b2f084a105c1c98b3b166a3acc2cf8435150605e413c8adb063205b441241ef80d613ec239808b07ca0ca418f80250062392c17f805903de3eac7f7822f0c5209cc05d862d0c621c8c38f86170d76400c56b904716352b5e02c837306f60e4c2a18b1883df022c1f2831f079201647ac81ef0d761c7c31880bb04ba167c80540b3803e01ac78b8ec301663c742108eff20123d6a059cec304e2061c00f807f00d6016405d86310e3e1aec0598fd91666087454fcb311dfe2a8c27d848b027e2cda10ecfd9064a07be035805909f613dc239837307320e5c56b40b39d8609c40c3801f208202cc0f7801f030e01fc10e828f80d62c6c77f8aa109f6122c09f8b22843b02241388059017618b4391868100d6087406584fb208e3bfc2459049040e2a7c147822c953f18c438f86650c5a1c8c30b8059006206840d781eb03d214fc1688385153e0e347c3504996a604fc5525047811218c438f86650c5a1c8c340827100d601645a48207208a08c4116802d034207a416382d1025a2aba822c27105190876044806b0bde08ac118821d09f613dc7d4903d8916142a10ec62d0e461a041388b49040e0a320f7c08904e201fc0c38059017618c438f86650d7601ac1b7903d163a3ce45a5820703d607bc0d08011058e0b44117837b1562032c10e503d80fe016405d86310e3e1aec035832502b213ec27b847306e60e641cb8b05964613fc58f4159864a016405d86310e3e1aec035903c8167022403f80590176007c035827315da0f8c115822f0462008c0d080b314fe05645c54a7f8bde13ec27b80cf091603c428541598c5e1c94303862d0e46188c03f805916062a4401c8158816701fc02c80bb0c5e1c94303862d0e46188c53f8039160a2c74540832501652c1602c85430406164a53fc62f0e4a181c31687230c4601fc02c8b0514fe0c9401b80b38166024a820c27100fe061c02c80bb0c621c7c35d806b16662c348208b311dfe4114551504180d60164192903d8a8640f41bd4ec3803e3c5c0358b9f20823c7477f8ec2a0832cec0448fab164e0bfc314818700fe01ac02c80bb0c621c7c35d9041172e3bfc55c904589f603d416884731df14106035832520820e641cb8ba71746410e27f84f6a08301ac02c903f86e640f623984faa07718c438f8665167602247d58b2705fe18a40358059202609cc10181a3045e07a4011802d058e0b440968ab89e2f3f1403584fb1f3a403478b90371dfe122c8029039966e04fc5515037a0663a6c5985033883a1e32806c26304da2c4278bc06b1f3a061c03f8059017618c438f86bb0cca3c5c8068b311fbe09fc80b500d89f611cc0c3807f1dfe401458686a51545401613f85510b453f7e02c8b1b16622d24044827f045e081c0d081ea9e2f01ac27d847309ee01643c6832506f60dcc29f8399072e168c13f8ad7966a13fc59b478d9d362cca352c0f505a23be2112c6a500fe061c17c82248d4b034c06f8ad6844b2ea41358fdf1c962e542128059017618c438f86bb0cca1e341128b550d4a2e1e2c489908d4b016405d86310e3e1aec31787250ce23c5c1ba820d00220c84584821f170e06b429d80550462077a112ce4b1fbe2ea45ca842504d6016405d86310e3e1aec332878d00ca18bc392867100d609d478d8ba10d4a13ac29f81f90342162411246a581161a923c6cba904d6)) (q (ReplayFast.packedGroup 6 0x1c4598820315da2c0a7bac07f00b2105c1cb8f9d0c523dd45bd81891fb93dd67ce8629082e01fc02c818720593dc658683e315013d56045902690c710a42f78507003e2dbc81d480d86de0dcc1bc831f064a38f479c8b9e8167061c00f807f001e0c940b082f90f19007e03580b3003e034406d80dd01a62b8c56e814f94fa09dc0428fe0803f218c00f880d05023dd4057401f90c63dc40a7801f00d613dc27d806904ea203418982dd1eaa13fc55a4f558bde40f45c648639ee2053c00f806b09ee139c034886320a63d54828c4ff20a23bfc55a4f5580fe01ac58f8b4f171a3c341038e4b030a2e642108f54a0a720340a7801f00d613dc27d85c10b6a3ffc13b84ff06260b9c24c905195ce05145c848638166218c46e504f9ed623727b8d04f1f8a3dc4057880c9ee302cc00f806b09f613dc0a7904f1f8a237420d8fd9085211cc03f85ef04ea203418982c705ba411c285848b16622abc1358f70a09f10a40a7801f00d613dc27d80b30bde218c46e880d1ffe40f4826c5bd0b6a2c6c5a4855f040e38a27ffc4f709f617bc2e085b504ee0c4c285848d05cd218e7b5880d829e007c03584fb016618de5b98eff09162aac09f8b78829f007c03584f70166053c31b880d1f8a02bc825814515c5203631b814f06de02cc00f807f00b216f42da880d11ba157c2128b0512f61aec38f8631017605f40ab8add15b2150c1038862901b18dc00f806b09ee02cc826814f0c6e3e6c7ff841d003e01ac27b80b3029a17bc2f6859f018e0a1413f8b7716822dd45968eb307c22a3412b817915c610d40b6823510193ffe31b801f00d613dc0598fff209b0e647b5904b96ee13fc5bc4fff829e007c03584fb08e601fc02c8fff017618b431887230e3e185c35d8373063e001c1928e3d00e22d2c1038b1c9fff02cc0be859f050a2b8a31bc14f003e01ac27d8473016601fc02c8417072e3ffc7ec8fc511ba02bc596826b08621b4436a871f0d561aec31b83790176055c5c34fff872e105c0a7801f00d613ec23980b300fe01645c088dd12f63ffc0ab902c9fff2e1c8254b81872e105c02c859f04ba0a1413f8b2d162e2d040d3820710420dcc18f83251c7a2dd2410c6bf0dea19a47c181ea829f0dbc00f806b09ee13ec059807f00b216d42df814f15ae09d44108fd311ba3c7481f826b208e02ec5c08b751ffe2e625c0c5751701411e0a6817d1e7a2b8c822c2dd06252e06192827500ca11cc03580590bde18bc31887250e3e1b1435d83d706e60dec1f3838d072614fc0fc801b005200c430880f10a162e042588364a07f3f6427b84fb0b6a16fc59a8b2d1fff13fc18982dd094120860a7827500d6007c27b8ad71fb213ec23980b300fe105c2cf88dd10422dd4599831304d62ba416382dd02fa3dc4558482180b2007c03584fb08e60e5c20b903e87bb14fc823414f8166007c03f806b00b23e7446e842507ba411458286bb0e3e18c405d817d029e2ba4571843384ee3ffa0a7c0b31f3a2374212807f00d60f748228059003e2c1435d871f0c6202ec0a7815702fa1adc3918623029a17bc1e4843303de023401b8095079e05e44104b05884a0dbc03584fb08e613dc02c8b05063e0c9471e8f39050e0de2822c25d04d609bc3148b0d163e02240788fe19d8e033a582c42500d613ec23984f700b20dcc1bd83990a862c121eec0b31f3a2374212801f00d613ec239807f00b20e5c82283dd209e150c826826b1fc202ea827c059003e01ac27d847301663e7446e8397209541361b78f390a86022c1f28b0d00623f1a825c425208f402c1bc43dd884a0dbc31686310e461c7c36686bb08560dcc1bc83e7063e0f7479c5045872e02cc7ce88dd084a007c03584fb08e6016481fc32506e6402e35b87230d9a10c2714c8af0b1222c24bdc26504de2c424bcc5ef0bda02341f5840f101325ec2c489788167007c03585c10b6a0bfc05980d101b6037406980df15ba07bc17c8a7d010a20243088f4115d22b9c56c8eff1f3a0bac54e8af1170b0b44411c5751239202605980db01a6037c53e808501ba2b740f782f901a201ac30884331d662baa308c06504ea033a219c36f0b7a16d47ce855f15d22bc456c85750ce507be56d83e314f9054e59d83e3153102ce00f806b01660be40f783c909ee054c308843315ae3f14805858f1d29186e20d8fc51d2910ce04583e50652392c5bf83e107ce085c0a685ef0bda2c6c4118f9d169210cc7a0808d046a095c573817902da2022219c207007601641ce80710c361c7c36884329047392c1e4814d0bde3a5420d8f41011a3a640bc88228c23054c00f81ef01660be41348425082e18447e2866781160f94194831f005e009403584f707c20be47ce866709fe10d44bb881b87320e4c5c2466784d201fc0358059163e2d3c5c081a7040e00ec1c980710c2e1c8c301866300263a8c07a82c7025a2aca308c08b003e0f94194806b09ee0f8403f814d0bde2e24714861117460e4c21a8af102f2206a0a9c01f00d607bc27b84fb08e6022c1f28329063e0f841f38e4b016609a40c3807f00b202ec31686310e461c7c31186cd0d76199c5bf803b02a60a3c56b8b491ea23d0411a80969ea30e742154ad781160f94194802507c217b413a8f1b019e03a471b415383de022c00f83e50652392c03584f707c20f9c18f84fb08e6) (ReplayFast.packedGroup 6 0x237421083cd01e2033c2c787d88e6f3a5c00f806b0c6a0be4591878b14fd1a0e143827506de107421183cd1e363e7478e43cd97422e6456b84f6850f105c20d84151c463a5427b855b15ae2e2a10ec22304ea01ac5118863044609d47ec8065003e053403585ef043a0c4c16e859f1d9a3db414380f11e36033c04287d902f215d439b8ae902da2a4a143caeb026e2aca10ec21d10c6088c13a8fd900ca007c035859f079a2ab45bf8286879b2ddc46e80f11e362d8c06742879d4e2cea10ec863044609d400f807f00d60dbc10e82ff06260b1c16e859f1d9a1a0c07a8287079a13ec81f847304d63be22c8c59101750a1e1b785b50b7e139c25282868d070874111806b04ea0c4c16e88631fb2007c03f805915662a8c78d826b156202ec5708591a0a618ba143c07f01ea120450385911df10876431822304ea3f6400f807f00d601642cf901d017618bc31887250e3e1b1435d8b6716be26ec11284f715ae0874143832515c21a0a5afc07f00b2088c7ec827510c6167c80e80bb00ca007c0358b5f16ff0be43c58601019e03c45d14b67965a2ddc46e8f1b15c22dd25afc6012075218e111827500d6288c431822300d609d45af4863844609d4032801f00d62d9c4318fc5155a23745bd8b731c9629fc5b1c97516e92ab613a8fd900ca007c035863509f613dc8048ad7155a0be44c2878b0aea29fc5c54aad9662126424590388c6b2e5459c8ba91c960be431a8b9c90c701fc02c822304ea2d9c77780bb16c6218c5564b6784463f6400f807f00d601641cb8b6716c6407405d862f0e4a1b144dd8b2d11ba2dec57084f715ae2dd24ddc6310e3e1aec31787250d8a19141118fd9003e01fc0358059044a13ec27b847315ae0dcc10e800f1375089600f807f17522ce41128ae117392d9e11182751fb2019400f807f00b22d8c80e80bb0c5e1c943628863165a23745708b7501163e32431c4e70c02218a5b1cfd304452d7e18982dd20612b8619283da9447061c823421d8c621c7c35d8fd9043a2cca3ebc18703122dea31bc6310e3e1aec31787250c8a0fd427580b316e9088e03585c10b6a18dc13b831305ce088c3eb8f9d04ee3b3474b842508423cc478d8f1d1dfe2e723ebc429082e3ffc71142238c6e09dc0358ec7003e2b841118b1f01e23c6c7ce80cf163a3b3404487d90aea2c32111cae10c6e09dc0358ec70b6a170418982e7003e16f45c88ecd144605f41118aeb09f612640788ae70abe033c2a187d6944718dc00f8ae117223b3413b806b1d8e01fc5bf8a2316be2d9c72580f116c6033c04487d90aea2caa5c8c2770b3d2dfe570863704ee01ac763801f00fe16f42da836f1f3a3b342af8a230a862d9c3eb8b0381e2033a570c63700d6007c2f784291ffe141c5134a2380b209bc05d86310e3e19940a1806b04ee0c4c163805915c208240f48ea303463fea406c4290bde141c51285891445088e0c482228c6f18dc00f806b16062dec5718f9d101a2dcc77f9006960718dc7ce8aad8bf623724bac0891ea61f62406c8dd162e16f42da836f160518de31b801f00d617042da880d155a3e744ba8b231c963bfc1758f5b20123d0c168858f12a12c8e03584f7003e05342f78f1d171a022c1f08eb31c3a13fc21a817916fe3a645c8839f105525d603584f7003e05341b784251e3a2e8c04583e11e36387427f843504e6206c7f38974955b3e7474b8ba9084a108480a9058901b061c31b807f00b22ab47ce8629017618c438f86bb101a2c141478aad0c6e061c03f805900d63e7431480bb0c621c7c35d880d160a13dc27d847309ce01a435290511e19203603584fb08e613dc02c8ba3201213fc591880c9607157c5574aad9f3a3f8431b8f9d0c52007c556836f1c96402c58182f91fae2612581c06700d618045d08b3901e22c0a812c38d0885402e0c3807f00b202ec31787250d8a19c4322801f174640ec74a80f105f2069c81283d50f16057c10f83e7012205ac11880ab15312ab600f85bd0b6a157c82c8aad155f150c5174aad8bfe2ea231bd03d155e2ab403584fb1f3a11cc31b839720163dd2829c7250d892abe557903d882e106c20a8f9d1d292abe556842900d617bc27d84f71f3a18a481e8aae9607022413980ce955f01ac27d84731f3a01fc0c38059017618c438f86bb1eea18bc39286c50ce2191431687230d9a185c58d8b970d4a2abc2468b91074210ac1f38b031716409e04583e09607007c03f8b0307d60f6c54883e316613dd602c839710192ab6214801f00fe01647ba8e23155a2dec58b8b730312019c7258b751f3a18a446e80bb0c5a18bc39187250c2e19143629055063e0044829838d20b9388e20c84150d0d2ab67ba8f9d0c5241647f08e4b00fe061c02c80bb0c5e1c94362801f1c460e8482f902720b6061c03f801f0c5e1c9432282f902c203cc033806b155a2e9c248812ea0bf0e34033807f030e016418f801120bb0e1429f806f0b25416e1ed902ca04f18bc39286c5003e01fc813903aa0b32e543008b96a0af016405d862d0e46185c03880050b2541561ed83d5165a0fac1f18a8ca0a7392c5ba801f00fe01642f785ed063e001c007832300e205745b8820302d62c041d3853b00aa3ca42078366a05b18045ce50278c022e7459c83d507c60fac54b4fe1964a18045934b03830e01fc02c8007204a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc07c807f00b218a405d86310e3e1aec1e68b27160a15163008b24879b007c10e800301660a1c2da85bd06de157c07c807f00b218a405d86310e3e1994112806b040e15147d480c30b6a16f41b7855f003e2abc00f821d00060a1c1b7807f00b202ec31787250d8a18b43918617200638745cf8325076a0f322a2c36f16763d342a1830113050a1e2da85bd06de157c58f8aaf174502ce07c821d00fe02cc14390110ab6186c2a28b168c3701fc02c80bb0c5e1c943388645044a087400f82f90f1605840af800d02d6087c118823504663e1c30d455b800603e403f821d050e40440598545163d0a1e07c80b3050e2dcc8028b2c850f0a1c07c80b3044a087403f805904c602ec318871f0cca156c7ac8b0d13760e3403f8059017618bc39286c5043a007c2cf859901863b0c305c43f00223ada07cc18702fa2b8a059c0b301f208748088225003e01fc02c80bb0c5e1c9432286710c162c5c17c878b02c2057c006816b043e08c411a82330c372a047958af48c1718c438f866500b22c6207cc2250006007c58f80f916ed02ce112801f00fe01641438e9b1f362cb40c380bb137618bc1c683930e4a2cbc32286c51c3a02cc2cf878d01860f361ea83e7087d0a1e1128003163e2cd45bb826d011209fc11581870462281a112c003043a007c0358b4f044a0a1c5ab83cd16922a2c2bb8b290aea227c1d6806f13a115de13e8fa8879b02bc5888b570b7a16d42f6836f0a86157c5168983113a080c1e682170aea086c5a588d11d66095a1e6cb2904fa2bea143cf6b044b08741e6860b043a2d040c3807f00b20f345ab8271017618c438f86bb0c5e1c943628003169e01ac2bb8fd916520a1c3418399044a410c5a9457796ae2c143c443cd9f8a08745a0818700fe016480680bb0c5e1c9432283cd169215dc2ff8b54879b08745a08187003e01fc74d8b291fb60a1c0b0815f07320e4c079816b16a62d14029846d0235000e10e801f00d617042da8003082e106c20a8e231d2a186c7b58a8b079a392c77f8b75163a18d478b43cd8836105c20a8e951c46007c58d8b731716081c7f783cd104918d61758ab104470be4168891881f3081c1e64003843a007c07c8003015e088c45083dd8422081c58a42238446087407c8003015e3b34826863700fe0534035805916220f7405d81890ec23bfc5aa43dd80d60164318871f0cca0f74594808904fa08bc1898afb03420b1c10181e887bb392c5a5801f10c5000e07c8223003e01ac0018fd912f60f7430089870c6a0be454f43dd81f2000c7ec801f044625ec0a68726800703e4111801f00d61c740018187030a0f743eb400381f218a43258223003e01fc02c800311ba2c5c4bd8737040e022429f83839d3e164c1188f78800703e4314807f00b202ec31687230d02192c11180030c020a4c103828f1649000e3ec808901f218a403f8059017618b43918617003e088c325871d00ce3a545938207000601c41c683a1073a2e9c5c48327070611cc24886a51571000e03f8059017618bc39286c50c8a007c01a8007000600dc1ea815d140e2a641f3816b046202b23ecc0f90c5201fc02c80bb0c5e1c9436286710c8a007c111871d1c9601ac3ec84fb051e4024820849908e61a94807497b91ba2dcc5968e4b12f5281e03f8059040e3a7a3ecc0f90446007c0a686350c021c9e7f387d88e3b16f42da8a07172d192e10e80f90446182e5a08b4916ae182c2bbc06b09f61264245904881f33dac7e2822300d603e40c381850fae2dcc1eeceff155503e611183dd043a01fc07c8b73162e40141308b2d0a8b069c7c340f984460f742c3821d003e01fc02c8263017618bc39286450aee0be44c28161001a03e407b864b1306144c2ea85450e0b1c74382464b8aa23b0c58d4577843a01fc02c822307ba098c05d86310e3e19942ad8b311376019c2a8838d073a0e141938b2e8ab709fc80285a30a7e3f7a1eec587043a007c03f805916822d240c38e4b200a2d2c2ad8b291fb62c4480681a7130a3b0c05d8577130618bc2ea87250a8a191438281610e4e03e407b864a8447087400f85bd0b6a0dbc11183dd015e3b34503c55f0e6d0f761118397003e01ac02c8a07030e1f5c46e84fb0e6e11cc1ee4a078446281c7ec901d00fe40ba511c2f90fb1281e10e822306de007c03f80590b7a16d4314855f140e02ec0c3873711b9281e1b785b50b7a157c314839700d618b431887230e3e185c35d86651eea11cc27d87890e6e2b94031847300d601645938ae5040e01c400281e9058e04ca3c4cb4116ae182e3008b5484473dac10e8fc500d6088c0c387d709f611cc5c04223872e087403f806b00b2088c80880bb0c5a18c4391871f0c2e1aec33282870fb20be458b820720ae3a8c038853f058e001c2d18373019611cc092813315550a1e03f8059043a404405d86310e3e1aec31787250c8a085c00f806b1fb61e240b080f3001e03d41b9860b1549088e10e8287044640341308b1684470a1c1cb807f00b202ec4dd8fef04fe088a4ddc07f161a081c7c19056850f08745a08b291fde09fc143497b96ea218e2ba8a308fb3007c4c34737946216245174683968218045ab46378c5225ec76643cd85f22182143c21d00fe016480680bb0447405c31b421d803e01ac11180651fb209d410e82870d063bc42cf8e970e6e) (ReplayFast.packedGroup 6 0x3e120acc3db0aee05641ed828f00d618a47b2800300d62b541c18ac3159a2b2c55f8083084207a40c580ab1dfe2a6a0f4c20701ba02240018059017618c438f8665079a2a6c168855b03d10f36001806b1dfe0f320acc3db02b215de7ec814f07050a1e1438ab888972d2c594857516ad056614783db0c52053c1b78f1d00062b545668abf02b2060455d41598106000c56180dd02b20f321edcfc5051e0f6c0a7844a8a8b0b44093444ba01a000c0358acd15962afc22584fb0932122c7e1444b80062b2c8028ac1034e020c56180dd01562b4c77a8f8687b7053c1ed43e18316060454e43dd81b6037456e43db80062b347e28325083a0a3c0018ac304c601ac2e085b5157e081c2cf827f1582069c1ed84fb09ee0f74568848d09fe12dc54d82eb159e0c64168839712410f7603584fb08e601641cc882106e50f6e0018abf040e167c13f8ac1034e1074041826301ba0164055900085a7154c0fc42cfa0223f24594428f800601ac1478f65158d0a3e7ce806b0bde17b41678fd904ea3d9414783830852022c1f083e51eae1842167c00300d60b3c169808b1c960f661f28acb005e05a2169c2cf1f3a01ac7b2800300d62b2c56a838300ce02241398a7f07990b3e7ce8629000601ac02c83d909f611cc1ed83c901160f841f283e7006200bc18f8329061a2b2456a8abf1e6600ec1c9842506f61adc35c86bf0e461c9437a86af0c0e19a41a383451f8e000c7ca851100b2234c56081a71e163d3c009820305a60b3c2258f2c87b701ac1ec84fb08e63e743148f6506de3c74001805915aa2afc56683830a860c94576837b157a1afc0d182030dea19a40f543d99f3a01ac7b2800315aa0f363008ad28707000c815428f80063e540358acf15aa3c6c57f42878aea2a8a112cb3b0a862c3210ec26d161907be0a78ac6831f3aac565414f810e01ac75540d386e602ce76c86168157062c0c78ab71d422b4a00fc05901063bdc1fa40038006036c06e8add003e000c06980db01a201ac0a7401f8006036c00f8ae280db2c5c46e85bd0b6a157c5b985431459007e00f806d0006037406d8add0006034c06d81ee80db0be4430806d0007007c035821d015602e400180b31d9a02bc0b08225084a3d0c2bb9021040e0a1a059c0030b0e0bfc8274003843a007c059838301560a3c74b80031efe23745bd8e4b084a2c8a147cfc5015601ac034828f079a162c5bd8b7309f612642458ab4879b02cc10e801f07070be418c8966851f0e0c14780b30156007c0a6806b0bde107421183cd16f62dd427b8ae301163acc70e83e109fe10d40bc8a8d103605b441543cd8156108c20e8003043a007c17c83cd0cce2e6a1e6c2170bda2e747598257152e08d44624383816602ac001801f00d617042da8b771f8a0be458f8383171a392c5cc841f1e1a3cc416882eb12310e0e0558fc5000610742118b990cce2e82147cfc5043a2d0405980ab003e01ac2e085b5051e2d24545841f16aa3bfc18c82eb124d0a3e0558003043a10742118b4b0cce2d52059c0ab0006087400f806b0b8216d40598e9702c20a3c2128421204202247d5868716460c647258eff05d6249c5ba428f967602247d58b270632081c435422581563a5c0018ba3174210942108b231c962e620b0cefb16ad02ce05580b3165a05847ac83c9083e3c5c59c4161884640cc4128b3881673fbc80290368157087400f82250156058476680af0c6e02cc1ee828780b201a42de85b510c2227c2c4821b0aea22747248e4b0abd02ce10e80ab02c202bc31b8ecd044a000c00f807f029a01ac02c85bd0b6a02cc2bb8b0d040e227c2c4889d0abe0dbc7ac860d0cde02ec3048e9e81672cd413e80b282c33dac05540b380d60c4c1638059166a02247d581e3045e2c7c11881a1040e098472340ab844a000c10e801f00fe016407c80b31fb23f2405d862f0e4a191433886c502c20a1c1c1828f16ee23745b98e4b16ea25d42ba83db07b2003c00883e702ba08840b58231046a2a3407580aa87070a1c0b0800301f201fc02c8225043a02cc7ec8fc9017618bc39286c50c5a1c8c311801f07062ddc46e8ae116ea022c7598a9515190e0e5118286851f0be44c3428781f201fc02c8225043a02cc7ec8fc9017618b439186811f922cac108829282c33f14059c00301f2089400f807f00b202cc31480bb0c5a18bc31887230e4a1c7c34086450ce21b143328287051e05845bb8b73162e2374725820716ea3c2c1ed853f06460e8c5b84161803e000c31480f900fe0be44c28161001a087c11a8f411d763d14593428f850e000c07c807f00b202cc31480bb0c661c4c379862d0e46185c112821d003e01ac1478b7716e62c5c59680671c963ea41038b7501860e0c1d18b71007601c41c6839f07122de4239848b09de2dea1c1c0bb0c5e1c94362853f0b260eb4305428f850e02cc1c18b27051e15121c1c0f900fe01640598629017618b439186811d760892143c00301f201fc02c80b30c5202ec318871f0cca18bc39286710c8a18b43918617044a007c1b7828707060f3417c8b1711ba081c2a18f0a879b16d42de855f043a007c03f89850f1605840af8983001a05ac2c4821f200608c411a8053153203ac0524383816618a407c822500fe01641e68b17165a237410380890a860e0a2adc1a1045a08c474f43cd8006)) (q (ReplayFast.packedGroup 6 0x17bc28380031c3e260205ac91d12320f3c48b40ab801202ac0018f9f14cd02ae2da80091f3a16f42af85c101562c745cf8f39043a3e740a78b9e815702ac0048f9d0b6a16f42af8f0f00fe030406680c9018a17bc2e080b505d60894147821715da0f8c115822f02f208c40d08383016e2c6c5508ad91ee22bd419280f502da00f406a801303d2024a05bc00305a202dc527438380060e0c05b8a5a870702dc0018a6b149a294c2a1816d10290a3e2da85bd0abe02dc0a942258b6a16f42af8003016e29da055c5b500123e742de855f0b8202ac58e8b9f1e72053c10ec2eb15620b444ac414f833240b2055c0091f3a18a42da817b0b8202d417580ab07c617f40a741ef85f2208a0a9c00314ba0be40f7414f8b6a16f42af8f1d00fe000c2f785ed14ee2c9c55c8ba3172e2bc47f382d101ea038c48e891912363be41e78371122e24541de8408815716d42de855f1e3a3c3c2f785ed081e05e4055814f163e2a0456c83eb12f205b41808810829f17b42f7840f07060a3c11240ab964e2ae45d18a9901560b441f582f9122d02d60048f9d019a032406281990446053c05a8f5c815701fc5d1815320262bc41f580d9007a3c9a004c00900060f3452840098012000c1e68a66801301fc10e8009011209cc1178023045608c41f18aed030e2c0c1e680aa87b308942c4895a87a703b4011801b011d02ae00180ab14d90f36004808904e602d605a822e8157000c53b842114b60174055438385a22acc53c830112f10896112894e851f150c5c68a9107d616244a0422592ae0f3c49f40b581da02d2111c00314ee180453a421d9fd600220f4d0230c4d02d6011801b00e502ae0018a5b14de295c526826d007a0fac06c806d9e4a025a004c5bd0b6a00247ce80d3030e06143eb8b75162e2cb446e8aab1dfe15d42af8b7300da150c0ab898c8013234c00185ef01563e7406981e9016a019c0048a6716ea23740768575031613dc27d848b1ebe142a0c5c00314ce0dbc0338a8f1ebe062a047c3b300ed00262e085b505d6002417c808f163a2ac45cf805d034e03d4168891d0c0216245ce81f109f619a423986f50c7a049a047c5c10b6a0bac00482f903de03b4047821d05a217f455c408f85f21ddc3bc8919123a0f4426782870aea0f4c07a8b271752069c27d84730d4a049c31d86390e261c7c30786750c8e004c10f815b006a023c118816b014a2a6205ac003016a3efc53340b58b6a3e742de855f03d2034c2e080ab05d60be405a8b1d15622e7c79c82d1123502d60f48f9d01a60be42e085b501560bac05a81ef01da01842da85bf09ee13ec25084b700f508762fe8b2683df000c52d8a4f170a29da05ac0b500c2053a0f4cf9d165a17f459d40b58b8216d4175800314b6293c5338e1f044502ae0558f9d016a034a0c5c5ef0a0e289205ac0b502d303b40acc063167d053e17c814f0aea1804585414f8b6a16f42af80ed0bde2ea426780b70a0e2dba069d0291f8102de1e1856d1cfe01da05ac0030b7a16d452d8a6714da29dc17c8575130a387c77f855f0ce629aa058c00314a6038c53740ab96663e7459d8421161a01740018a5d01da018c00488d315b602ac05d80d51d5a2a0a055cb3b08422c3402e86310e3e1aec7ae8eff09f62cc42398325044a0dea035c0431d810026004826904ce2c5a004c21d1659000e035800901a6000c140831305ba3da2001c06b029e022c0f4814f0116002400180ab158209f47e540ab8156000c5618abf040e053c7258acb0792034c05b80b1016a00247ca80590b7a16d40ac8ecd0abe3ccc77988471e163b7c3098eb3072e2b3a0a7c00900d6053c0438169005a3c040a78ea10012056476680d300063e547b185751ecd05667b58008829f02ac06980b1016a0024001806b00b22afc5618207029e02240f1827d045e08c418981a11dd5053e0048f6b0705034e0a7806b01a600240f78159031507be004806b01b6037c21983dc8317053c06980ab1c96002400180590b7a16d455f8acb1586081c130818b1d9a157c21285431f321d5477340d380123dbc00480d300d60566140831305ba000c7d040d3801217042da80d302b23a841ee818f85ce3b6a0acc0db00062aea069c00900d617042da80d304ba0c4c0ac8ea105cd05660018fba81a7053c055800905fe000c5618acd157e034c210904e81a7081c0018acd01060024035805901763b9c318838315821c7c14286651e6a0c4a055c009000601ac2e085b504ee0c4c17381231d423ee47c94009800607bc147800302b200240328fd9059e3f14055818107c23a8455d40ab9c96022c001806b07b2022c03580ab1d56000c035805915862a6c4698ad501ba109405d86310e3e1aec71e831f06522b241c9837308e6120427d8ad28157000c03580591d422b0c4698ad501ba109405d86310e3e1aec71e802f063e0ca456483931d1500260ac8e4b051e000c0358059001202c405b80ab09f638f41f08473063e0ca4750848d15922b0c5658abf103600ec10380d300e100260ac8e4b0116000c035818f051e0564045806b001207a60b4802f07c90026806818b0792000c02c8ad515862afc799842501ba081c71e832915920e4c82b8613001207aa0c5ce4b000601ac02c8fef1c7a00bc194830d15922b0c5658abf158200ec1c980dd040e01c430b87230cc6) (ReplayFast.packedGroup 6 0x86c7098b2c845709fc2d1421f80c2087a111c4290b3e3884066904b1dfe04ec555421f808e01da0f7c4150b3e1664066853f0aa213ec5b9815188e63c1205ac971060224c203ac21f001240340c3807f0b8216d418c8075018a033405a8b1d16962e7c574805d01c205445ce819905d62ac47c482d112260be42c78b33203e0a4205ac075019a03140048319043e02d40cc81ef0456088c2fe8af0844708c42e085b505d6249c806818700fe088c0708f8907a20a1c550805b05210a1e02e8290844717f45ab41ef8b8216d41758319201a088c1438ad915b62bc454e82d103dd0a1e493818700fe03847c483d1050e016c05d86330e261a9c2fe8187164e2cec168901a8447112c7ed896e816b088c05a428f92ce25bc26780ab8aea2ea203ac0090632087c806818700fe000c2f780ab14da2c745a58b9f15d20174070828f011205445ce83cd011a010c07384f709f601d428583b70cb21c4c3198e7901750f365a58ae901c201fc2f78a9302f205b4414858f1d390a3e18c818b96660be44b840ab80120c6410f80ab051e088c0c583cd000607a452943cd811240340c3807f000617bc07083cd164e296c7a1804301ce13dc27d80750a160edc32c87130c6602ec02d8f0f1dfe2a821e6c0e10112061c03f85ef00ba0f3421080bb0c5a1c8c32a83d30086039c27b84fb076e01d428543d3830e01fc070805d084202ec318871f0d76000c27d84730d4a293c77f8f0714d50f3602e80e10112061c03f80030bde29dc02180e709ee13ec23980750a160edc32b86590e3e1c4c31c86330176107459b80f50a890ede073804300c2067c0b583cd014d062e273900d030e01fc2f7817909f611cc0c58ad915e224bc53e805d01ae02ec3528631153a1c7c77f86bb1e0e2b9a0c5c18700fe03841db8a8102da1cc40c543b7830e01fc02e818b02da2a6421086a5017629e43188f2f0e3e0c942a186bb06f5088e004821f076e07a411143b7875e032c0618b3f04450a3e8068b1115ba05845ab860116aa0a3c02e818700fe2a1c06a80bb0c621c7c35d84fb08e61a945528eff1e110ebe04485ed1dba08aa112c00314ee29742ba82f912dd087e74d9019001202ac59982f9000629b403085ef0632087c0738043044a13dc27d80751c66142a03ac06100e908964b3800314da01842f78b9d09d225944b480750a09087e5998b4b0bda3fd2055c0ab001240340c3807f00060c6410f8a5b161a2c4456c806101de0be4070878512de259c1e783d1099e258405d8b250c5a13dc39184350caa067c0b68eed1501087e00483190156403405a84f709f611cc10f822505f20ebc0f483b6879b10d403b43b789fe000c5398f3f12de259c1e783d112c21a942008435149e29a44af8eff072229aa1d7c0090156403418c821f051f000c0f48a60844b000c0f48a5c843f01742f785ed04ae05e410f8225051e0be44b385ef0bda3f8c4b78f3b079e011c4b08383876e1042147c0031fe62932112c0031ec2298210fc18700fe2ca45418adb02da035c0c5c19f1052209c32c83d11f49053e31980ba816b002418c80b503d217bc2f6825702f2053c17c818b12ce133c7f98a9683172b745438b5502da133c40f414f95062b6c59c816d099e209a05ac00314ba387c17c89668157053c58682f9001202ac03085ef063202d4073804312ce133c0c58b2483d3010c0308ec0829f00240558061201a17bc18c80b501ce010c0a7818b89ee13ec2858075896e01d20a7c0e700ba061c03f80b705f2069c0c5862f0e4a1914338821f04623c8c0a7816b02be056c07a83ca8317054c5a78aeb174203847f84153882a02ec07280e315b9053e02180e7010a01842f785b50bda16fc0548f21081203ec1dd83a91dd102de2f785071672133c4d440b580120c642f785c10b6a17b42078179016e13dc27d850b091a0bac05a40b78bde141c05b82f903d2133c4c040b78bde141c5418b3507d6266a055d00d030e01fc0018a5b14de2974530805d01ca105405d86330e261a9c17c8187000617bc05b84f709f6406c28582d1091a293a004c009018a03340bd80ab158e2b3455f808300ba09b480c80d315aa2bb41f1822b045e108455e8a7b0462006c01e814f00da035455d414f800629441f683eb15920edc56740ab8012033406280030156054c533814f07062cb20a7c153029e3dfc46e862900122c5c7c58b750006299c055817b018203242ba818b033a3f5411283af1dda01740018a6700fe2a3406a80bb0c5e1c9433880770442011c11b8b00844b00240a980ab16ea053c46e8575031606747ea800314ce03040648225043b2ddc5ba85ef0bda2a34207817907d605b4419418b818206640c541538156002406680c5000617042da815314da2c7410e82eb15620b441478b3307070f4c117428f85f2247a0a9c14f0c5202ac00480cd018a17bc2e085b5043a0bac0a98aed07c608bc0bc83d300fe000c52d8a4f14ee294c52b8a4d00ba0b44210803d02da035440b8f27079e204a0a9c009043a053c2e085b505d63e7c0a942258086023a10ec0090332053c0558223018203241d9807a829f406400440b58bde17b42078179043a0be405a822505a22c7c56c814f1501089654e8ab3029e29e210ecb3515b62c345418aa307d605b4168881083d32a5c5778ba1029f05b41f5881c816f))) (q (q (ReplayFast.packedGroup 6 0x19a606a8f268ccf019c721401f883a007a309c05f0c2519960408fd08cc7037c7a8465f883210c232cc06714fd195e02f8f4e8ca7019c58144eb882e13aa325c0031c3d01c602c807082b701fc0ad409780fa025a110c0810441057603f815c86ef017c1bb437580be0dd2049c07d01250f5e04183d686e7017c1b9437b80be0dea1bcc05f06f1057e03f815e83db01740f641f180ba07c20f5c05d03d5049e02d812687ab020c1ea409580fa025204cc07d0131191e39087068c8b1c8434c46438e421bea320c7231ff115de39185768c7b1c8c361463b8d5a1a8a31cc6ad0d2518d6356867e8c671ab432046318dee1bb2317c6f70dbd18b637b86ca8c371bdc329460f8e321c32306c7190df9162e394858a8c171ca438446098e521c0a303c6ab0e2d181635586d48c071aac35a45ff8dea1c522d4c6f50cbd168e389869a8b271c4c32c40138e4a004a2c7c7250d61162e38d85a88027181c00945778c06004a2adc2f9030e09a4181454580ca3e9a0dcc5df037114f60448e58844f0224113447180a2393a056c085015902a604280a883ef01940fb41fb80ca07ea0fcc06503f107f603281fc845f02241174229811208a2116c08904590e160338384825b018c096413380c604ca09ac063026901ee030807a814f021405340a5810a0292098c063026104be031812e8897173429e44338b9e11c203bc06100ed0b162e882c482c7021c0b14167810e059a1c3c067070d0e260338388811f0f2404743e581123f1a1f1c0031e8d0f861978e3e87bb03bc71a43db800629da1ecc00314e90f4e0018a7287a3000c53743cd800629b21e5c00314d50f060018a68876f000c532438b800629821c1c00314b90bae0018a5a85a7000c52b42938006294a147c003149d0a360018a4c850f000c53342258d1e087638c867c83df160c12a418f84c60384146415380ce0e2a069c6f50d5102ae10282091851023e00485c10b6a023c750818e811f002413b80830bde0a1c1898e911d2603140bd8197033602ac57683e303c63f1c0bc82310036167c7668153011e034c1498fc081a700241438e911d2609dc18980ab03c6167c0628fc70036020c0bd819703362bb41f1823102a6023c76680d30e6d054e001821d149d034e0048277050e0c4c055859f1d9a03147e3801b0bde0f8c0bc8aed0336065c7498e910006387c1e781ef011e20241ec80d3157e2a6c1668ac481a7055416940ab850e02ac0a98225001209dc189819712a20a3c021819b1d263a4403b889f01a63b340478a2d03ce283c40683c1163d023e2de85b5011e157a147c003149e29941668a5a844b02ac7e0800904ee0a1c189819703360f2c2678aef02722db20a9c0ab001209dc143831303363e7c0018e1f044902ae004828702a602ac0218e931d81034e5c880088157002413b8287062602ac80c80d281570a1c2f7800902f202ac13b81531d220a3c2ba859f1d990a3e1478ada8157002413b83130336133c7ce80aa85a7133c1e78b2516da2c24100880285271cdc4c8815510750a4635586c6850f00247638f8f050d0a3e2f785ed161a2cac541816d100a080457b8e35166a103c1f58830850f002413b85b50b820b9c0cb830f1d8e0a1c04481e3052e033a143c00904ee16d42e082e7032e3b1c0a98287010a03a406742878012000c5298a5104ee17bc2f68179149a05b439c8b0314de103c1f58832844b000c5298fc10bde05e4526816d106908760018a5114a6387c52b8a4d01ea00f40b680d501260574311818b8e46190a0a9c00314ba15d47ce8a76801300240a9818a83df17bc2f68383081d062e0018a67000603f418681950bfe29d20a9c0fd1f3e0c32055c0ab167101d60308b3e80d7016c02e8aa0801300247ec806b1f8a034a039c1ad05060194169406b80120194001807314ce01ac0778f1f00060f0c533406b80e62dd40048fd9165a3f1446e857515c6000c533806500d60872039c075063200247ec818b001201d418c815300e601140328224816f06b40ef4079882a10845d14073801201d418c81531fb207bc02280b700ca01cc2f780c109f613dc28584b700f102de05b82f9051d0896077807283df3f1400441539fb23f1411240758012000c0a9807514cd054e004815300ea07ba111c37f094107be00185fd14ed054e7e980088177107c2108ba880eb3b8407682751fb201942f6829d1d5a0962004c075159a0024563900d15860c6455d815301762b5456385c10b7a16d477e80b50abe0bac0a8c1991dfd02ee5638abf1f8217042da80bb083a0f44565892705d6406477f40bb81c2060402e8083017618c438f86bb0b3e1664066853f0aa213ec0a88aca82a7002403a8ac706322afc8068ac3157603840c08ad31dea000c528815304460a1c069808903dd0a1e02e859f0b3209fc29f8f988447000c52880ef03fe38d455e4153800629440308acd1f8217bc2f6850713520f3c4cd806b081d01d603a8b1700122d04130805d16ea01fc571817d01c2054c7bf80bb0c5a1c8c3408b59040a0a4a0f7c0ef00c217b41e18e3500ee006c021825b0459054e5a08ae301c205f418c8b1704c201740018a6700fe2d64102828716f6054c5bb83c303de02ec20e8b7304462dda0f7c0e104c218120a9c1530c621c7c35d81ee850f01fc20f84cf1d3e1e544b389ab0462) (ReplayFast.packedGroup 6 0x2a063e784ad0f551f7e3be81e70fbd127624e8a81153912765408aa100c633f424e8a9f026e34fa550ca81093a2a8454f8063028a32ba551c77d0fbe079c3a74aa19502127409f8a9f80ce018c0308c6517aa11ec62c449d80c62a04033849d0f9d2a760648a9c953703240318a9b153e2a8409f8a9d19bd2a8654f80c9153a379a54fca9b0192018c09e814919fa2a764a784f8953703240318061129e13e46328c3b02822f5254aca9500c601845f68a99978605045f14a9580c6018454a8c3902762f2254ac06300c2051c09c8bd295032a545404a97826e34a2540c0bf08862a0254ac0c9097613e40318061077e378c67d813d18c12a4e34582ba95233e44348862f13211d364c18f908e871d340928742951f081c1018d50951b16040ea880d901a0b12545c021002a15fc3b4c95709c6046a3a0c76905de0bc43a047698e860bcc3b44a8780ca018c15582e69503018c0308a811507336c61b81371a492a06031806115022f4409c8bea9503050c09e8caa94ff02fc2214613878a01ea0f5c61303d529f60c88a7b892204ba53cc32107220dca53bc26f03d529d608f81190d4f138421940b986ea02e40f5428b88561a9c368404380860a2a539c0491d4929be14090448cf30ca41ef466b836e07da093c18501ea049a303c3370b9117fe07f801b055a04620f8c26703e1165e0ba81648517039c03b4221810615d40d3822103d6165c33542218516088433c85978c0e165a145c28b0bfe165a536cf6502f11bae30786ea94d701940fc8029019d1fe622787f58bce17223f6c0451d0d14ae2608e6a857b0d0423086dd0dc2183431c852b0b4a0af23e5c3410f8b144429247b589ba141a2cdcecd050a166a3c8c179009602a23c1c5830146095a109c79114ba084c40047739ba230f41c98dda8c1330346bf83931b01084e3c1875d0fea079c10987ed0fea1d7404280890ff2144c30486f9103a14940df81c504b21dcc2c182c50f8a16ec1a1833f1ce21f2c26087b48c131fd43fc85130bb21d740f386090b12151a109c08501121604533825704b21dcc14481bf05da084c7c04a699ae6360c2ba8d8a9023144429388110e01299e04280890b02075412c4a658aea35ea530ca5b0ad9297606380c5017a0c4c14e831494b712ec4a74a5794ae31d41f48c7094af0fac1f68cea94a7099c32047d589d21f52528c4b9129d293e21a850a949b18bc22d4a2d897a10ca511c527141f18343474a0785460aea4e8c085010e398a111c5e3044517fe2ff8f9693770a2417f83189357031c062808b062600224d4c21b0af5266e1e784d085ab176c16a4991888e12ac22e498d8bb6049425584831cc211724c2c2bb130718e4370467f810a009c00b80870cfd26060428089010e254412c4703818a1c0a4bdc5490b9125e6181825892eb183c350496f8a22149a4b3c0c7017a0a724b0c02903bd255e2e885f6881f110c20749518bea05e24a7c5df1ce1224e77b8372910709d449748799126220c19f8878837b06ec0de85c8927f020412f8f96925f06b40fc444181e21102386c3270e19249e041841f0c81247602580e9048602a248dc19302c5245e6e6839d1bc12456017883108a6046a44fc063113d2346288852a918b0154363489f80ce127244ec4cf07a9218e028811e908f15d41eb415b830a03d40ad483b880a204a41ac0130c3120ce02a80329063146c2f285c89057112c2bf8581015920a60c881030269209e2458388904b093c150c0e901510a6e15080c30535208e13b831290430c74376850a903f361c1658cc6903b143c293481b8a1e3cb240bc4d90bed048626c8432823b048400c811c902b1b9c0b8436d865e0e121b1c363003a0db2409c0eb0151204631c82b8901b171422548098bce1292402c5e705c9200e1ae844a8f1317ac7c846e980fe020c3c484490dd21b6c22e47d98b1e1b3a3ebc5190a2e00ca3cac2a505f91e360d782288f17020c04085110af91e2622484d68f0b00640ed477989c60274067808502f10e9619383a51c7d1c1638285468eef013c05347619e6e1ae2059c375016601c2181c5d10b9a0782069c2631f2e034c181475581ae0fb401f806c8e730e4c1cc8db68e6f010c05347318322040c0b147298b061042393c0c30b3d1c9607680491c551c8e0c8812c8e430c9c24c8e3e8e3f036401f83ef012d1c7602383c500ed1c6e078829c8a3f147c2e4471989be173c2fb433389c217da198c3330662172238bc3ff0bed1c5604082691da11c4e15582c4853f03c414f470d874e0e12384c4190c811c1e13b829c8e07009c09646fd80c6065c06746fb81d20a7a37bc19902590a6613c82988deb09e414e46f381e210fa376c27703362c0a362c19b0d891b7e08d812101fe0b1236ac4b3089e39aa365c32106e51b1e195836885bf0b7c16c85c88d8b0a1406746c3854a0bea35dc3ef0129100e07581770806029a35bc03106cd1ad60d981de8d63172c2fb46ad8caa067a355c32702a51aa61638ef88d4f3d2403846a5864e0e12351c32106e91a6e19383a706d11a66075840101511a4e193836886570cb419585c88d0f062432046838d2a1a22340c2510bed19fe08f867d89c205e2337c0d7007a08e4337467585d204ba339c0471c750ba62f382e285c30b842dd82e88ce33c441ba466f80fa3a02036c07d00d9)) (q (ReplayFast.packedGroup 6 0x17941c34ab586860d0443b473781ce1cda555c0451c712a7629d81af03bd2a6e06c841b00d92a5628e803287ab0c8c1f483d4950f15441c2453d836a14f2540c197062129de2db85af0b7a170c0db827503f11f661cd83ef01b2105c19087d91c4e29e23ecc39b07de00fc06c84ab068a1f64215493f895627ea309c0ed0c25246e2a18a76913f139c28247cf9f9a19dc49f45018a0217da3b4c07d0106320238bcdeb1bbe15d46d0437b9e6e024a0d5c26f04ce369205fc37b017e0e3422181ab0ed2019c0308c3318620e3c61b449d97ce2fac1c78be887ef14e42b9437b86f606ac0308be286f70fdc0d587690e2e12741c6806700c2060c1db8a63186630c4211838f064230dc280837b113e1f3c5db489f8c5602fc0308057004201f406a803f155209b421f8c2f07ce02540b5816d12362f6a1bdc06100ce30cc0318bc90902108c06586c106f614fc2a185a118791f3e2fb80bf080a10fa3e6c38f17a11d3e27380c900ce018c0308025004216fc2da828f1c7a0c3425284810c961f321fbc1ab00ca018460641ab80ce019403187cf0356331409b8d1883571c5c1fb874f035614040018ace835706ac3a7c89f073a1f3c55a43f7913e00ec1ce87cf0ed212741c680cb017e019c031805700461d3c66c83f7031a10fc6e98d2307ce160c202841f01b608a46458d9b04ce01b411a829d1b5529fe11c8096913f1da43e7806715751f3e3b4806307261df23e3c46d06c9185630a842e8ed30e343b4846d0e2d1da603083b715551d0e3a18c33073e371a3a1c399072230c239cc3931b991c5e38b8021002a1d0c38b85ef0bea0e3439c80bf153610f23a1c4dd09b2046a39cc06715ae2a1c6eb83a11ba91c5e24e84e70a0a0e3453f84e7113e1c5c39c8a8109ce227c031806117a612043e7473980c60e5c1cc87c68e2f0e3453f84e7113e019c38b8a81153a382238bc4e7113e019c031806118ae2f3c23c87ce893b0e3424e8743152a1c5c1cb839307322adc39c850b071a0e5c1c98399156e000c3b480cb017e2b4421f4ab795b2381427e8e028e732a5438b8743071a0e4c1cc87690e722a1a3b4cad317051ce61cc839300060e3406580bf00ca018c02b80230bee1da46768d930e720fdc06e82611a6610fc700817f07ce160c202841d0452324c55b8da2950f0e641cb8de08e2f12743a18a9500ce018c38b8a87074204fc6784a8780ce0e34704839d15b637f238bca950e86018c0338717150d1da605f87688e2f2a541cf80670e2e2aee55d8d2e95a338c414e4abb80ce018c09b8ce6956f00dc55b4717817e0e3421f849d0e862a5455d84fd00062b4c38b4abb80060e3405f80671c1a2e4c1cf83a11bfe382c5688aba95b7142c56cc025002a11bc26d836495af019c0308c3318720e5461b4a958e862a52563c061158e0e2a569c025002a173c2e6836895a3009400a83fd08de0d9255dc5f70ed30ffc21f4743893a01843a1876909fe30ea55bc23500d91da63a18ab7071a2aec1c78061004a00541db8769186118963128382959317445644acf92ae008400a85f71593173c08f4ac780ca01840128ac59c7a2af604783cc95771d0c0308c36957331741f68bbe956f1d0c030806718651d0e24e8ab70e850fde05f83f7087d2ade1c9839d00ce018c55a84ff19ea04dc69d4ab580ce018c67881371a6d1d0e3a1849c8ed311b43b44aad8afe15ca555c025002a1da23a1c003071a009401080150e8611b41b4836502362a8e2e6857f1c291d0e033806315460e5c3a18ce695472a8c67581371a612a8e27f8cef026e34d23f2c2031ab91da61b483650afe1da224ec49d0fc906ae05f9024835306ac0d4858a9537137c3b44a8b8b8616dc2504769804200543b4811e8fbf174470a47dd8ae615c428a844a8cd301fc33447c799f204dc69e477d99ae04dc690474f9baa1d161c98dca8e8704dc69740b38e8230ca008c1e719810016008800501651d061cb839d1b8d127601080150e82207408f8a9b093a032425a84c109f21eac5558061072e0e3c2368c4e8e832a6c24e806700c61d043a18745072e0e743a7813d08da339a3a7c06708da371a3a2ca9b0e82130425a80c900c61dec3d381250e8a13d466f474395361d0425a877d0f9e2a8c3a7474180c6018401280150e861f7c3a08a8b06d21df43d587c70fba0d0461882cd17992a8e0318061024a0bc45e447418e862a6c3a084c5151715945514741893a1d0c3ef8a9b004a005425d83690f56019c1cb839d0e82371a3efc7df0e9d1d060018aad15161d02556c13d00ce018c67383970e892a2e012801506d22a2c1b24743953612742e5806500c601840128021002a0bac3a1847309762ad45568ab7027a330c08d8365155e385255bc06500c20bac0128021002a35fc1b483651516047a556c06500c60e743bd8ab7155a330255bc03b073a037c033806500c604f41788cc500e2105c19086171db20dca55ac06500c2018c6068ab3978e04e45f04ab18ec20252557c025002a14dc1b447458ef60bc43a2474380ca018c0308aaf181a2f1c3a182f10ef92abe0328063155e33040a18ca2955f019409e8aad826e345a555c06700c601846ec8c59027a33d2550c5810bed2a7e3178460953b019c0318397150f33cc09b8d38903b178454347df8ac21f7a2ecc2a3038a143c40e85d91d69) (q (ReplayFast.packedGroup 6 0x200a354c0d70d51246e1d686f2922b2e5c7668e4b00111036018891481a70604069440b881a17d420546718a8619c448d4c71852e0a540674c6580a6395c08d4c61897a1412269c15509a50d96029836498b3112422e86e71ce9313e12d8259052a08ba208c08501161042614c129070a12825f5c12905cd1d9654b876497d317142db82e4978f066c1874ba987be2af25d3c17901fa218a53ec053023d28a653e8a28974735f41018c2e9743115419c4ae78bce2b9a4d4c5890a2626a25ccc17902162e625cfc2ab10612e7610d823a973701440ed480b8716202c1464b99810e00ca5cac30d02f12e060458b80938f111c4e346258716002431282d29727086c17d4b9180923a1a5c6c191025d2e2e0668ec49017078c40582350705197e01f865e971306bc1164785805a1e125c2c02302f2021c5bd80fd1ede014c0048b81865200ca5bfc3df0a2e0ca42254b7d84fa08ba312c1e30c492dee018802d1d7e2de671e800896ef0b9c1718197025d2ba62e687f50b9a1d945744b75987236c41038d86963f030427d49f5850207e23fac2ab0fe919d633a82e090832c7c42089f496e7179454b85c896ab0c9c5b1485f90be216a350cb5517f21a846a34b7183823e025b7c2e716db041c2e447658bce1d925b3c10b00652d8e15682af00652a5e1588a968d33013c34c4b5f892612242e44b5596be2d5254bc2b30065217e180885e844309bc110497398762a5c66f493392e60c044994ae19b0e357c1018c3893f72b844fd4b5f841a07fc6064b578b8e0b8a5aacd750d42309a477c05306ca047c155832a90eb23bc179887492c724cc17888749247258c1808922901304ac4044b5389ba1ac25a5c0ff0202172259fc4e30e512cee04d81789673033c04d86c893e313c409584a4939b13742fb49a7934e268a4e2c9c5095e12ac4e649a78956269a4e2c9f1095a271259bcceb179a0e5c67346f789421bdc24d4b3587fe142a599c0c301820c42598c1c7038a2132597c4dd0a092cb61938386941311242238a08912f111c44b4b2b824a3372594c4b7149d10be7d9842e964f13742854b25a0a61b3a591ce6709a52bfe2e88afe963f112422689f0963b10dc0674b1b835e39b258cc5e30b922a5628d8a94962f00c40ef48d1868629bc4684b0d88aa20c231ec63d0c451f3e0d3825f0f9d2c2e07282651d3d2c264c1845e95cb2b943444b0586860d044e049d985460bbc4ec47b38f66234222dc341095e116a581c08b1d611b963728482908707144214b0189c22afa375c5110af515e6375857895ff16142fb4afb8f6614b257bc4a708b92bd627b849e95e3006c016811e95df05e4575c04b023d2ba622a8e1895cf11542e44ae59cca134a571c01b00620d92570c4af13ad103e042808b017a103a56dc9fb13ae12a45094ad58886104a566ce3d08212b2e20880eb08852b1e1398228958314541c24abf889e12d421946c3889e1b0a422c1c710891b0e25a86c2953f00bc00e8118951f179428e85c894ff03a40524a7d89d2284a421c1c7108528362748a0c94ef014c1b34a4d8bc61722505c3410f96293437f4841888e282a3e2c1c7038a210222dc7c50dba116a4c2c98508c129be54f86fe8a4b0d0c29247a1817e1e8215cc2a3057128b62f282e693b326144c847c58c1a1f124c6c04d015917ee2fd85788c0f0cd43034845838a21124bcc04d014d1a0e3418a06922f17742af48d38bc6157a3fcc10d00651fde0178e3c8fd703345be47e3805e007408f47db803a07823e4c45500651f0e26d86b08d87177c24d45eb8bd61b0a3dfc45f0f6718bc37f478f8b1227623c5c58913fd1d9e2c4890c8ecb115c2e4475b81ca3b523a7c91718711cfe2d585f68e47157c2b28e3e8a0710d426185028e2b0d7c387c1d708950a2e06f828a8d9313745364187830e1c5235dc5f112f1007e06f801e8d5300f453f46a184122a3a332c5cf0ff1197e06c86ba8caf111c4c6464384d21992316c0e30cbd15f6135865689ab136451643d5882a0f52214c19714dd100e0818a7c8197040c39140c980fe020c5668e4b159602045608fd9157e3fbc56a85bd0b6a1352012c167005e059471e81930011008e01180cb045e0084064830d11a6018c030828f1f7a03d403383cb004a38f41e6841d158e019417582610e9e0f6427d8473030a002479f86a906250fce2a68a7687e3012c201423f80fe01f40b8421d8ee208fc03f808107e21d9c3c7821d054a1a8417e43f18fee190c041807d0b021fac3c5870f0c5a0fcc1f88343067e10a43e487b30afa1f8a318c07f01021e522bec5f50e7d08fe3fb823f0ee113562a1855f0fe508fe32184e709aa0f9c2fa857d0b09087603e8081043a08fc0e0875a8afb020c04087ff0c621b24305857d0a2615843f9474789160e92318c7ff010601f41f983f1085218c428587e28c6318c43e4833d0ace1eca318c4bf0fc5135603f80830b021fac3c5870f0c6213543ed473f897a140a33dc1ad03ed190e321857f0f85190e3f5867b0e7e160c3df878b0a221c2c3218527038a1d1a39fc7650f16144438586430a4e071439f467b80fa02040e3823f0cf61a3432185270b4a0afa56cc4bf1ce12b5e259843295a709d40fe4acf805a00640f041eb835a07ea002c0dd000a07aa55dc19b09ed07c60d381f091a30d0c4684ab78bce) (ReplayFast.packedGroup 6 0x2ed46174d2b9a56338409b8c3c9e6b178c2504f338382070c4844f3189be10ca733c46d1e1933260408f4a98d7014c7334c69999231a46354f2f8a2a2932796ce5906613cae25080fb0ded3c9e029846d1cae047a791c2a5057d3c8617282e7050206da78fcd17198204dc6064f1d8a6e15b267ec2c50b7639c2269c4e909a52ba61558ae8960b158c49749e1807e0d1467e8094867f2c144e1833f13c13c6e1df843a9e2f12346984ce98aa60a0a5aac06716a9211e2108846956b312c1f58c489113295c6744879956a21e44444f0d80a61f8c1b44cc9811a31a465a823919913c2e01b803d007e2fea784c3311c7d398e00d802d023521ee07e8e6290f321e455a833d10f53c1e088810b15293c1602986c6956b2ad443c49759c7a102a44ec41f11391f2608087c885f715ec4ba82fa9dd71f5c0ea8eea814f012c0534f0186620e1a77fc4d914813bee2e88b6316f21722507c1c5141e0b0277cc02d0032077a77bc0510e25283e50785289deb11541c084a0902307144084caf8b06096a49fc93f14252fbe21a8e3697ab0654186497392e62f54657813d17dd2f560a1813917a92a862e68aa09de703340fc4c57989a0e7462b4ef18b0610fa751c0651d453bbe078844292d32f4c4b44eed889e3802775c581089535ee10d8d7a9dd3066c27c4ee781d6029276ec5c50b6e0b8a76ac2c501fe012c0bb80a709be046a70ac0e9009a02a470a8f289da30fec33c470981c61c22423c323108d3b1e725840a9d4706b441940df80760e7406f4e318aa20e2230fc43f1d8238c22d4c39701bd072610181a30072037c0e485a90c3d07b60f680391d4506de0db81f89d8b3a5403b4ec3808e3a1a351c417071e1a8a62fc32718bd2b4621f8ec101e22b42760c43f09b6110a493c183124d3ade0788eb68abb15642ae85c89c07060c7014ebb875a38fa75cc4250a860dd275bc279019d3ad61c786ca9d6306f41174ead8aae07e2755c48106f13a9e0cb81349d4b105419183d6844310841104b6d820a2db2751ceb900e1380e20c8fdc9a4f0ecc2ab8384996f018407680ce830306041318640995b02041348f1890670cac419497b833204ba342c3bd1721037e06f8070831f063c0c086848a9f153c4bd4c5f874e2a1a626cc5f189a0e5c7014c5f871e0e4c62f4a99858a25ae028811a925724ac180896a9187123c24385c8917f22fc18088c292d325a45f68d27027a32b24b4ca99027e0524652492992520c044b44c6d818238ea634cc69046e08cc6364c6998d208d465b4e9f952e201274ec12b0bce127a654c44d09a11df63be8143027a32a274dc5f30b96173c28384cc9d3317342e881ad03c13a5600e83849d270fbc54d442d87d210b2745c0ef00f5213e42787c510dd3a06076807a9cff006c01883689cf7113c5264e798afe39e233ec085010e19f273cc4df06ba104273ac35b15ad15e600b802903c113461e7857909a139b62c18e14976b347c09b8cd496e32dc4112c22517392ece5d98e6d175e08cc5da4e6d846a08dc5fb4c1b981215d460d4e6788da0da2730c6c115512ece5d98bf50472307272cc031005e0ad2387c58106c21c3a727c259120703a405348d58b9a174472748b99dc20c72451c5cd0b9615ca35dc0290112005c04286bb14b907b60d1820303d9214e4298903038622e2422c84511aa07044514e4f849607721fcc3f901d610fa724ced90d5d1dde20087769c8f066c2824e438b9a173c34942fd854a086c17e4e3591a60dfc2b943338b9e0cca16bc55f1c560b5c2e44e3389160f82715c2810cd5388e5a580329c43173c17182e7032e2dbc332812e9c3f07342c246b780361ada709c04b0159382e15682c49c03137c1ae84328ecb1d940194dff80b2016c02f8bce978706140be8bc29acf37fc6b4841b1acd37fe20b84251ad5053e02c80dd04be053a337c2630cdd36de2fa8256998b13846624da596f20ca40044da389b212c46d0c053086535ee18082a705f52d5e226899a95af113c56b496d8b722d5a496c96d060224b26a8c28103ed2aa60c080e31551215e13f822e8ce31094338484d915a215c0e3884c9a6b07040e1890a87770eec2368d3517a51a160cf85930d092f4e6a88bd3027604e461c4bd39aa22f240a38bd29aa305140a1813719b934fe3c281189a770ed4285415d9696046207ac0f502b934d61dd84d908da142c69d84d908da142c2e785f7063a0ffc69a4d3b9c3a00242148abd063934de0128fbc9a6b03c41da843e993f327c0a2813b1781327e5ee8137193d34ce060843e9a5f00646974d31833204ca1ddc4d900920eec077850b097a3a1a697c02f06cd3466018802f056a0caa1ddc4d9009239ec03b83bb0a1533f6301862a84f7066427b41b5836a09ec0fb4cfb81f63e7c0964ca38cf6011c0618e3a820f328c0fe8107019a04b25c6c1fd019a04ca081c103171933d6022811e99df0cbc0a94ced80a202da675c3950855333607d813085070a0c0fe442d882a10b25cfc5d1173d31e6666823718f1339e26f8412998b114c21944ed89da053a661c457094100161308004995703942164ca3836e07ea53cc42314f1324e20b847b14f1320620e832506e50b461688dc098eb37142a18dba8b170a942c54b97981a150c6194835906a01c2281c4db0a052cfe0518b3e8e2b160c38a48038afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c0bc47e189b61f82410c9d110422cba490c9210602257a69ccce3188a04dc6964ae5809a078237cc3310ccd1bae7c8844d02aa2b92305c6f90c161baa693c44f163133e62e3812099af17d412d4ccf818610fa2a4c5530a923882662c1370406344a659cc6f197208dc6654c8d863a1c1c18b488991120aa409e8bbd99662ae655c83eb07d2322255ccdc907de3232154c2a915720fa41f78bbc9967323c6ee83ed1b9531c66678cb9041a2f22409c8130a152a2e0cb84a4880b064c3d587b5080a254200ac01515151d9600a8764989b00546264bf7802a3a7a410c01510412e6600a8eea8f9300543e44a95802a2a5258cc01516312e0600a8f0696e7005477d4833802a20ca5b6c0151d6d2d9e00a8b728faf00543eb4b63802a331259cc01518e12c7600a8b8095ef00545cc4ae9802a2ba23fcc0150ff12ad600a8b62955f005458e4a97802a2a5a52cc0151671103600a840c8ef300543bc46c5802a1b12376c0150dd920d600a8e18903b005470d40cf802a033a3fec0151c1d00ce00a803288a7005422947e18b06255a3d8c26b0c811eae69987b48f4f160c35847a195ee39ca3ccc583014609623c0c155012205c23bdc57f1c6d00f601e8237034a024c7d786428eb312043b0472b802a04445b3461181e218421a2cb6d025d0aa655a8bb883530e4c6c84173827a32ca05fc3210689019e2bf806589b6255a031cdd71b0e150c6f44061841e08246a6405783fe2962011c4c31ce5005600a87e080431bfc048861b02e50056010801500461ff43c08e73103a12fc08f402380460bc43ac40238ffa02fc0118a5114b61eaa008c1250021008e0118bf700c601844b440238f621e8405f87a7088e1cac3cc806700ca018c0308057095633e440e877b024a176c66e8cc119b22f24262802313220c5c55786d7194a0bfc66b86950dc606a406d832100760b5424182a90846060c41a81e51d9d33e600a8021023d1ec63f087b10982136473885b91a7604823d8c0bf0f6133de20b8372995f028c6574ca38b022d4a64cc77d18612fde26187e08047008c010801516a6046a5f3c20517ed2f662ee8e70979b1df44d3cbcd127f04e45f3427d84fa39ea429c84510a523fe2ba8dac91f723ec47f442d817a01da1dec0af16f10cd605780088133026476142db871e2b9a124c3ef007e0e3c19086a31c920d1a091c0c5061d026665180471c76030c49785e501de034405e8f9f03d23b841e2809902460ef41c68e99035a01a40308d270aca158c2a68553151602dc0f082c305ca295c16b8e2308a60cd418f8249163e1422124c2310aa614fc27a893f134e09245ec8c9905b6347409c8db085b70b6c706842d1c090b6e0c68cf7027234e416d8d4099ef37a416d8dd699333d3c09c8d3c85b7099416d475584ca1d52216c6a30d723c4c79b86d10e3e10b464c4c8382fe1d5263bc42506f12a2e2f384a1151616fc2e3876498e7159c5204097882a0fac2158fb3012d2f66040807d0106320a4b8c30112e12b9e19082da8ecb2b9c3b242db80be109478a4099808e3a640d68ee1194638ec0f480bd018624bc2f2809905b6158c2a680b714ae2f0c5868e228133011c71d80c3125e159404c4b9f866a2e7a52bc5ed134f3f6412b488994ae22245ec8c728133011c71d80c11eca011c71d80c3125e154c6938ca3008e38ec061892f0bca03bc06881e91dc20ef41c68e99035a01842b180b703c208c415582e5015e3d6c5868b9f081a114419a816b02f2394c26e831d134e026452b888917b30fbc67b4099813224fc67c8bd91eb9269e4d38c769ebb18ac302842a9eb7328c0238e3b018624bc2f280bd1d3206b42a68e229c0f160c5f74bd9882e106c20a8e0686f70dec35c4431883610c25e1c0fb1f3e04ba5e0cbc317b205fc5e04ec5827e350229ec53d03c60b8a693c3b31a4e155c0188ec5018607e23b0cdfb0ec21c7a343c07f0d0d249e20a80e3124e3b4a37ac0f10c3e1bd27acc0c1088514a628781c50a5123ee27488fa9c4701840228e228eb7106c3ad4b8b832e0c5c5c5466d8102097c78c42158cda08527abce010b86200a7a9c4b51dd93d460de82529e47357c6d881ff1b0d3a762788e9c9dcb009c08c4edf870a2a2a74fc0c7152e3a7a75ac0550a761a6a74fc5e71dca3a7a755c44f02413a961c680708e9b1d3473448118b8a3c8206bc2a5102101b606b806c84db21cc17988ec84d309b41348d72930711844c18f229cf716ec2d985c10b8e3ac2737c1051d4d395e2118eaa9c2b173c73d414f8102053a655c41b195537f61f48ea49bf7105c75a4b1b848e2c6a405cedf101529e623b8a789b47113c6d1477781d61dda206c02b081923be72b88ee96df0acc5b74b0b88362c2a391c5dd0e45034e07080d28443017411047f58ba21fd24f8c5e713e12ca626d8b289583145c5604a8f85622a3a62bc1dd03c206bc6db4c4d80a239ba592c24b1c29107e20f83e907aa2c943314c4b89b6142a13fc27f0f19311e6238c4d07320e541c88c4a988f315c623839f07363152623cdfb0742311a62bcc571bf902ce0598dd49e9f30e41ee8de09e9b0a040fe4f4b87622a1a7a3c4e115ad3d16309831c9e870a9c16a4f4181f604ba410c4dd10420c5a79fc51510053cee1bf85e3089e126a704c5cf102d315e62b8e089e7329242c48a4a976b) (ReplayFast.packedGroup 6 0xe741cb8d8e835306a46ca4a1597722efc1c78bba942735c45328d7693fb306c60949e5984231442ba8c4893bb04f448d8b36927f24fc59b491b873a0e4c67847d5975604e45d647cb90160c523a0cc6318ba15d4611452f8cae078c29747198b0a29fc20546f587a20f041c783ca8a5f1c643a087ed076e13644ab85d10ae215cc03385390a5e0b1418e83170b8e16ec37a891b05ad1d0638c84d90fda0edc4ab85710ae6019c55085370a7202cc162871307c215441568ccd045a045c3e580ad15722794465874112891d1650f84e914651d060928cb2816702cc3a08745186d1c6638c84ad14251f2e6f28ddd0aea367238cc4cb0f951c5e2bf871883c7078c2538cfd1ce216e42da85dd1f7e27542a4c7ed0ada14ec700843b0712311a0f1c54903c62752206c5dd20320c5c18e840d104517fe2408dda8a9312fc5b58fbe83c717440f18cfd1ce216e47e18e2e8a3b3f3c2a285ff058910362e882ab060e10347a082e708c6152471f854d05ad078e18b8a1103c61fb41db85dd0ac2274c2e8851d0e260aac1828307081a07342a48d4d045e13e404587d50e2d14762ee85d11dd23dac76480c50a3a0c744ee83e11e1209f44fe871693a71c1c38982ab060e388a0f1c1e3123f3f042b641e383c61e2e38982ab0bc20c14183892f1c41078e0f18ccd07121e2a28ec51b0a3a35323c5c91f024a332c66c83710f15247e48f895911820dc410d8d9a8f173c0c46d46578cae129c4e28e73199a39c42ee85990fda1e2c3c78ce1027e30f23c5c78b143630f23c5c78b0b1212a450c46578cae274c4ef4a03953217945a549ef940637324e9c65709921f2e45987ed1f41195e51c87cb126a272c4e1865709d2274a3e5ca3913de287451f87cb142928fe51c8a3c8f970d0453787ca943b28e44f789910dae1a543f6831705fe28e42238ccd141628740378bc9024a255451eca010e0d28e671b8e7293df27bc6668949024a225403787ed179128764328f4310b9286e1cf83991ba22cb46ed4a179dde0c7234dc0550d3527f650884e9144d27762e8855f05ae3f3c2e382c48e831d041c78c30802300444ee47f1858a014471c45598ab20b9a008ca4b0aca296c50e84a71ce633f47388567199a07ac2dc85b50fe2256c0088a1a8fe3129c50b87f1095627f451c8e6b09aa13647c48e1f12ad287659584c31479004600888b0940730e41c98dd693bb3f247e589dd095e12b45018a1d147e1fec69d85730a763e927e5c4a71ce633f44a78ccd1d8625a27e4c739149533e629c853719f20b127e3cfc10ae52cae739894f199a256c5958a1a8e731ce451e4fc38a763804761843b0e9d3f062368a8c94032a340ea8f9a8e7329445008cfd16d639c42ee8fbf0e72276a7dfce710bba16e426c81211e3a255a39cc051023600bc1c38dd70fda15b461c853b0e71280652884bf1c6e256c5008a1b13b6111c092845d0dc218cc0a5806f11611c1e18e83170e0e03044114e378ba21c4c15585e11532394c731810101f60edc71b82e70b9232be2a689f496cf1f5c54b8664906320c454a8b6684e732bc3cc82731d61029605284370a153eee7c089189f7302240428258983f30d461e8575183d3ece021872504b53ebe2bf87dc9eff136473a4f579cf23d5c7bf8e009f57071415c4fa9956a0b127d3c5151c293e967ae82c49ecb13347b24fa180de30e2356c1810d593e7e00d8e86916b081c6d347c58f8a213c0e188b49e2b200c73c8f149733043c08b8b989dbf145476f443181ca10c2675c0e319d539be0718f9e970b17bc5c24ac385b239ba552c17d158605fc7508aa487cb096c1f2825895330aac54c475b84ca1d6a0c0c0e103011c260c1870883db080c0f6418f81c2063a675c41719d53e7e0c1819e800b081c0024b9994ce2e627cdc0530dbd3e6600e80a100a62b327cac5c50b76167c2af4f938bc60dfc22784b30ded0d962e4832b08ce0d927c7cf8909a924e61a089389f1b17442278da3021e2c62091c0c702453e2e221840a9f130d3c6a64f8786fe178c7b44f85897a20827bfc10f08a220d27bcc19b10450a8612582a09e7712cc79d4c7b99aa04fc61747599a52349463d8d211a461d64652435786ae104a7bac26f034e15d4664499b8892266a7b8c19302c93db62f1837f09663da62278f2a9ecf2e2c18b819b09493d962e382af0ded3d8e1628111156925ae1628ef912d53d7e76183b69ebb0d541568d4c9a4f173c693497b81f625ea7adcb4b02353d3e22b8c289c1f0d547074d058436055468246ed862e1414376850a9e2b145c28c8d4c9df716dc2e285bd0b86173479080fb025e03340cb8efa9e0f09d438d4e0f8a2a0d84707444188820c7274ec44f09623a7277dc51903f23b72614c5e718513bae41a851715d13b7e28b8ede89a3144c26847f9869e1fe2767c0311d6f00740ef4eab803202a274fc2ab0e2633b41714e3785560b92711cced1c433d041734e1b9086214270ccabd1015383e2e7845316cd103600e840c9a9b045c6a64e0d99b604dc61b4e0584aa2b9412b43679b4612c41b38eaa9b5b03f40b340159532398c09480149a9b043c0194d4188a2054a69ec0fb05cd31be0488c6e949b1f2452643bb89620eec7554b0988922c247c849cf89b2273a69dc4b11d55273e258850487770eec0b749c9939e13a44e4495f8146)) (q (ReplayFast.packedGroup 6 0x4423685d11c5d078e008853b00ca004423681739ce615ca008c065002205cc09085b91ce213642df83f712ad0766178893683973a14441831482e7019400884bf02ce13640d481730e0e15cc29085390ae2255c29f89c507820f4414682490aae0f2a0d4cf29063905ce18e831704ee1c6a008c06503b20b1415681670e2629746a685c100223d74237835115fd00460ec82c50b8e01940088cfd086617d43ee40ad893a078c49f401183b20b1403282ad022e059c3898a5d1a9a132c2e885c108d617dc50b8011063e08b46668459056e09142c280ad0a4215841c481fb035223240b98c69027a2eca0b9c31704ee167443f8173153629fa0b9c20f041205ca0d4c1a913ba299450a820103463c2c0e5865d0cc2168c30182f5059a2cdc5e883ef069509160ec82c500ca045c0b385d10b8211ac2fb8a171e2a09141f08719063909160ec806509963c542b682c5055a1c4c2e385c50ba217042dd840d122d078e09c87cd179d07660ec81e30ae107660ec81e300ca39c42dc8e730a92091400841d980ca11b41f981e300ca059c1c48a1703b2074429c8533063a3ca44b38d4d08a60ce4673902687e7078c2b64245926a0bc443f41e3863a078c5ec816700ca259c122857304fb07441aa8d4c848b078c0328bd91e5209143798573058617441f9827d07c22af443b43f383a209d4756827d988e275a122c4df1e6211445568acc83c7059c26585dd0ac2078c4e9831483c701940b384cb0ac211b42ee8f2903c6161408b846b03be02dc35880311751078e26f85d1022e118c0ef8031036617b4566416780ca059c0f1891f19fa15c20f1c06502ce0b142e081e309b22a8439d824483c701940b3827d0b0209140f1831c848b33f42b941e382ce0b1415687130a8a0a5412283e11f29004603281e3002109160b38713199a09144e484f312e509160b382c500ca09f4389846d048a045c2c18903055a151421d8ccd07e61e3c4458889110d222e100806f15651e3e3c7888b13b61544537813d1439276e4ee8a648f1f01bc5e2813917bd09f616282ad189e1e3c12a827d06351e3e16281170b8a170414b89031daa200c3d3857282cf059c0ea856c83ef1e3c4ed416780ca059c0fb81d3039a022c6a6832908a6048439dc4bf1f8d07de0b38065039a022c6a68329063a3ca414b824d204e137c56a4167863a075403285730bba39c42368f2900ca09340ea85730bba39c414a81cd02ce07dc55e852f88d61ac21f9c52f0021059e2ee8e71052a2714087846b08c60fcc75681670d620ce47de8293051a35340b6873a827f2c5c6c3813f19812c5e0a4813d198d2b0e5618c15073e3642561c3a10736303a48bc91705ae151418a4a039b020e5c6c2493d8402306249cc939127927062a28d51063125060298368903f207c60b41ab871206ac75d48ff80a206cc2e48c4d0a2e077a40fcd93073a365a3c5c53b162d02ae0558205040e307a055c0ab1b3223fc6d940ab841202aa3a0cb750e731ce4102820918551ce660b82111af10b4639c874105a233723a0c2cd0592338a39cc81f1b190cb66d58da90726309a032c7ed00c906a60d4874080cb0194196873919fa292a39cc06514960cb42e88e731c5e1c8e0ea87068d372b0c18d432d865a1c4c3838a010ada0c5c19684c90dbe007416285bb0b8a17042e387130e450cb619684c90d36158418b878b09911a6e2648a03065a17a434d896b0ada0ab40ef801d062e17142e085c709921c8e2e88f6b13811a6e77b82ab05ce0b9473181df0ac227d2196c1d30992280425380650e7217a42b68bad16d60c5c39183690d360cb47b5855e8e47132425380650e7228042f4856d175a2dac0e9831d1e5209342648a03094e019439c84c5023600bc2e88f6b0e4638f42de87e10a022504178888b9112222a4a0c88912812eb650182ab138a28e41724b17962e0da25d5c413204d2dae7e78e8d06292cae017801d02352b0e7ac8e8f0885287665f8cb50aea32f2501cccd05561fc24e2c2ab0bca0b8c18382ab0bca3882032c0650efb011403b80ed0639019603285710ae6145426489c507a61df448dcccd12d121de2aa8f088efb174450141ab8aaa0cc2032c7ed00ca28742b685990355195e108820f041235120d5c3170a42195c16282ad0e2607ec67e85c1158609f426286df00ce0074029804b16560e1c1ef81ab14fe27f41548201111906ae0d588890efa04f448d887696571bcc18e4a9b8402302411b8bb094ff2ff46038baf17e630045fd8543049129be5ff8c070aea2fd2532cbfd18020e3c5fd4a1d80ca287451fcf6b062d1d063a08c14943b1b7c00e8713058a17142dd85c10b8e174418b89c19c561c8a0d5c20f0412353c6a185751a91019618e83170cae28747b583170ac2177451c81ab00ca074c1268f290bba39c426285d10586046c3f8802f06d21c8c71e85bd0a021f8444489c0835725ac2e282ad1d6e1c8a032c24103a6093411885dd0ac228e479485d10586046c3f8802f01fa0da403283e10a962af45a540658bba39c426285d1122e16f4280806507be06ac50d88790ef928e62e88e8d0a9a0b7454c8b4b13cb0a4c09c828e8e83303c1c78c10835737fc50a8bc113ca27f43a082a9071e00fc0d58a9b18b502ae0558c2d0aea307250ec56d03aa0c5c3c5c78b0e0d286e10481a98352) (ReplayFast.packedGroup 6 0xaac00885e7002a1744085871311fe02dc2e182e716be05ca032c0150022077c410831d062e01942e08ecb058a13c47e787b50b462af20efc0650b820b143918011002a01942e082c513561c1c0cf8b6b0ada16f42da85bf0702234c80c84f70a3906a6266858480cb00540088707035207545468a67103a0b147b183270b7601920d4c1a9018a077a0d4c015002215cc38385d10bbe067c018802f003a11542b68a950702245c2ef831d062e077c14b86c51515067e7b181cd0e550356037888480cb0c5c74484a50336077a00ac011002a29440f285c1058a1c6403281e50b820b142f7801503522e2414687cb0706259c06a8e4b00122af418383051e0e196428340d5804a032469b83cb00be0a4c18b859d01aa05b47b5819f07b6195421287b080cb07942e082c500220054528871903ca170416285b50b7e00440d480651c961f2c18b8f671d95079618e84e5002a00442e88317060e0ab42f382ab1dee1c4c2e88a991eb61fc401382e71106145459c81e4855b12c426c8d3b055a2cd42fb454994a215c2272c70709ca2a84500846f1731139600a8011081f29442b942ad896213642a44015802200542da85c1076e0b14156840f0372398c3f8880505ce28e44fa440f802a170416281a9051a0a4c69b816d106d0d2e2f785ed001236945d542ad802a1704162805100220c747e78abd055a06e43fb811a855b00542e082c50e321c1a032c009079a202c7e7808e802b00442e880650bbe06e400a8ef70556398c7ad87f117d232bc17341df8f1e0c7200ac065002a00440dc8a3c802b15b400880650bbe06e400a85d10ac21c1c2c182ad058a3c1473181d303be293428d8e3d0ab20c72156c01500ca1c1c2c182ad0696074c0508c4e869700442ef85c5037217447ad41df810a0d2c207406580ca1c4c38c801100ca3bdc38980150bce0aac2e881df03ca1fc43018f5a83bf1744227810f036623fc73c81de881b021404580bd1f150d2e04580bd1d82102a0f2c2ab12d502ae0558a1314d208444fe40658ae20054032834b0112021452e8db703c90d2e00884e5002a197402882c30ae617441a54065802a01942728eef0d261b7c1b6840d1e521a942054693802e02140458a5d0816299c34946df89ca019400a80110ba2178c777865d1e52014416186df03aa1b1c76346df8586178c36f896a8cbb0b1432e8faf0ae51b7e16185d1103a23fc2e480fb0c07133476f45599e523bbc20544e58ab213942b8455994ba299c2b944e5802201942ac82c500a2398c27245598022178c7b244e58bc61f242668f2a83cb079452e4065802a15c4008873b00c907962c1840e80cb3c542b940158022174403287131dee0aac2f3801503723d6c3f882e70a9a072a00ac01100ca179c15585d1002a0cc41c2801100ca3bdc00a81e50bce0aac2e88f5b0fe215620f2c2ab0cca2b042b940158ae200440328ef7002a0aac38d40158236009c00a4065802201940dc860303ca1b7c2b6853909c91b7e008894f0ba210141c0831d062e1c1c41181d3018a2ad20f2c011129e12440dc86df003a2a1c1c285610aae079418e41c98392083c1048d4a83cb00440dc86df002e1c1c59c817b0462012c01a8f9b062e064c0f2887f0f321f345ed8bb717c605b441647cd9e3e080c6628cb88f330bc449a41e58876229c3e6879900de3c7c6958c31176e30dc02e81e51d251e660378c31176e1e6461b47cd80de072417887d5134e1e661f789388c070194301831d002206e4383824d09cb1394358478f90460c5a301c0650022180c00881b91f3615b454687068e9f02cc056c9dd0159180e16285c50b8e06e473185df0ba228fc48b451d9d7a1292206ce950dbd01962b8831d002217442b9851500ca014416181d103aa259c52640658ba200442f1831d058a171c20685730a3a01920e4cc0104023052032c2ad0a4210ec26689fb18ca1b7c500804b158e180c03281c88c07180c3a788a704020824601451d8ae20c74008851d0e770b0c38dcfa70ae514762b982c5055a004428e83811a9a299c52e451d858a171400885e30a3a3e742af471983aa15ca00ac2ab0ba2133400a46618bc62a542af465d80a62d52301cac3103d168e72585ef0b6a16fc27f8eb3094a032c0bc459d82fa05fc7de8ea1051d161608a89fb07a51526379850a8997392c3fb86f6893b11b4632440d84ea19aa202c54b11850d4632a8e6e82cf0d440b38393073a37ca1a8cdef187e0e5c6f6434b83a2145452642f58846106462a4245886617d422540118fda004412282f5022a13141a58317063a09dc7db835087ef066c202435180220bd427183f3062d0d2e18b831d04ee27443898f6300622df43cc8edb013b027414e42f580220d2c18e811105ea1c4c15083f685eb004408882f506960c5c18e84dd06a20a841f943f7862e13741f9c179032629b21a8c317063a0b142e08b53104a3b6c4a8434b8022091408a84c485eb00441228115099109161228e7312350b361ff87de84fb17444e68a408493145477d41c9987237846af8d9f1922361c11b81c8848b00441228b271481091600888210022045456d83d30876138c2b9857f12ad08b67ac802f07f22e520f1cced1389059e620838f188500463f6816700221c4c38341d994063032032c1d9110100460b380650022078c52e827d00ca))) (q (q (ReplayFast.packedGroup 6 0x2442205c2f3120d0cfe155840b05be073438941c98bc2072473884bf0986129c528833f00221c4c0df84d30d261b7430685d68d2711843d08e690682271a2ebc96f0a5a0d044cb44d38022268219fc1c90bae1b642f08e71097e130c2538a510b961484349826d09a622ec18e86c90f7e184c0518363067e0f02269c84908ba1b5c73282f3120223f447284d3101d2126224844705e623e2349c1c90bc239c425f86928db317847388521097e294442482ab0db12126372889704d91b962f08e71097e0472349c2f311ed175e0e485e11ce2130c25f8a510bae1c4c0df88950d261e8436e860d0a5a25bc1a0887c8db314344b545d78392178473884bf0986129c29088530bae1b64424886910ce112450588708db3178473884bf0986172c45d831d0d921efc30980a310f20d8c1e045d78392178473884bf0986129c52888951142201c432887f1136282462c86d90bae13a409c86e490a7178473884c3097e129c0e38855112a219443f8982909321ac17988e6839307243de8713039a26c4421c2ab0bc2004452d856505bd1ef647f88a68dff243c0e28848838f071c3de884a838f070c0e388548de3386c42181c3116d102e155850d081519565bb8e85125e0b94066812e8a1b0aac3898111021602dc5bb44ef90da0bcc474440b9cc60b7e16f89f51a7a2dda16fc2e505c63bcc7a041c99362178429081c905561c4c0088ef919da296c5bb41c9919214840ee8e730b9624e418e83170512184c182859f053a03c4205891b10a604f4169847302d6129c246849105ba0b7c6b389170392247c2868e6f0306149c32a86ff0e021bc4317863509de39a4466897d173a27da205c31d062e0c1414e80e901e2246c73984bb0a420c743098e670fc638f4205892492370c747398613117614840ee8f4110a604f648d8bdf027a3282424c90f038e212249cc8c9126f22ec270831d062e0c1414e80e902f2043418648c9863a047481a85211ce6184c0dc84c11dde13e454f84f11e8238fc46448538a42214a492c52103ba214c290836310f234540a18bfa922f01846024657922e195a48fcd1104122f7a48dc13902862f1232bc65717ce2fca48bc20b0402083c60548ff85e6241216fc48905bd23562b684c1023923461598bea919325cc056c0ad13911fe625981130ff1230e25f8e7291770c1c18b47b38f66117a026c04d1dcd10160de8404912f0c7418b83071d521b22445ca2d01f62dda36cc6d908c11f1629087c48ecf1d9c48748899c9202fa43fc87f06822252443c0ef0825221626e831d062e092c1f942d78bca0aac2e88a990fe2040451682e503ea154c2ab854d05ae3ec405748838246153476e488186fe1794259844f1e76128409584f6906f2df47ec82e286d3005c015836908211fe63fc8b628d171a2c7c847db8146138c3ed8178904b04dc553481f8146160c00887e1170a2fba40ec3b10abd20464088c9d031a343a408c1850312337a3edc0fd14f91eb63d58c4c8e7f16d439f47ab80621f6a0cac1950f551e8e3d187ad0619202e3f0896a900b10d426d84bd0a151ff630d81708e931d241f247f589d232a222fc34308bd1f7e26c8c608fab0bb47d547cd805e3d3a0a8ce4b00122aec2f7819b09f6122c28582770b8205442da831305ce0eb452885570ae11d862f784f30a1610d4813876100111f2e0718e028f83235459247bf8d92093c4e647bd838a22ea3ddc37f096e3cd23dbce6106e503660948f20812f036404b474980961d22391c9d10ffa1c8a3d8c5c30b7a20423d7c36106aa2d9a3d6ceab0d911e8e26e87908f1f113c6d0878e8f332dfc004478f953e30a408c47799abe30e41068db08ec3066c27d475788b624841b8892c8e9706540674749880a029c061822e8e772cbc1df87b48e4712dc593471b9746355a38cc32b0a3d1b9e2a68f5a887310e43f646df8ba21ad2363cf610a15182e305896e8a3f06cc28f42a1809a0a82352c56300211a4e22488968cbb07ec0f58e0a8cb30b140e68d4c8c3f2b4c0fe8281063110e621c8e3a8c07045c69345a9821e3e4a2d1c6e71321161601987c901f6127a2acc0390b5114761a187bf0a490d36051834d1c0d13c623684f08283051c0a044f19656250221cc4390a15139608b82ac82830504653422d97c608b469044a58186168222dc92506022592202ce4f04a9052669c814918f50ab62298f8e829305040a48bca845b0e4c69141e5976a07940a1813917950796653813d17c906a679c859a80cb3a2455d84a480231fb4008401586621282008c01500ca00444e884dd063a0c5c183830514da05ce07480ce802301943898011002a04540b981a9063a179c1558ef703ca15840e582e3157a0c1c1828f6f0ef2409a0f2c5ef0ada079411881cd04962bdc1468381170a0f2c2f785bd08e60f045d08761045a0f420f2cecf016e2b120efc48905cd05ce0328713037e00442f38015022a0aac77b85d102e6075436381df011602f459f861f0ae6253c253856d03ca0ab43cf87ad0f4623443d742ad8ba20aac202808b010a0ab42a687f516be111444487c10f6e116c3de42ad8166022c0428a1b05521eea0f2c7490ea61d5c468874a83bf01941558011002a1744389817303aa067c586856c82e70054032810b00221c4c0b98eeb12ce0c720b9c0651dee1c4c4b080651dee) (ReplayFast.packedGroup 6 0x6d45698252855b15fc708426d8e8627ba133cc8b176e0e4c644422780b2017c61941f5884e10946ec41f1953e046454b8d3c83970acc72e41c98ca6157a093cd8108463622056c05d04cd029605680c5018e07240458009061e049c0088713017a021400b80a51c762c1470c40ab811602243af80ab0ff5072605681cb03921e740f88561014907c615580ad018e031405e802714d6048c33a41cb84da072605280ad004e049c00881c913a22a6425e84d919f2255a0e4c127015a00a442187e8824f02b409386930ebd049e09380ad002e009c0dc811e824f02b40938027002e274408c412783ea02b409380a50ace39cc33e84c4824f005c77240a5815a02943cb80a5015a00a409388430fdd049e05280ad0ede0bcc3a940ad815a072c093856300220cd2093c227014a049c4db8a51135d049e05682ab044e179c1be87130b7e014422981cb0a7e11cc008856506fe0f2c29e81cd106e0e0c15681270fe21eec0e4412780220e34163810b11761cac186831f1f7a0ddc35e86bf1c8a3ff475781270ab60a3c14382dd03e20baa156c2ad110114f6008837f0bce1c4c0288ef9016e3a7c7b5866086fb072c11380ad06fa1454574871286fb089c05682ab0ba2072c58686e500a214f405280ad06fa072c11382ab0c06267c3728051136e174477c829b016e2a545168b5f0aca1fb44ca886f095e1d021bec37d015a072c11382ab1dee1c4c2e88b0d0a7b073452680330a9a134a1bec0ad0396089c008837f1dee1c4c2f386df19da3a7c2e18f6b11a5072e05682270a92179c15586550e2601440e5837d08a738ec04c8e8305c50df62cc8efd07b5072e38982ab0bce114c29e8473058e00440e588b9071a134c17182eb070620d42cd831f06fa0f2c21283731e2215f232ac0ad0a92089c37281d180a2074436c8ae88a93152411380a514c226da2a4c227015a0044154ca5b0ad509f629d8712844f09f411382a9066b15844df42df853e1e0a154c0a5136a09f611380ad0022158c05680a5044e00442b28a46844f02b41138713055214e438982ab021619542f085b504f90aa638982ab021619542f082a8844f152416f80ad066a1b9422981d1062e36b41138f390b32237c41f89931496341451946e58e2602b22a4c2df137d114e0ea871285bf0cd405685e105560b7c0e88712866b02b419a80a5136e0d3615585e1067e043c32a8712866b02b40e48011004615aa0e4c0ad0e2607240e680a5108628da0e4c011055602944b587b3146d05ce277845309a902b63de80ad004610e2056c0ad066a1ef4528887503920c7445d829502e5072605287bd066a29440e480ad023a16041a68d3b1b4614ec08c802d0e910cd62a487bd015a029437281c910ea17342c08335063a273445d8e811e82279219ac5490dca02b43de811d014a07242e685810bca136440b852f0b8200947438fbd0f7e203c1c18a9f0eea0f7c2a983cd00123b3419a857512060a4c41e816d0519203e2e08fd9106e00b45bb47bf8b8216042f28f3f06ba2a7c08c8775159a03ec2a9824b015e0b92372c0a50ac21efa2a4c7bd0a921b923eec59907b51b962b880ad0ada1ef42f088c30dca328c2de85c104da160418e88bb052a1b247a087c904960b9c2258ae303f11b9637287bc84cf069c1338cc88f93028c1af47bf91560bcc48447b3898239ca373c58107c91b662e685c30b7a145c06cc5e7152e036401945d78252134c5fb81f88a5f16040eb83610fb913be2c08519039e112a229c5c30e1e114a269c5e711a102b6056826c82e705cc36440ad815a10e626988b288170d6c26a40ad815a225c37280ac869b12c477642a9814a291a056c0ad03e907260e488ac83eb102c45441c985e6242a056c4ef015a15840e440ad815a39cc72981dd1cfa1e1429c853b0ace0c7418b81cb206a3bbc18280cf01d225d41ef8abd0a5e218a056c0ad117639cc0fa81c90ace0c5c18e8305053a03a41af834d060a0a740748613204e0aa4453434d970a10e2154ceef0bae0d341798143055223d22ebcaf113e910e62f085cb11dd0d7e2718a6c869b247c100820f17c107d649b80ad823a0c5c73984b51dd207d42b38389063a3bbc309834d12e611b4056434d862e0c1c73984b51e8107d646a8e7280c3245c030893c83a70d4c1af8a96839328d4052c0a503922002052c6d90bae0aac0e485210f7e17941a680a51702074c0cf8455070227c452c81f505c60a142af41d39702044438985e5055602dc51682e30256074c18782851c69074e00883050e4502961a687bf0db2175c15581c90a42029438981d3039a1f2415687f10f7615ca156c713039a074c15640a5869a1efc36c85d7055614844b585e5055613647c68da3096210e43898ecf016e38f41718e19014a26321a6c7bf0bca1b642eb81c90a421b9c08a87130216044428681bf039a00cc420880f137a1ecc1a685728f671ecc4d1480f910a1c4a373c7bf0bae0aac40787750e26026442487f113ca175c15585e50e26074c37387749093175c407871303a60aac3df877503e6072436c8521055b0ab42b9480f8bae0aac290880f12d51ece3d9899c8dcf1744373480f8f7e175c15585210e261dd408b80b68f7f07243d0c5210ad5180e08786028eeb179444546d983922902349c2f30ee9175e0e4891105e6072445944d385e6)) (q (ReplayFast.packedGroup 6 0x3bc6068d17028a361c78f80c11e82124424980fb01622c4c58a838d0c12014c23688ef02360b3453e4161877e1a0a0abcfed1e3d03e678f8f4108e6124418a8d8081cb051468b40e1828a3032067c1451b0d02ee6068d8503b20e743868d7e81633af478f40af903e028c2c184db06ae1f6c70340ad844a3e02044c565002101e62f08a61067d01b654b82e880d702941db40038bde08bc1f385810462000c7ec806b039e090429d824716fa215c39484130c520f2472583dd07c63c3c1e08d3707160a341ed8425007e03e4036406b80063f641178025019217042de85b50b7e16042c6835906a63ecc69b82d300d62b1412d406b9fb20bac02e808907ce08c4768809f0802090c00483cd07a20e2c20a80e503fe098403583db150e1b141e583d9064a22740c4859080d72c2c450815710c9000e2de8715045e1604118800304b220ac0f78ed108021c940048abd07060f3416980b101c20bfc2148fd3034a01e446e828f0aea09ac02d8cc8800717bc2de85b5045e160429d8411000601ac12b872908263e7472580f107ba0f6c1e580cf0c2234dc1c1827705d6157c143854305f2263a035c09f0b7a1c540bd822f1e5216042de87150006027c118806b015e17bc29d84091c960f2405680bb1e1e38ec1c58d3707060a1c1e880b107c60bac17c84170f9d02ee7e2809907b502b679482cf0bde14ec2048e4b0792009406480bb015a02641e08d3707060a1c37a80b107c60be45c3867c8177161c1c58b49169e2b745a281611682026402f8321071e2aa458886c11d7102be2f7853b0812392c7948025019202ec76680af0c6e05f45a48b4f15ba2a945a28b110a86038c16d417d9d9a02b40bdce3b01c3167414940bb850a2c0a056c5ef0a7610247258f0f004a03241f38e3b0dea1d6c1e8406b9e523acc1ee80091a6e0e0c1c58293079a3dac0be80e107b602bc2ba8421015a0baa001c5810bde14ec208822f004a03241f380cd018205ec001802f159a2de471e8f2903361bf420483dd1ed60f041c1838b05260a3c1ec83cd07b60ef431b884701c2016c74b8590800716042f7853b0822073c2de8715045e08c40eb82df1e5201ac0018319060e066c0fb850718e501ae0bd80c1019a16f42df8eb307ba0ce400483cd07060e2c149836f1d5a066c37e8f6b0176038448a806b1eea0baa001c53b1e52030406685ef08220094064840907920cbc1af80030dfa31b469b83831f6a0a1a001c025019214ec794819902f603040ce830b058e38ec01280c900060f8c69b838307160f6414782f50162097c7b94199818216d42df84f31576066423984a1059e1c741f183c1050e37fc1e88293082e39846fd435f818203342f783e71896141c38e8199178e0f8c1c582871bfe1bd41e882930162105c0c08ed285bf14ec2f7822f07ce160412b872908263e741e483dd07b60a341f183c11a6e0e0c02f8425007e09ac3348292845f173405186a312be03f4736835f1d7e2dec066834b045e0b7a351c95f01fa3afc18b469f8fd60c32277c4ef0dcd19161538d7b06021a7c32282d48d431784008863d0aca1ecc19f463d94b600422ffcdeb0bfe33822c6c5cd089617b42e444278a760d8a1fcc32307da227431e809487af11b453e43d3871a0e221bcc58d07ad0c5636583791ba2150c6bf42798b9a15aa110c84d044234d459888bc844322b469a88d883ef07dc00e86a1005e00c41db822103f635442a2828700120c541c58e4b163a217c499820b0dea158416983f914ae02da110c01d0d420edc0fb85bd0b6a00bc01882eb044209e455e808f1c962c741f1855f07821bd41c880f108860f4c2b884b90262109a13cc01d0d420edc175822107b600c41c5820504f200241e68b7d070615d4458427987b60bac2de85b50792392c1f1855f0a8622ba110c02f00623dac42b90190e4e0a1c0048383061a2c0c1648fbd04f20be41c5820510b107de00e86a1006207dc6a88287138224820fbc1f71ed64064393828700122c0c4908279063107de17585bd0b6a00bc01883db03ee14fc2af836f07020cbc1f18009157a2df475f8ea707160e0c79e82208d43010c03b80ef1d220d2a349c4dd174d1a0e34189de8bd717ac7c846838d060cd4478468392ee0a944ea869314a224d44e582ef06021a0c16a4693814a277c4cc89d50022230c52888f113862a444e542fb86020bea1d7c3af0f051a160e08b70885b005c21641d783ae073c019467d810209ac573462787de0e3c31386b31e260c8435183470a7e1e821bfc32b1899051e0a3837f1f4619d6052896286ff39440f48dc1027633543f6815901de0dfa331c71314f9051e0f4814700ea03bc72887ed06ff1a141d98662828f01d409c80a50cea0304076814706360dfc65d8cd10fda082c261886c8ceb011c71d80ef01823b0c0f48e530766051c3428662828f029409c81471d7a338a331cdc1190e36fc6dc87d91b7519860bc80fd19e9195e3e2884f11d60704463437f86fe12ec03d8e87018200640964655892204c2329c6570d41180e0cb8f408b8730d42cdcc3b099e2f6a24ac3850aaa199c24a8f08855b17341564357886a0d5a2bec3ef1c4e1a8a2adc0c1019a0efc5684549882a0fa4331453d8102294a213c9e5076d0dfe0988133003231b21becd310a090dde14d80f11de10cd6008899884a7) (q (ReplayFast.packedGroup 6 0x1c20d841702f6362a003c0071b0e29cc0ab4007803e001c25380010b76171c05e804900b612841938a971d21016e00085bb0b8e0b6408284990ded007e68b8d7d003e3034024805b14e6361a02dc01f181a03b46ba8263009e31fc03e8473000202ec0778d85018202f409d8cc109323af46c08a9700be0c7c3db404f81ce303468b801f809e033a003c0e51819000668b8001181a007c06740018182039c63f8d1702ca039c63f80ef1b0a016c6bf83ef000e360400f8d871a2e03b46ba80010176197c31586051956362c09d83b31c621264660405b800e36040008b13162a0c9c1d48494800f039c63f801f1b0e03bc6c2805b1afe001c04bc3e707d619e46c1400781de361420b8d17003e361c05d80c119d61b443678f131e6e0254003837308e611ec0b0409581ce31fc04b8d1680b7345c0738c7f017603bc6c280d107de00fc67586d10d9e3c4c3598f37192602fc04a8cc108b205ac555401f8002007c6c0805b18fe027c6bf80ef1b0a105c1f780bb01a22c7c239842b1c4a37ea04fca7302ae000204bc0d10182059404a405b8002039c0ab404f891a04dc660401f80022c4c58a848b076221dc1c4400b8762123c24386f8800336240008d81001631fc68b807d00be03bc6c284190176034400f87090d9a016a00fc01f01de361420c80bb009e30340768d7504be35cc04b86d10d9e3c4c8298f37013e360c19283eb190222742408d031d42330204fc0ef1b0a027c3548d47035e215a04fc3e707de027a04bc0bb01de3614068805a809f03bc6c284190176034402786d100b710ac1f383eb07de027c6c1404f80d202ec0778d85018202f45898b151e26051478f80b11b0e03ec7a084730bce12246fd8cf71afe0c7c2368c4d0cc5007e02f80ef1b0a106405d80d11b16345c00f8d83064a0fac21589270da21b3c02d905306f1007e6c5801f1aea03b468b805f017603bc6c2804f0c5a1b442ca805b817603047898c771cae11cc0b0404f981a345c0c1807d01de361420c80bb01a203043848f190d9a3c4c0a2842b1b0e0f9c07c805308da0ca47f2401f80fa017c0778d85017609943e58d16801700046c0805f1b1202ec0778d8501d235d468b800b1b06020c00f8d8b04ca1f2a00fcd83064a345c0748d7501ce303402f80ef1b0a362405d8587009e007c6bf404f883200ec2a483e905161b443678927041a1acc829825f068e182c6fe401f9b06345c0c180e91aea039c60680ef1b0a013c6b9825f00b6007a027c04f1b0603a40738c0d01de361404b80e1048e2a72070cc0d0ca615646a3409781de361430b8ed900b60fd2005c0ef1b0a106405d80d10016185c3108ed90c0a025c215831f01bf0f9c1ef400b81de361420c80bb01a2002c7aa409f8cf235fa04bc0bb01de36140748d750862362c0738c0d09d6016e29f84a48017345c073805f01de361420c80bb01a21b443668f1300b61c24343800b1e3e340c1b984730205016e0748d7504ca097c6c58d7300b60f7c018885680b703a46ba825f1ae609946c580e7181a03bc6c2809f07f609fc6bf865301bd00066c4800100b6392c6c1405b81de361420c80c100b61b443678f490d66414c79b80971aea03b468b8c0d028a3c7c6c384911e81025e0778d8504c6099412f8d7d1b16038463f809707aa197c267816b1ee2340a070c0e7181a362c05d80ef1b0a317c6bf803b07d2037c1918dfd068e0834305405b817603bc6c280d108560fac1f48c7f1afe03a46ba826501c100066c4800118fe039c0748d7500b6303402c8d1701de361420c80d10d9a1a1c0a28f1f1a06100c6c3405b817603bc6c284311b161544252400181de36146c484190176034403e80011982016c0c6817c8003000468b40e198be362a04bcc5f1afd000603e80ef1b0a362420c80bb018605fc23980e10e1201640008c0d01da35d40c48d83012e08c411c82351a8e1e346b9418980b230341d983e081c302ec0778d8501a21b3421583ef07d635fc6c183a507c2361c1d480e082ff36240c1807d01de361420c80bb01a205fc0bec6410d9a05f4215417f817603bc02c8c0d07661e943d484910a1102ee0778d8516262c541c680bb1b0e0e841cd8395181a35fc6c080ed01ce0c9c62f8d7518fe345c71f8d8b04ca066c6c481890306199c0bf849700b633020cdc0ef1b0a02ec6c383951b020e6c6bf838d1a2e1c840ccc13b198106260778d850176361c1cd8d7f0742303402483951b020c9c05e8a9701da14240ce831b125235f20bfc0ef1b0a106403e80d10c2a05f61f383eb1c9a360a05dc199071a03bc6c2817f18be38c42a88491091602ec1b68cc11b1203b40738ab90ed2016c6ba8c7f1a2e05f4311870904be08ac6b9417f83320e346c5817f1b12066c6bf83a50922330402d818d03123c7a0cec0c1018602f454b8312831303bc6c2841b01a203b40738d7518fe099403e8f250311066e0778d85083603441ce8c0d01da039c6ba8c7f07de10bc0be417f81de361420d8199071a034406087471c66122c6bf8d831c7e0e7404183e9005e303407680e714f6345c6ba8c7f198205f4132805b02fe3c920ccc38d01de36140ec8d81071e2e446bf4189809205f41f383eb1b060ca43e3417d8d52394c6a3417b98be36020b2c16b02da059468141619e823302077c0ef181a345c0a28d8702c2) (ReplayFast.packedGroup 6 0x24e0cb896880db2e5c61e406985e20002027c5130b12013a02dc4170af9016665c8bf9026e344a027c21b054e0bea024ca4b13d61344519403d83aa0a6a01dc95d05e222ca01bc9331a3d00ae0f48675149200045de888f03ce251200fcdfb007e0fbc44440018002345a009c6b10999003e08e8119020210ca006c5790f59001e07d83d68003000400380751819001e03481451e3e361c07d81571b12001c00684910caa040c3ba8d030d5633bc1c48d7f1b060eac267841f1b0900360038069028a361c0ab8d891e3e03ec06d8d81024e013c681802b001a016c22c846d1afe182401d8321001e046454f804b18fe05b41fc89e101be360a007c03b032e35f4681807f030603ec06d8059058a06fc0078f2917162bb463f823104d205b476b400f864200ec03f818301b601646ba826303023c643578f1306920dcc1ba847308fa11fc098881b058e0bdc069400d832e033406281271b12060c07d80db00b22c4c58a816b001a0b1408a8013003e1224249837f001d007e09884c70bc20b8a009c16b1afa340c03f84dd062e05e47d686ad1ae900360cb816b019a340c6c4818301f6036c03483d71afe182401d800f02620b8c2e985e1001a1f8c57584c7099231fc4a88bef07f20f7c6c1400d9a06049c6c4846b02f211640b581971afa03346c0818301b60164034800d08fa012400f83210076065c6be807f0306036c02c8069035e00dc1ba80130c3201c432982431715004e0d78d4703420c846be807f0b1e004c1a480f70a46180438240378d723c4c2c78f19017e098c1f3891d1ae9003622c8d81064200ec6be818301b6016403489cb0d96003425e86b90d82007c47d858f0c4206bc1a48071038a351a007c0690c1235fc6be8d03024e360402c8b13162a11cc2448493001e31fc758800c8057013c03481451b0e055c09380071b12060c78f80fb01b601645898b15016204bc2f3847309122d7c0158c7f010a012c58c87d7006e2bac25986c30add00de0428d8116262c5416281b316361ad412588331ae635d46bf8609012619b2015cb15162603ec0978b5f0912179c68181271b0236240c180db006e05b401e8095011a340c1628111022a025c0bc802b0116138c6c183f90a660dac6bf403d806e03ec097847300fe016400083d700da35fc36583f91e2600f46c1409796262c540d98c4d10660cdc6bf83f91b05025603480950fe211b469d84b30c1220b204acd8900da047425986c3105d016e3f8811c809f01a40a28d8702ae049c0038d8903063c7c07d80db0322165c63f804f02d6058a027c103091211cc0658d8101f601a401b804f1b06016c1eb806d1afe32041f68ab080b711cc2f380871b022c4c58a82c50366014477588330d6a35fc304823106f61b2a027c1030912032c2f3808701f62c4c58a8607189a0b1403e810308e6064407d805900020f5c0368d7f0d963c4c01ecf1904ba2c0a003c069028a361c0ab8d8903063c7c07d80db00b22c4c58a85c70b7617140038c7f00fa00dc02d82d905620aac6be83d71afe01b401e8d81024e02540278ea11a05013e6c4818301b605b40274095819a09741a28f1908e6024e78986ca809f05346be80371b1201640278093009335cc1348048812701f411488570462362c04982711e4900f607d8b13162a12440978103018a340c0b683f91b060cbc67783e1189a20746a38857007a35ca036c0fb07ae35fc01b8069071a182424883e11c7e040c6c18a9f1a0605ac1fc405b800e31fc03481451b0e055c6c481831e3e03ec06d80b11d12032c6668655019a340c2398d81024e05b4027838d00de07643048e1d00a611b46c1811f099e0044435404f9a0635f40078d7f00a611b408f82c31a8e00f473d8d72801f35f401b807d00b2000436586b91e263cdc78c809304c608c414e8d74800f17142dd8069028a361c0ab8d8903063c7c07d80db00b22c4c58a804b000e065c0c88d03009e333432a800f1eb611b425986c30c12277a007c1271b0211cc03f8d7d00960214000816b001a06ec019831f001e0dcc7898f1904c609c46ba8d8b04860c5c14c400f871a076430484011a6500366c0807f1ae609a40c38cad1f2e003c0068f130cee190c1b9823103b21a64304404f8322340c03f81971afa033402580851b12060c07d82b105562a5c0958119023e0c7c0b5846d003e35cc13482f9009225fc2678d83065e360409386091125012627482f900fe057c32484ec803f35f411482310486091c6ba8653031d001e02580850b8a16ec0ab8f1f01f62c4c58a80b1068a0b6415882ab00da11cc2488d7d0b2e047c18f8d81024e340c236807f0c120dcc7898cad1e3235cc13888571b15000605e80c1000216ec0248c7f01ce001c0b580b10556012c0f840078002012463f80e7181a03a46ba80ef1b0a001c6c484191a2e060c0278593029e35cc0dd801f020a030406180b10556012c114809b0231013e0038d891a2e03bc7378d848093001c6c48d1701de361420c80bb01a2012421586d30b2639bc68b80c102c901260778d8507de35fc07780971b09007e0738f1e800f2c7c00f8d17000e360424584990332361a003c0071afe039c63f803f01de36141f784731bf61ae479b8094803f001c6bf80ef1b0a303400f8d811e3e12346c387d9009e31fa00fc48b093204fa003c0ef1b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x15aa00bc0d909661b54052844f0446005c8138009076e3a0c0ac401781b212cc227822302521b5405085e70b9e2a3c00b87f9106236842fa81d0802f0364259844f044604ac0948f3b0e26005c06381190e4613da0e8c1d10e9103660ec808b8142075c33285190b02022c36a835b1e8e14cc3a4408b8142075c33285170a32113c05a81b9014a173c0ef84d909be022c29780d88117160405e842d1f722b0421e85350115077e0eb8aa083b706e42b841d78bde39d42de870f014a3a1c1db41d3876e3a0c03b415182a204620e8c01b080902862e282ab0566074c050870f03a22c0408c41d183a6071e69d8a40814302840e982b305620aac0e3857309663d1c0e88118838f02840e982b305620aac22784b503a229d2050c1d305660ac415581c709be160c20880a1006604641978b3e838f0acc15882ab089e028408c81c712bd074e15982b10b82014c0e9808500661ebc1a781d883a7014c15882b303ae00cc1a781d303b306e42b941d785560acc029867f0231074e15885810a760f92050c583014201441f241d1889e36842fa84e108e21d220e3c2b317aa202418641b7838e235a0a8c1290bce05440db83a7198506de1dc81518032009c01680a502a206dc278849d1ebe07420dbc1510f9a179c00c81291986390c76181d282a304a40178019004e00b42f38e87036e25046978c6b021e330c2c281d70bda05445bc8e3d16fa381431241d78b9e04a42f38cc3021e137c3c78457056639020e9c4570566029426983b70ab906de00c8e8708ae04a4159802f0bce02942e68bf709a60edc05a81b6813302641db41d18b9a074c29a87648117022c0428bbd01661e7a0e7c6270e3d06b60d68ae4834b02c408e419d8186110a0cdcf430d161a5a09fc53b118904860908f690239048654f8384816307a43304021824204fc5ec894f1ce6066c01080b111c624240928567034a1a0a058c0110cba008c2b3806912a900860cd813f1ce216e45ec894f1ce6143c0e780110426197467e8023199a06fc45c806917a6254c410802112920674223851d1285008640c80b11cd623040108942839f048409f8bd91ce6238c011861f00d106961b884ad07a63334679419b824204fc5ec894f1ce6253447e865d00d2008a090c1a5056e04fc73885b917b239cc0cd8821024204720cdc0230336254a0ddcacf10c506960d282b71ce216d473981bb12aa14dc0e788211c1204720e7ce7312a506ee09f8bd91ce6066c01141a5867604fc0118529038a1c0431c81a185e60b020ccc3ff087504fe09f81a480c301840008d61040630ea09fc199056e39c42dc88210342048426c80530232009c09f41a197b227fc0cc8bd9129e39cc50c89d912b106665ec819913fe073c0088e711ce62f6410981a5104206842dc81bb016214ac709802312b227a441c88db024a0bc463741cf97b224320ddc94f1ce633320d2cbd9147506865ec894f143106665ec894f143211645ec84470332004467e8567037e28ec521819d13d20d0c57d845e833b00442b38e710b7616d4410880a8333066422c811c8337079c176861f000106664108904831f2a7c71f418d8ec214120c4c2f11261061e3f28c36830b2fc47628cb083030d8c43c817f979a32620bec0a5061505ee1278c8c82e700a400b81da82db143c3ea81c514450596001871682c7137455041618022159c350415f83a2145457440238046229a00fc38f003d055e02e853c829f07ac129414386b605ca09cc5b7027103d60c280f4827f1bb418e401588aa005209cc5af0f6104c602a878a804721cc4598023104212fc26188950022215409c80a505de2172011c8070eba22cc09f88550c7a022400888af0986008c67e8e7110ba33342b381bf117216e40988bd31156225428780b10a56212c44680218042149a09fc8b3056e0474461885d05de281c3448695054604fc44d82d50602219209fc80711660adc08e88c310ba0bbc50386910c3622841dd815510c904e6459886514a22a4444d4131858e18f4008808911363334457865d095604942ed8131088e1b7436b860d0dc6120c24284e7114e130c2818cc70ace22342a08525115504c631e8991113504462e885e1055639cc389850d0fda044405b83b7024f077c35a407985ae01e2080c207000103e6021807b1722221a07bc2151f0101a60f3806881df0d643bd40ed808605e2072cd1914ed003e1ad84d9097a014400740e18cea004421c40df9322118419e89ca81a7014469f40cf80062a8205fc517089502ee45a8c2e816b1734797403b814a00ea058c11709ca00c40e68fa8813f010c330409b809603f40ba8118812f025c42f830b013631140a18d2c8137025c185809319f60b4442d4097812e024c05880930616025c04f809b021619d44b4894f0261026e39c809b0286305a04dc201059208244898c0315da309417c8bdd0e6225a204bc0451caa024c67d8097040a026a058cd1b04122fb204fcd8d0412311204dcd1d0272334a04bcd1b0272331a04ac3310935024e33a809516663d346a882810622159400d80770125025633a8095012e39c42ee8ce91c5237e204bc85f012b19d404d80970422083c04a8d5281372f645694097812e2f64498809b04163d346da81fd01860b2c0ac8cd2813702645ec8f4d016a358a04bcc2b0416300c04acbd903d5) (ReplayFast.packedGroup 6 0x454128801280ff1404340883a80e7031c08780270252029400e8011016617441db826d0e26031c2808377065a01e404684dd02f2021c27f810b022a014411382ab081e040c26485e102220d345bb8231039a1f845c0807f00e606043b9826503ea01bc6188bc9190630d2063c079022a023407e871300a2009c052801d025209b405983b7055613142f38123016e00442e8829f0876103459f80c7033d02de2f382ab0ba202dc093412382be103421d407980f200444d84079821e00442b985e115b201e2087c5d1014a04a41db8027003a02cc13687130a72140207ec027014a0074094826d01660edc2e880c301fa06742808ef1087e029409483b705560ab44b588c30ae503f60618027014a007409480b30886030c01380a5003a04a413680b3076e17442808ef1087e029409483b7154604442b9402784fa03f42f28b91004e0aac00885d1014a0edc02980fb1e0a119c2e48883106103f613e856c804f0aac00880fd0bca28b41728123058a07cc2f280a517220edc15585d11d4604fc1558e0f004d03f615580fd05ca17842b840fd814a2e441db8011024615c409c82ab0ba21784173832b13ea3a147b1801b1ce611b47ad401d821e1744155832f003a002407e401d821e007415585d1014a074c07ec0fd0661043e08781299d861c4a089ce830695043e1c280a5076e2adc15585d11c82152c2ab8b6f12da28b40cb8497025d03f62f085550ae1039617880e481eb15e44c040038b02000c3cc40e58076029407281890042130c4a940e581ca0192076c34102fd039600880a50311038609887e1084d037e551856c81b313a44a540c980ca0af205ec4bf0041029e15c8fba805700ac010408b95de0472005c00b035501d618b899300ea244439d801080eb0bfc0458a1f056e01d44ae80650335022e59784a7139e12dc502801100ca2444045899280eb2cbc25380a500ea273c502808b8e9a28ca03ac0a51f221a4431786890d3a399403a80a7011622ca053ca1f0f6a20041838305155e27ac519874516ae292a045c3190512029c0458a4b0f2a1a140a6895f11bd029e3da83190fbe1bca045ca4b0436029c46f4075943e26445024017802e01d427387df145101d60aa8017017a13cc58f84bd00ea25ec64f808b143d02f60aa803b1a1d012605e844508ca118c7ab85631e722924520889f009102f61ad84d5148102be26e8179032a1b22053c22f015e15ca050c185027605145eb4083880e254407e83d6810304742e7815c80ff17942e88b4b173e00ca03ec1c1004500963cd80a70ffe008426184bf0022009426e809f0106020407080c907060f343fb869e804b029c3ff80a1004a02f401084c30972129c03e80ed01be039203ec07f00fa1cb406c8762804b009406440df80fe01f437480df102a1cd2076c4db0f4d039603f807d0e661ee406cc5a302e1028605387ff004212fc2618011014102f601084c3002212fc05e80a18ed601940508786817b008426180110ee2008425384b90986004405e8231097e0194050872f09ba027c06c80e1843a2d4a06cc08101923dec1c140bd847e194434686db017a11742d38065057502f64c8876c81571fb403540a78fce1f4c05387d1089a01fc04180ab09ae2414377863b0c622622055c08902c219743a887f300d21dfa053c021094e12d437489f881431e243184027804e00bc32c8ef8811705bc3278e5e80cb0194011407789722412032c2f105e60294471402b8986241200ac0a1002a1384045811300ee06e400680650cea0c2c4998dc1185e05140154065889e0284353801500ca04540dc800d0b9e029c68c83550bc615a2053c00d0142029c270844f0d4e019408a810d002a173c0558c4d04e62a8407240ab8bc600540ed40a7889e03144e887030426178c57a40a1896202560dc8a4080ef01dc073817880cb022c2708015001a113c04a84b108da02542da8b3b01da0284032800912be409a050c3c11f7a05ac1b784910916392c1f1828f0c962cfc07a843d0c9a0f4414883d4812b16d426580091d120c2c24f88211575022e0dc811502ea04340898087002a003422785cf0116178c54a80e1012a38b41db8e15056a39640d881bd04e609642c0836714810256006801501c2022c18e830b012a24cc5ac4095810e044c0868a950bc604540ba800d089e173c70a82b503623d42045c0150ae100de51d81e712a500560068f6d002a0d6c154402b861600da00bc00d0b52043c00a835b0966113c1d386f70bbe15aa00ac00d1eda296c00b808b002a01442598f470daa00342278a9f14ea03ec04a83df096625a47b681eb14b61b540154095802a113c259805114ea03ec1ee896881170c7425980151dc20144227808b14ea03ec4b4408b801a296c7b68017973215aa00aca5b1a7626cc00a8f470daa00347b684b300420a5c05384ef0ad5005656b85f51e8e1b5400684b304b61cdc05380c11d7a25a2006c0a10116005c06c8015001a01542f380a508a60eda006c0d90142022c00b80150966179c22785cf0e32088c0948095022a003204ac0170b9e028404580d9002a179c22781b309661c641118129106602f402a8f3b025619940dc84f709b20544339854f0a9a255c12680aa802b12cc2f3844f0b9e34ec56b85ef1102147c04a827b0029031e30383af204d005e00b808b0372)) (q (ReplayFast.packedGroup 6 0x6401785d681070aac2f280a7013202da005c0210d0617d42f680bd13a2020c18b831d07ee027c0058277155d01fe4018f53049101ae19e8682808b0c74022807f014607a40358f7700aa409c325407f8bde17b41f28b7b02f101160228ee10bde0c640f483f2808b0edc05280e513560c7414a82411f9e01941c182eb011e00440cf859f034e0f8c1c6831f0ce20f6a001c00309ba011411780af008600440558aa08007011426e8aa101e201fc2b181a9000501fe02289d1028613740ea8ba704960c72022c07f008a395418e407f863a01fc04580fd0e7601ae813800900d63de207ec295052e274426e80b9049e05e407e874b165d03f626e80b9049e05e443d86c917aa041c3da40f18986008203fc0110fda019403f84dd063a0edc12780b880ff022c00884dd02f2065403f831c81db12a434140b3896e2082045c81f011501be25d8020802701bc341400b802602cc05280e500160e34008885f0616059a009c0fd0a0e17bc2fa87b50bd212e425f838d023a0044009830b01e238fc017865500ae03b40728c2f1b720e746df40f1871a12e42b0880d058603c2091cdcf1b92133c68440fd897203f41c68f171fd202940178e3f016503f62f484b9097e0e343a788271c7e15842ab8123076e03f4093801d0fc5049e25f838d1cb20b0c00880ed06161c6c02b40ed925603b44914123814a039403280110616015a088c421084a314a087cc47078e1a0a005c06501650016002800a821700147964107800a156a07ec0051e1103e600281ca81eb00141b240f1800a3c02075c0050d6903760028c4c81b7001408340d7800a39b206ac0051695033e00285008193001433540c7800a06ca05cc0050bed02de00285c8815302a42608021016e140c4d840b78152130426f86d5149e13ca058c021136102a64028a40814f0aac3ba408d816a15c2041c00501062732045c00509ba160c73680a312be3e645bd81e107c901c60a38d1e80af217c0f24055935a289c03880111466015403284dd0116008425c8ccd097e027c3418057128e224404689ec80af01c40088a3300ca008402b84a70d060cf405384610dc218e47c8886100ae01c4341833d014e004451980650042129c23086e10c723e44319808b00de052c0548125123102a65198021097225fa053c071002228cc02a806509ba022c01084b9199a12fc04f868311c2214447c808d80de04945e440579466008425380710022022c02b84b9014e24ec47989e3054601940928a930c7e02340a540a794660154038808b01521c1c01084bf09ba00443d3858301463c340fb8acc80af01c40088055014e279c2718057154615fc07c80ab80ca0eda02bca330042129c03880110d062884480802300ae27ca053c9e700e20044519805500ca13843f6808b0152029c1db87a6814f01c400880650116288437880ab014e2412055c68f0c1a25bc51240a9845e1c1a045c055146601c44d680ab015222ec5138aa3063a1b24651808a815302a429f80710ad902a6038801d014a02a45188a2b1202261c06b8022815328cc2b08a2e811b01c406a8682811703a43d14071946626b401084c3144d016e1a0868280ab26b45198a27004212fc02a811c80af07140644055944e28cc02a84c3004226b202ac01113590146024801c800b00142f985cf0ba2069201ac39b0d05001601a805b0b9a17c42e8800503ba381400d8acf159100d600281af00a20c0a002c5cb000a22cc01a805514aa081c5794055841a015a01ac05b14be2be41018b0e800b17342e5856b011a001401180e5041a022c57e4005800a016c2f88b4d0aae2d1c01a805504aa06d40528b3c80ab016c0028557168e2d3401a8af90b9a172c2e88220806b016c2e685cb0ba2015474c81ad03ba2d0c01a8a850462073a02ac0551d31001645183bf114600142e685cb01522c1c1d680710ad502a6046814501522b7a046c0a914c501c61c6853f00b629c45a88b8f076a00e410680dd170601c419086171db23b8c1ba8425174a154c59081a30171001602d85cd0b9617443d580a9167a298c2b9856b075a0e3429f8b5d011600041038005083a2d84454843507bd022e0288e9880b717cc2e785d1011a02c4054805b011602da046c5cf0ba20472045c5f30b9e1744046819101f6022a05bcf410119016e02d80a98ba2019202dc0cf0b6603ac2d582e301e2016c0b48a6280b7016c56f814516d1016e06380cf060a03c409580eb0152123402d80b71d35016e078849116ba2b7c06d80eb0002033c16380a90a7e16b42f8838d07720efc0f68b5b16ca2bf43e0805b151103c607580cf0b5616cc17340eb815216c42ab80eb1e6a184c046c08d154d03ae06782dd062e031a067c0cf0be6173c2e881a5018e0a5c14a86bb14c60c5c56f86fd1049033e2e685cb0ba207741108afc818f172c4df40b78be617342e785f101e202dc1b4843e816f16bc2d58b6d039102a62e58278811b298c09b8ade810b1624522407f81ea2ce203cc5431bb101ce26d80ce809b3b0c5c8844a804b00943844027804a15da00ec3350027009c00e80a5025208b43898051004e029400e812904da02cc1db85d100e6099c04283f100fe004c0268115098a057c05b40138e26029409483b7004e0074059826d00e6099c00980a300f1004e2e8805107e201fc07589790152) (ReplayFast.packedGroup 6 0xc2748184802f237c0048017001e00fc5258911005e06fc79f8220805f00ec16086890d3a264c152802f015900fe4f583e7007e0024520800d1f0a00ec3f683b7062e0c7419983f70de613ec3da403f8076003c1f3891102ea264c41f81550121009e004800d143d007e61c8dcd02b2375a00bc0531e7216642b88009002e290405484d9097a012c4094017801215c42b5801f002e29040068d410815007e00485710ad614e452084d9009e02e200bc0090ae202a4524800d1496144c00b88cf11961fd402a4017949200242b58a4b0a2615c42ea800f002e15ec38587110c8e18d42a3801f004e24440ba823a804f292c52485130af61c2c346800f047224440d088b2803f292c2bd87110c6a31f400f8c8503fe22ca00fc2890479005e1ad8521001a116410b8219002e31f464a8c97008208cc02f832102d2321435790351db2009c079801f1936108c0b38481025e31e200fc00d09f5005e1ad8521001a116411b82351aca35a46aa803f00be0c8481a81690d5e3b6401380f3002e35b453c84fb1add005e054800d08b212f478d84f9025e35ac6b78cbf0902007a007c00900220124006800f002e019c2b54017801e002401d80110092003400b84510ad61c4c28d8082802f003c0048115002204a402a80870f26005c39e400f9482002426c8011097a1b1c006837d02e2003c80c81490bfa0282027c4bd001a044a017c9bb1725003e7238170801329040078a0509b600bc488804f00e615fc46f899300d62a8c72d8e1714961cfc2e08055043610e458485eb06760bfc2c680091cfa38f2035c02f122220fc01d899300e6237c7c8868900aa1a740aa8188809f003c0178a05009e264c50f891108722a42027ca47005e24445028993007601545848b2900b500be4df8011165226fc0178a4b140a287c223804f000620fc02a8993132205542748b22809f287c4df856b009e2574033c1e30e25013e46f802301ca19144c9402f8022019c05d856303d23ce43ee400f940a01f40078991143d003e4df8a41017e01ac007899300ea292446f802f12ba013c525402f937e004477b80b3005e046a03ec6dd0c1e01d452489bf148202fc035800f11be264c4d48a4a80eb26fc03580110ac602fa007c6a5001d01ae05f89bf148228144f5891100ea003c21c80550ac601ac4c94075922226fc5208a0513d6237c03e85a500760aec34486911cca186c4c980550f0220fc0c0807480fb237c488807d122203141528992818b27ac5028911057e1a247328055132611242c585f902f902fe52389eb140a02fc22f86dd0dae183c7328055149614441e785fb133502fe2248054817710d4077406b80d62c22044c565017a285c010846d0aca02ec044877d0042019400685dd016e152c18b846b01aa05ec0c78ebf02f102de04080b68177159405d8089015f019405783b68177159404780af9d1603f403d408f876e02ec04780a510be0a1a04acdd91a16133c6e9408d89d22862040c081186205446e3408182be052c6194053801e2902028c60502dd00360dc800d00a215ca00acebd03c900360dc81c70a7606e44df8051002200340dc844f007602546d181190fda03fc1db808c801b06e402989b3002a00343834053896220840dc805100a612c4006830b12661fb40a4405380a602bc1ae836101020b1400680fb01963af408c80c1017d0206057835d06c2003438180fb06aa014c3eb8ebd0b76170422780c1032e064404080bf802a1e42057c1b9038d014e028800d089e17d4270846f08d6014c0578245017e16dc28c85150e06353409040af8bde14cc057805103b502be006844f0bc63e9c06a80c705860ad2029c1b900a211ac76f846f0bea112c26c85ef089e15c42f18107093e035406e80c509ed01460dc80951efe15ac2598f87001b06e452080af038e0d740758051001a13642588053102604344e88b850f5d03ae6d18a40816f372c61b81591ba902be2f3800d089e02bc15581170e26029407580b7076d02be057818d09b212d4058418d9dfe02be0c68195015e12d401089ae815f063455f833b001a029405785a50a22243c15d868f0c1a1bfc29640af832a063425a802111d2063455f8023067602ba0caca51031b0634086800d148234ec2588e9d164e1a645ca418d80a6071a0c4c2fd149505c627d8504828705c46ee400f8ad616042b8800f1f72050c2b58073000616047318748801f15c42b5800303aa003c08e418588720612048c91105821a4404887fc830b20fc4c986eb143d024646f809113d50606273817d9336292a0bdc3b701d105d60e088b281d30c7405c80e902f505c66f184cf1a1902065b98080814302840c28cff026e319a03cc0791bd505be1c6842a82d30e341a44167871a0dca0afc38f0d0505761ca868282b30e4c3414151872e1a0a0a6c3990d05052e1ce8682828f0e7c341413f895e1a0a09ec3910d0504e61d08682826312b4341412b86e21a0a05bc5b5016d04a6155865880b304f402c405380a6054207bc0e501ed003e024800e824f0394638400587560012089c5ef0319024e0528092820f178c77a40fd81ce044a024c567009102ee07283b6816f011c22940af85e6283a055c0e50175029e0728ae0814703943bc409f81ca1c6a04cc0e51e45023e0be83b6810b0214521408b93160c044aa402f805a))) (q (q (ReplayFast.packedGroup 6 0x3ec301886315d600f47a08dbf1aba323c0b58ff71b5e08343374041800a01946928e511bc204ec66d80fb1786003467a403f9a462f8c0ac8d20807739c4004403993f2016c4fc8905027e2612015c1391865009e00189b0804b000c4d240218aca0022001c003007d004601380548017356c6ac815917f1000e001831d00ce0a84008800a802b00140324011800a0044349400b80460c740018015037e0a24005801301ee2622001c009002a019c00280211e4e00240158003002a004401084c5063a0014032803900ce10ec18b827702d602dc24584910fc600ec7a58ead0046000402e843b00c2061c695801304de2f8c0128350807300543be402b862e0c7413b8e77002a0044033803906c60c74379800500ca02dc020800900220014032800b004212e4422802a807300240338015000a008479380090ac2019c18e80150de6001400880650fc60e1405b40158012005403480050cfe159403780f100ce0c5c18e827705fe05ac0058011206a019414e8441196e034402a87e30076180c27a83df173627d440885c3028600044b980590832080c01c8ea50c2e18740c581570b2617ac7378ca502b6340200ac069008a00540748178802b002403780f100aa13cc010800500ca0efc1dc83b104620c5c0b5860302ee1d64004806f01e213cc01083b9078a159c008801512e605fc0718e6f083227e4506865b06860142034c009000a0c5c18e827700ca00847be83c5076e15942b3819300121784186810901f1019e18b8f6f062e0c7413b86a3013900ae1b18d5900562fe2031c3631b9e30ec015c01310f100561e283bf1505002e0048005005600240028065002a008400587ed063a1bcc0318f27016d018e002801100831f8c71f400b801200540088021007e01042628009000a02bc00587c280830024002802a807f004401ec005023900ee002801115e10056004800500ee0082008c009004213040088065002a2e4404483b708d23c7405c4015801200847a280090042130400680890022005454f8387017a019405b803b1dde1a6a01dc009004213040088065001a022400a8a9f070e02dc0048021011200542608011017a15b421d807f02ca034a00ecacb087500560048021098202f4044801d002a037c21d40158012008426087ed002201940448015001a0e2405b4027804e048a00ec0090042130400880ae802b002427080210982004400a80af0d61005600480890042130478e4005803a001403389b0800b007400280e5114d0016002803b003a28ea002c0090aca00f4035803f000a36e43f683b7003a010421d819907fa255a002c03d00d600fc3f68c2f076e004400a801d028e05640a58dc11b7636fc002829f1eb20abc031813500ad010601f87ed185e36fc09c81511b820e946dd403d801200f4035803f0fda30bc00680411b7201a46df81511b7615841c0894080d300fc03580411b72007421d819907fa1fb41db895680c701ac3f68015007e02ac017867b0001010601e806b007e1fb46178011002a051c0ac814b1b8236ec6df8491053e155c6d3810100ad00f6035803f0fda30bc008803b002a00740fe8001008236e40a5803c808300fc03587ed185e018c6dd8389001a00540fe8011074636fc09c8dc109223ad40204063802a07f4000806b007e1fb46178011007600740a8803d9b7e0a7c05588a4807700ec03587ed0022005429f81fd000200fc80b8dc50ada38a404f803d015500ee0048a5b0a7e00542d0806d00d200fc00e806300763ba46e08d1f028a0ecc617403b801214fc034806d00c633bc0108015007e00ec4148a811a0e36f46e184cf00a900ee034806d00c614fc01f803b1b82335423c8dc28077002400a81fd000233bc010801d0622064c02a803b1bce377c69483b3028a166a01dc03b01b1018e0048021002a14fc0fe8001007e007463a8a811dd2018a036c069002a14fc0fe801d1f0633341d883c500da13cc00a853f03fa00042ff854319b204dc6914069803a2842031c00100c601e423c847719b1005600a8277063a01a2035c011061500560668014807700ec0f3808c80d303341858015807e01c400a403f85fe0c5c01f406782c20022029c5610011012623d8a18807f26c400ec00900d20074024856503d600fc029806710bd01a6004803f00a600740248a510fda116c42f808f01ca04c40098c39097e248c034892b00b603846184069801200fc00e805310be01242b081eb00cf24b40348930807f014c01f405f80be019c62081471be9019e09e81591889017e6f88c3f029a37b2029c00901e2004201fc01d061600fa027c377019d00fe00e803e809730bc6e0814d028e36ec5968db8803b002473984c3003900fe0048a51199a00fc26187ed03c900fe01f8149028201c2024c0090092130c67e40498012004400e87ed011e01242ee85611ce212fc025892310be24ac072801300b62fe461881c306c61f8445f404b8012294400e8ccd0092177473884bf0ac2004418587ed00ae039404f802f0aae09d42a2829f1cfe02da024c0090fda00740088a510092217c3ab80e500260e246194049801200443f6801d06162944666865d0083027c02b403f812e370201dc4e9113100be0728c2f1aae08346d340278b86056404a401789b2003e0588009937e0154520800f0012003401380171222) (ReplayFast.packedGroup 5 0xca015c01f001e0184072809d010600d404c8025015e00c401540358082007c072808302ba00d401d83891b8d00ee00f804101ca2e44014401f800a027402d802300da02bc033816d00d100760418024801f02740028065010633344b4804f003e003c04f84a31046010c01d83b3003900ee000803b0106335463a8dbb00923702021c0831785003e013801d0786003c0f48cd70a15003e023800f1c7500ee04880a103ce019a007c01d000a011c02d83c301ce315c285800e803b013c00e803b0ada16dc2c0804c803b013c041802900820e2400e801f0ada14ec01d85990b72010c04f86f31046380402580850112025407680a68087013c014804101060e2400e8027076e15b40b187770a763c7412d4029810600a200fc04f003e02740388083000a3d340f5803105062e3403a808500d601546f4805f1abe37043b38043038a016c045406b810a00146ed8dab1ab636ec3b3820d038a30cc045805b008501560428083000a01ac3b380931aae00bc0e280550085024e0488095015a162423a805b011617644ad406b810637140358ce0810b38a40508dc480eb2e3414180311e9a039401280931c520284672847b1bed01c613a80a8803f0274027814e803b007400f406b88f6025202fc74103d6028a02ac05b010900c60fd803102a500b62748054805704ac6eb4029805a00a4355802b1bad00b60168035027230c2016cdcd029630e2014c15d02a230e200ec01d1866051c6e3401d827a053461840179f3e006c002802d023e0304006801702e200a4027856d06ba15fc00b8031070a043c71e801c8053003402f8055003600a40168031009e0e1421d810f0d6e1f5c54b807501820c3427a86790c9603d202fc0270182017c006813312d1017e018804f070a01c406080c300d600c40278385086e2b8c02f80ab00cd01c66258ae3021d013e038803a8007000c027408f8006023a057c0031371015e0018056815b000c3ab40ab800625c2049c003012502a600186fa8143000c42f409f80063fda004c8c3001102767398008812f000c49440958006116a048c00312590236001886c8113000c491408794a20022041c94f001101fe261800880fb12ec00440798972002203bc5e9001101d62f0800880e7177c00440718bba0022037c003061d01b600189b480d7000c1844069800623b2033c00312610186001829a80bb12fc004405b8ace002202cc003061501460018656808b0f5c73380090bd214c406a4041800a01946928045000a01940208c37028a38346f0800701f602dc7f4849107c2040c0a18054808b0024001800500ca010461b8d25028a38346f084c10976)) (q (ReplayFast.packedGroup 4 0x40078005002e007c03e849100ca001c007801f000a005c047800d0002122403e807900e63d640ce8eef025a0324567801c801b007c000800f00fa01e40108f59025a041400b808f091202d4777843b001a00f43e4801480430004007801f092201f400b800500ca001e00380b6802b005c002856d0f0a005200fcccd0001005e67d8000802b014c007800100ee036c3298022800300040108017114e00043f68053002e001448287bd00262f244a98a35024a0a8c508800d0071000600f8017002a00940008f4d15a607ac0118097005d009601b8022803f3944007401d8ca6023200bc00f00fe1fb400b800f000a019402e808700fe007c27f801d004a0254009897317921f8c2408e3f1865009602c83b7010e003c03f8005185e36e40ac8dbb1c7e01dc085401d800a01941db801c803f0104007800500ca0edc02e808700fe1f8c00e8e3f01010076007800500fe011200bc05900ad003e002800f003e016c0ee801707860eb404e8025009e020c011802901ca017c00e86531ab62e3423d812680533ccc0db401f803e009a012c00f00c1007e00b801f09fa1b1c04e80831a6225a200fc04f003e007409580ae803f020c0128015009e020c1c4802d1bb1005e02780230082007c0728005001e00a4015821f02e639f43c28047002e) (q (ReplayFast.packedGroup 3 0x38fc002800f004e00040048023000e004c08e80a500fe1fb41db80d70fc6399c1188087044e02dc00584ff00060f7c6998ccf001a018c01f80111e82167c00a8183013634ac6138c3502221d545db4007802600040138009010e003c03f80a5000a014c00383b702c60472009c0230002009c0048087001e01fc052800500c2004c0368053000e0edc0228af10fc609245cd83870896194c05b857f199e07e2009c00f00fe001429081dd00260144007807f000202943f68bf8802300040528010802b00040528159041a36aa006c001014a30c41068da8800f000403d8e870186030400d801903f204bc03782e08003) (ReplayFast.packedGroup 0 0x5004e00040048007037600040138009000a003c3f1807f010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31481 : (runProg 6 (evenMask 217) (s31481,get4 s31481 0) p31481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h63 h64 h74 h76 h80 h84 h92 h93 h94 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s31481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4724 u56 56) u60 60) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,(R (R (R Z5783 u56 56) u117 117) u120 120),Z972,Z972⟩,⟨Z1963,Z6801,Z1963,Z1963⟩,⟨(R u63 Z3231 63),Z7804,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5136 u60 60) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z6052,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6965,Z2207,Z2207⟩,Z3545⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z5394 u56 56) u109 109) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u63 Z1566 63),Z6368,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2491,(R (R Z7297 u80 80) u92 92),Z2491,Z2491⟩,Z3783⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5559 u48 48) u93 93) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z6612,Z1805,Z1805⟩,⟨(R u126 Z2816 126),(R Z7590 u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4975 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R (R Z5817 u48 48) u109 109),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3359⟩,⟨⟨Z292,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z292,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),Z6184,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2239,(R Z7188 u80 80),Z2239,Z2239⟩,Z3594⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z5431 u32 32),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u1 Z1663 1),Z6434,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z7445 u80 80) u92 92),Z2560,Z2560⟩,Z3861⟩,⟨⟨Z811,(R (R (R Z5614 u32 32) u56 56) u120 120),Z811,Z811⟩,⟨Z1836,Z6680,Z1836,Z1836⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z7649 u92 92),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5060 u32 32) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R (R (R Z5850 u48 48) u56 56) u60 60) u120 120),Z1103,Z1103⟩,⟨(R (R Z2080 u103 103) u120 120),Z6849,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3439⟩,⟨⟨(R u71 Z320 71),(R (R Z5219 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z6248,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2282,(R Z7217 u92 92),Z2282,Z2282⟩,Z3651⟩,⟨⟨(R u12 Z556 12),(R Z5460 u117 117),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1726,Z6500,Z1726,Z1726⟩,⟨Z2629,(R Z7485 u80 80),Z2629,Z2629⟩,(R Z4126 u84 84)⟩,⟨⟨Z875,(R (R Z5660 u56 56) u120 120),Z875,Z875⟩,⟨Z1862,Z6748,Z1862,Z1862⟩,⟨(R u121 Z2960 121),(R Z7737 u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5988,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6875,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3496⟩,⟨⟨(R u7 Z342 7),(R Z5319 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1388 u92 92),(R (R Z6312 u80 80) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2393 126),(R Z7256 u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3715⟩,⟨⟨Z625,(R (R Z5510 u32 32) u93 93),Z625,Z625⟩,⟨Z1758,(R Z6546 u92 92),Z1758,Z1758⟩,⟨(R u116 Z2694 116),(R Z7528 u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4201 u32 32)⟩,⟨⟨(R Z914 u84 84),(R (R Z5714 u56 56) u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z6780 u80 80),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),(R Z7759 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4662 u48 48) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4923 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z978,(R (R (R Z5793 u56 56) u109 109) u120 120),Z978,Z978⟩,⟨Z1971,Z6806,Z1971,Z1971⟩,⟨Z3320,Z7823,Z3320,Z3320⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5142 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z6062 u92 92),Z1182,Z1182⟩,⟨Z2219,(R Z6993 u92 92),Z2219,Z2219⟩,Z3563⟩,⟨⟨(R u65 Z431 65),(R (R Z5405 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),Z6392,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7354 u92 92),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5569 u48 48) u56 56) u93 93) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u103 103),Z6628,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u63 Z2836 63),(R Z7594 u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4987 u32 32) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5821 u48 48) u60 60) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,Z6833,Z2030,Z2030⟩,Z3378⟩,⟨⟨Z296,(R (R (R Z5176 u48 48) u60 60) u84 84),Z296,Z296⟩,⟨(R u57 Z1251 57),(R Z6196 u92 92),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2244,(R Z7194 u80 80),Z2244,Z2244⟩,Z3611⟩,⟨⟨Z535,(R (R Z5436 u32 32) u48 48),Z535,Z535⟩,⟨(R u65 Z1692 65),Z6452,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7450 u80 80) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3881⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5625 u32 32) u48 48) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,Z6708,Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7689 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4485 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5069 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R (R (R Z5866 u56 56) u60 60) u120 120),Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z6857,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446⟩,⟨⟨(R u71 Z327 71),(R (R Z5255 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1346,Z6264,Z1346,Z1346⟩,⟨(R Z2292 u76 76),Z7227,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3671⟩,⟨⟨(R u12 Z566 12),(R (R Z5470 u56 56) u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1736,Z6508,Z1736,Z1736⟩,⟨(R u116 Z2640 116),Z7495,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4148 u84 84)⟩,⟨⟨Z887,(R Z5673 u48 48),Z887,Z887⟩,⟨Z1871,(R Z6754 u92 92),Z1871,Z1871⟩,⟨(R u121 Z2964 121),(R Z7742 u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5117 u32 32) u84 84),Z141,Z141⟩,⟨(R u7 Z1143 7),Z6000,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z6903,Z2173,Z2173⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R (R Z5345 u32 32) u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1392 u92 92),(R Z6328 u80 80),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2413 63),Z7266,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3737⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5514 u32 32) u48 48) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1762,(R Z6554 u92 92),Z1762,Z1762⟩,⟨(R (R u116 Z2713 116) u120 120),Z7551,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z4254⟩,⟨⟨Z938,(R (R Z5744 u56 56) u120 120),Z938,Z938⟩,⟨Z1925,(R Z6786 u80 80),Z1925,Z1925⟩,⟨(R u116 Z3105 116),(R Z7765 u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4668 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4955,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z987,(R (R (R Z5799 u48 48) u56 56) u120 120),Z987,Z987⟩,⟨Z1975,Z6811,Z1975,Z1975⟩,Z3325⟩,⟨⟨Z267,(R (R Z5149 u84 84) u109 109),Z267,Z267⟩,⟨(R (R Z1206 u32 32) u56 56),Z6076,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2224,(R Z6997 u92 92),Z2224,Z2224⟩,Z3569⟩,⟨⟨(R u74 Z483 74),(R (R (R Z5415 u56 56) u60 60) u120 120),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1604 u127 127),Z6408,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2512 57),(R Z7398 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z6640,Z1820,Z1820⟩,⟨(R u63 Z2840 63),Z7607,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5004 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1076,Z1076⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6840 u92 92),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3385⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z6212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,(R Z7201 u80 80),Z2269,Z2269⟩,Z3633⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5440 u32 32) u56 56) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1700 65),Z6468,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),(R Z7463 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4069 u32 32)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5635 u32 32) u48 48) u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1852 116),Z6718,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2952 121),(R Z7693 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5080 u84 84) u109 109),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1121,Z5968,Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6862,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3454⟩,⟨⟨Z334,(R Z5287 u109 109),Z334,Z334⟩,⟨Z1358,Z6280,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z7239,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3691⟩,⟨⟨Z605,(R (R Z5484 u109 109) u117 117),Z605,Z605⟩,⟨Z1743,Z6518,Z1743,Z1743⟩,⟨(R u116 Z2645 116),(R Z7512 u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4163 u48 48) u84 84)⟩,⟨⟨Z899,(R (R Z5683 u109 109) u117 117),Z899,Z899⟩,⟨Z1885,Z6759,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7747 u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4595 u48 48)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5123 u32 32) u84 84) u117 117),Z164,Z164⟩,⟨(R u7 Z1149 7),Z6014,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,Z6909,Z2183,Z2183⟩,Z3519⟩,⟨⟨(R u71 Z370 71),(R (R Z5360 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1402 12),(R Z6348 u80 80),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2434,Z7273,Z2434,Z2434⟩,Z3750⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R (R Z5518 u32 32) u56 56) u93 93) u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1773,Z6572,Z1773,Z1773⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7567,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R (R Z4303 u56 56) u120 120)⟩,⟨⟨Z943,(R Z5759 u60 60),Z943,Z943⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6792 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),Z7772,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4963 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z5808 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u7 Z1986 7),Z6815,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3352⟩,⟨⟨Z271,(R (R Z5158 u48 48) u84 84),Z271,Z271⟩,⟨(R Z1229 u84 84),Z6100,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2233,Z7024,Z2233,Z2233⟩,Z3575⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z5423 u93 93) u109 109),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6420,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z7416 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5595 u32 32) u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z6656,Z1827,Z1827⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z7633 u92 92),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R (R (R Z4458 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5048 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R (R Z5843 u48 48) u117 117),Z1088,Z1088⟩,⟨Z2074,(R Z6844 u92 92),Z2074,Z2074⟩,Z3425⟩,⟨⟨(R u7 Z316 7),(R Z5201 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6232,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2274,(R Z7205 u92 92),Z2274,Z2274⟩,Z3644⟩,⟨⟨(R u12 Z552 12),Z5454,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1706,Z6484,Z1706,Z1706⟩,⟨(R u116 Z2599 116),(R Z7470 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5644 u32 32) u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1858 116),Z6723,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2956 121),(R Z7733 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5088 u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),Z5978,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,Z6866,Z2136,Z2136⟩,Z3472⟩,⟨⟨(R u7 Z338 7),(R Z5301 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R Z6300 u80 80),Z1379,Z1379⟩,⟨(R u126 Z2386 126),(R Z7250 u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3708⟩,⟨⟨Z618,(R (R Z5500 u56 56) u120 120),Z618,Z618⟩,⟨Z1750,(R Z6536 u92 92),Z1750,Z1750⟩,⟨Z2655,(R Z7523 u92 92),Z2655,Z2655⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z910,(R (R Z5699 u56 56) u120 120),Z910,Z910⟩,⟨Z1895,(R Z6764 u80 80),Z1895,Z1895⟩,⟨(R u57 Z3033 57),(R Z7751 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5128 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z6036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z6916,Z2196,Z2196⟩,Z3525⟩,⟨⟨(R u1 Z405 1),(R Z5382 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,Z6358,Z1461,Z1461⟩,⟨(R (R Z2452 u103 103) u127 127),Z7283,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3775⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5537 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1790,Z6588,Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),Z7584,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4316 u93 93)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5771 u48 48) u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R Z6796 u92 92),Z1954,Z1954⟩,⟨(R u64 (R u63 Z3217 63) 64),Z7793,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4910 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,(R (R Z5784 u60 60) u117 117),Z973,Z973⟩,⟨Z1965,Z6802,Z1965,Z1965⟩,⟨Z3317,Z7808,Z3317,Z3317⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5138 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z6056,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6976,Z2212,Z2212⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R Z5397 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u32 32),Z6376,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2501 u128 128),(R Z7322 u92 92),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3784⟩,⟨⟨(R u7 Z714 7),(R (R Z5561 u93 93) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1813 u103 103),Z6614,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u126 Z2818 126),(R Z7591 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1047,(R (R Z5818 u48 48) u109 109),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z6824,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3372⟩,⟨⟨Z293,(R (R Z5172 u48 48) u84 84),Z293,Z293⟩,⟨(R u57 Z1239 57),Z6188,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,(R Z7189 u80 80),Z2240,Z2240⟩,Z3596⟩,⟨⟨Z493,(R Z5433 u32 32),Z493,Z493⟩,⟨(R u1 Z1666 1),Z6436,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2570,(R (R Z7446 u80 80) u92 92),Z2570,Z2570⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R (R Z5615 u32 32) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z6688,Z1845,Z1845⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z7663,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5065 u84 84) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5854 u56 56) u120 120),Z1105,Z1105⟩,⟨(R (R Z2081 u103 103) u120 120),Z6851,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3441⟩,⟨⟨(R u71 Z321 71),(R (R Z5222 u32 32) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u74 Z1322 74),Z6252,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2285,Z7219,Z2285,Z2285⟩,Z3661⟩,⟨⟨(R u12 Z563 12),(R (R Z5461 u56 56) u120 120),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1729,Z6502,Z1729,Z1729⟩,⟨Z2632,Z7489,Z2632,Z2632⟩,(R Z4130 u84 84)⟩,⟨⟨Z877,(R (R Z5669 u56 56) u120 120),Z877,Z877⟩,⟨(R u116 Z1863 116),(R Z6749 u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2961 121),(R Z7738 u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5110 u84 84) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5990 u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u74 Z2166 74),Z6877,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3498⟩,⟨⟨(R u7 Z343 7),(R (R Z5324 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1389 u92 92),(R Z6316 u80 80),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2394 126),Z7261,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3716⟩,⟨⟨(R Z646 u93 93),(R (R Z5511 u32 32) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1759,(R Z6548 u92 92),Z1759,Z1759⟩,⟨(R u116 Z2695 116),Z7535,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4219⟩,⟨⟨(R Z916 u84 84),(R Z5717 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z6783 u80 80) u92 92),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z3058 121),(R Z7760 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4663 u48 48) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4924 u32 32),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z981,(R (R Z5794 u60 60) u109 109),Z981,Z981⟩,⟨Z1972,Z6807,Z1972,Z1972⟩,⟨Z3321,Z7824,Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5144 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1194,(R Z6064 u92 92),Z1194,Z1194⟩,⟨Z2220,(R Z6994 u92 92),Z2220,Z2220⟩,Z3564⟩,⟨⟨(R u74 Z472 74),(R Z5406 u60 60),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6400,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7355 u92 92),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3805⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u103 103),Z6632,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2837,(R Z7596 u92 92),Z2837,Z2837⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4994 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5825 u56 56) u109 109) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2052 u48 48),Z6835,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3380⟩,⟨⟨Z297,(R (R (R Z5180 u56 56) u84 84) u120 120),Z297,Z297⟩,⟨(R u121 Z1265 121),Z6200,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2246 12),(R Z7197 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3613⟩,⟨⟨Z538,(R Z5437 u32 32),Z538,Z538⟩,⟨(R u65 Z1694 65),(R Z6456 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7452 u80 80) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3927⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1849,Z6714,Z1849,Z1849⟩,⟨(R u121 Z2949 121),(R Z7690 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4486 u48 48)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1114,(R (R (R (R Z5869 u56 56) u60 60) u117 117) u120 120),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6858,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3447⟩,⟨⟨(R u71 Z328 71),(R Z5266 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1347,Z6268,Z1347,Z1347⟩,⟨(R Z2293 u76 76),(R Z7228 u92 92),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3677⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z5474 u48 48),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1737,Z6512,Z1737,Z1737⟩,⟨(R u116 Z2642 116),Z7496,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4152 u84 84)⟩,⟨⟨Z888,(R (R Z5677 u56 56) u120 120),Z888,Z888⟩,⟨Z1873,Z6755,Z1873,Z1873⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7743 u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4580 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1145 7),Z6004,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u74 Z2175 74),Z6905,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3506⟩,⟨⟨(R u71 Z364 71),(R Z5346 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z6332 u80 80),Z1393,Z1393⟩,⟨(R u63 Z2415 63),Z7267,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3738⟩,⟨⟨Z652,(R (R Z5515 u32 32) u93 93),Z652,Z652⟩,⟨Z1763,(R Z6556 u92 92),Z1763,Z1763⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7560,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z4275⟩,⟨⟨Z940,(R (R (R Z5750 u56 56) u60 60) u120 120),Z940,Z940⟩,⟨Z1928,(R Z6788 u80 80),Z1928,Z1928⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7767 u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4683 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4958 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z992 u52 52),(R (R Z5800 u48 48) u60 60),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1976,Z6812,Z1976,Z1976⟩,Z3326⟩,⟨⟨Z268,(R Z5151 u84 84),Z268,Z268⟩,⟨(R (R Z1207 u32 32) u56 56),Z6080,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2225,Z7012,Z2225,Z2225⟩,Z3570⟩,⟨⟨(R u74 Z484 74),(R (R Z5418 u32 32) u93 93),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6410 u92 92),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R (R Z7401 u80 80) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5584 u56 56) u60 60) u93 93) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6642,Z1822,Z1822⟩,⟨(R u63 Z2842 63),Z7608,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5008 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R (R (R Z5835 u56 56) u60 60) u109 109) u120 120),Z1077,Z1077⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6841 u92 92),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3386⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z5190 u56 56) u60 60) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),Z6216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2270,Z7202,Z2270,Z2270⟩,Z3635⟩,⟨⟨(R Z544 u76 76),(R (R Z5441 u32 32) u60 60),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1701 65),Z6472,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2590 116),(R Z7464 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z4079⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5636 u32 32) u48 48) u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),Z6719,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2953 121),(R Z7696 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5081 u48 48) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1123 u94 94),(R Z5972 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z6863,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3456⟩,⟨⟨(R u7 Z335 7),(R (R Z5288 u109 109) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1359,Z6284,Z1359,Z1359⟩,⟨(R (R Z2318 u46 46) u61 61),Z7244,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3692⟩,⟨⟨Z606,(R (R (R Z5491 u48 48) u56 56) u120 120),Z606,Z606⟩,⟨Z1744,Z6520,Z1744,Z1744⟩,⟨(R u116 Z2646 116),Z7518,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4168 u84 84)⟩,⟨⟨Z907,(R (R (R Z5684 u56 56) u109 109) u120 120),Z907,Z907⟩,⟨Z1888,Z6760,Z1888,Z1888⟩,⟨Z3018,(R Z7748 u92 92),Z3018,Z3018⟩,(R (R Z4623 u48 48) u109 109)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5124 u32 32) u56 56) u84 84) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z6016,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z6911,Z2189,Z2189⟩,Z3521⟩,⟨⟨Z387,(R Z5365 u109 109),Z387,Z387⟩,⟨(R u12 Z1408 12),Z6350,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7274,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3754⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z5519 u32 32) u60 60) u93 93),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1787,Z6576,Z1787,Z1787⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z7568 u92 92),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R (R Z4304 u56 56) u120 120)⟩,⟨⟨Z958,(R (R (R Z5765 u56 56) u109 109) u120 120),Z958,Z958⟩,⟨(R (R Z1949 u46 46) u54 54),Z6793,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3205 126),Z7777,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4967 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3353⟩,⟨⟨Z287,(R (R (R Z5162 u56 56) u84 84) u120 120),Z287,Z287⟩,⟨(R (R Z1230 u84 84) u120 120),Z6172,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2236,Z7035,Z2236,Z2236⟩,Z3585⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5426 u93 93),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z6424,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2547 121),(R Z7419 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R u71 Z751 71),(R (R Z5601 u32 32) u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,Z6660,Z1829,Z1829⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7645 u92 92),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R (R Z4459 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5844 u48 48) u56 56) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6845 u92 92),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3427⟩,⟨⟨(R u7 Z317 7),(R (R Z5205 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z6236 u80 80),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2276,Z7206,Z2276,Z2276⟩,Z3645⟩,⟨⟨(R u12 Z553 12),(R Z5456 u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1712,Z6492,Z1712,Z1712⟩,⟨(R u116 Z2602 116),(R Z7471 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5647 u32 32) u56 56) u117 117) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,Z6724,Z1859,Z1859⟩,⟨(R u121 Z2957 121),(R Z7734 u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4528 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5089 u32 32) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z5980,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6868,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3475⟩,⟨⟨(R u7 Z339 7),(R (R Z5304 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,(R Z6304 u80 80),Z1381,Z1381⟩,⟨(R u126 Z2388 126),(R Z7252 u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3710⟩,⟨⟨Z620,(R (R (R Z5503 u56 56) u117 117) u120 120),Z620,Z620⟩,⟨Z1752,(R Z6538 u92 92),Z1752,Z1752⟩,⟨Z2658,(R Z7524 u92 92),Z2658,Z2658⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1897,(R Z6769 u92 92),Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R Z7753 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4639 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5132 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z6040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R (R Z6936 u80 80) u92 92),Z2198,Z2198⟩,Z3530⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5383 u48 48),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6360,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z7284,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3778⟩,⟨⟨Z705,(R (R Z5538 u93 93) u117 117),Z705,Z705⟩,⟨Z1791,Z6592,Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z7587,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4322⟩,⟨⟨(R Z967 u84 84),(R (R Z5772 u48 48) u60 60),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7798,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩,(R (R Z4716 u60 60) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4913 u84 84) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z975,(R (R (R Z5786 u56 56) u60 60) u120 120),Z975,Z975⟩,⟨Z1966,Z6803,Z1966,Z1966⟩,⟨Z3318,Z7812,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5140 u84 84) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z6058,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,Z6991,Z2213,Z2213⟩,Z3548⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5400 u48 48) u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1584,Z6380,Z1584,Z1584⟩,⟨(R (R Z2503 u80 80) u128 128),Z7342,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3786⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1814 u103 103),Z6616,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7592 u92 92),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4369 u32 32) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4979 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R (R (R Z5819 u48 48) u109 109) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6825,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3373⟩,⟨⟨Z294,(R (R Z5173 u48 48) u84 84),Z294,Z294⟩,⟨(R u57 Z1242 57),Z6192,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R (R Z7192 u80 80) u92 92),Z2241,Z2241⟩,Z3609⟩,⟨⟨(R u12 Z503 12),(R Z5434 u32 32),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1672 1),Z6440,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7448 u80 80) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5622 u32 32) u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z6698,Z1846,Z1846⟩,⟨(R u57 Z2946 57),Z7672,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4477⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5066 u48 48) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1106,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1106,Z1106⟩,⟨Z2083,Z6852,Z2083,Z2083⟩,Z3443⟩,⟨⟨(R u71 Z324 71),(R (R Z5227 u93 93) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6256 u92 92),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2290 u76 76),Z7220,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3663⟩,⟨⟨(R u12 Z564 12),(R Z5462 u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1734,Z6504,Z1734,Z1734⟩,⟨(R Z2634 u52 52),Z7490,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4142 u84 84)⟩,⟨⟨Z879,(R Z5670 u60 60),Z879,Z879⟩,⟨(R u116 Z1864 116),Z6750,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2962 121),(R Z7740 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5992 u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u74 Z2169 74),Z6878,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3501⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1390 u92 92),(R Z6320 u80 80),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2396 u109 109),Z7264,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3718⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5512 u32 32) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1760,(R Z6550 u92 92),Z1760,Z1760⟩,⟨(R u116 Z2700 116),Z7545,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4239 u117 117)⟩,⟨⟨Z922,(R Z5723 u60 60),Z922,Z922⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z6784 u80 80),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z7762 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4666 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4925,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5796 u48 48),Z982,Z982⟩,⟨Z1973,(R Z6808 u92 92),Z1973,Z1973⟩,⟨Z3322,Z7827,Z3322,Z3322⟩⟩,⟨⟨Z247,(R (R (R Z5145 u56 56) u84 84) u120 120),Z247,Z247⟩,⟨(R Z1203 u32 32),Z6068,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,(R Z6995 u92 92),Z2222,Z2222⟩,Z3566⟩,⟨⟨(R u74 Z473 74),(R (R Z5409 u56 56) u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6404,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2507,(R Z7357 u92 92),Z2507,Z2507⟩,Z3806⟩,⟨⟨(R u7 Z723 7),(R (R Z5577 u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,Z6636,Z1818,Z1818⟩,⟨Z2838,Z7601,Z2838,Z2838⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4995 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),Z6838,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3382⟩,⟨⟨Z298,(R (R Z5181 u60 60) u84 84),Z298,Z298⟩,⟨(R u121 Z1270 121),Z6204,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2251 12),(R Z7198 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3620⟩,⟨⟨(R Z540 u76 76),(R Z5438 u32 32),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1695 65),Z6460,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7457 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4055⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5629 u32 32) u56 56) u109 109) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1850 116),(R Z6716 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2950 121),(R Z7691 u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5071 u60 60) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z5956,Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z6859,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3449⟩,⟨⟨(R u71 Z330 71),(R Z5270 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1349,Z6272,Z1349,Z1349⟩,⟨(R Z2294 u76 76),Z7237,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3689⟩,⟨⟨Z599,(R (R Z5478 u56 56) u120 120),Z599,Z599⟩,⟨Z1739,Z6514,Z1739,Z1739⟩,⟨(R u116 Z2643 116),Z7498,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4154 u84 84)⟩,⟨⟨Z895,(R Z5678 u60 60),Z895,Z895⟩,⟨Z1876,Z6756,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7744 u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z5120 u32 32) u48 48) u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1146 7),Z6008,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u74 Z2177 74),Z6906,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3512⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5349 u32 32) u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1396,(R Z6336 u80 80),Z1396,Z1396⟩,⟨(R u63 Z2418 63),Z7268,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3739⟩,⟨⟨Z654,(R (R Z5516 u32 32) u93 93),Z654,Z654⟩,⟨Z1764,(R Z6560 u92 92),Z1764,Z1764⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7563,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,Z4279⟩,⟨⟨Z941,(R Z5753 u109 109),Z941,Z941⟩,⟨Z1931,(R Z6789 u80 80),Z1931,Z1931⟩,⟨(R u126 Z3197 126),Z7769,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4684 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4961,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z996 u52 52),(R (R Z5804 u56 56) u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1981 7),Z6813,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328⟩,⟨⟨Z269,(R (R (R Z5154 u56 56) u84 84) u120 120),Z269,Z269⟩,⟨Z1210,Z6084,Z1210,Z1210⟩,⟨Z2226,Z7015,Z2226,Z2226⟩,Z3572⟩,⟨⟨(R u74 Z485 74),(R Z5419 u93 93),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6412 u92 92),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),(R Z7403 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3824⟩,⟨⟨(R u71 Z746 71),(R Z5592 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z6644,Z1823,Z1823⟩,⟨(R u63 Z2843 63),Z7613,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4440 u32 32) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z5032 u109 109) u117 117),Z35,Z35⟩,⟨Z1079,(R (R (R Z5840 u48 48) u56 56) u120 120),Z1079,Z1079⟩,⟨Z2067,(R Z6842 u92 92),Z2067,Z2067⟩,Z3388⟩,⟨⟨(R u7 Z314 7),(R Z5195 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u93 93),Z6220,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2271,Z7203,Z2271,Z2271⟩,Z3641⟩,⟨⟨Z545,(R (R Z5451 u56 56) u120 120),Z545,Z545⟩,⟨(R u65 Z1703 65),Z6476,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z7465 u80 80),Z2596,Z2596⟩,(R Z4091 u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5640 u32 32) u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1856 116),Z6720,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2954 121),Z7701,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5085 u56 56) u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),Z5974,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),Z6864,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3469⟩,⟨⟨(R u7 Z336 7),(R Z5292 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1364,Z6292,Z1364,Z1364⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7248 u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3696⟩,⟨⟨Z609,(R (R Z5496 u56 56) u120 120),Z609,Z609⟩,⟨Z1746,Z6524,Z1746,Z1746⟩,⟨(R u116 Z2647 116),Z7521,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4171 u84 84)⟩,⟨⟨Z908,(R (R (R Z5690 u48 48) u56 56) u120 120),Z908,Z908⟩,⟨Z1893,Z6761,Z1893,Z1893⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7749 u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4624 u48 48) u109 109)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5125 u32 32) u60 60) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1161 71),Z6020,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2191,Z6912,Z2191,Z2191⟩,Z3522⟩,⟨⟨(R u1 Z398 1),(R Z5366 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1416 u32 32) u60 60),Z6352,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R (R Z2449 u103 103) u109 109),Z7275,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3756⟩,⟨⟨(R u74 Z683 74),(R (R Z5524 u93 93) u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1788,Z6580,Z1788,Z1788⟩,⟨Z2735,(R Z7578 u92 92),Z2735,Z2735⟩,(R Z4308 u60 60)⟩,⟨⟨Z961,(R (R Z5766 u60 60) u109 109),Z961,Z961⟩,⟨Z1951,Z6794,Z1951,Z1951⟩,⟨(R u126 Z3207 126),Z7778,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4700 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4968 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,(R (R Z5812 u60 60) u117 117),Z1034,Z1034⟩,⟨(R u7 Z1990 7),Z6818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3355⟩,⟨⟨Z288,(R (R Z5167 u84 84) u109 109),Z288,Z288⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6176 u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2237,(R Z7178 u92 92),Z2237,Z2237⟩,Z3589⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R Z5427 u93 93) u117 117),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6428,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z7440 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3835⟩,⟨⟨(R Z754 u80 80),(R (R Z5606 u32 32) u60 60),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1831,Z6664,Z1831,Z1831⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z7647 u92 92),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,(R (R Z4464 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5052 u60 60) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R (R Z5847 u48 48) u56 56) u117 117) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2078 u103 103),(R Z6847 u92 92),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3428⟩,⟨⟨(R u71 Z318 71),(R Z5206 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u10 10) u58 58),Z6240,(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2279,Z7209,Z2279,Z2279⟩,Z3647⟩,⟨⟨(R u12 Z554 12),Z5458,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1723,(R Z6494 u92 92),Z1723,Z1723⟩,⟨Z2611,(R Z7479 u80 80),Z2611,Z2611⟩,(R Z4116 u60 60)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5648 u32 32) u60 60) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),Z6725,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2958 121),(R Z7735 u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5984,Z1129,Z1129⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6869,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3493⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z6308 u80 80),Z1384,Z1384⟩,⟨(R u126 Z2390 126),(R Z7253 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3712⟩,⟨⟨Z621,(R (R (R Z5506 u56 56) u60 60) u120 120),Z621,Z621⟩,⟨Z1755,(R Z6542 u92 92),Z1755,Z1755⟩,⟨Z2659,(R Z7526 u92 92),Z2659,Z2659⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z912 u84 84),(R (R Z5703 u60 60) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z6775,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z3046 121),(R Z7754 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4650 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5134 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6044 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,Z6958,Z2200,Z2200⟩,Z3531⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5387 u56 56) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6362 u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2482,Z7287,Z2482,Z2482⟩,Z3780⟩,⟨⟨(R u7 Z707 7),(R (R Z5544 u48 48) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1793,Z6600,Z1793,Z1793⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7588 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4342 u48 48)⟩,⟨⟨(R Z968 u84 84),(R Z5779 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1961,Z6799,Z1961,Z1961⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7799,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩,(R (R (R Z4722 u56 56) u60 60) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,(R (R Z5792 u109 109) u117 117),Z976,Z976⟩,⟨Z1969,Z6805,Z1969,Z1969⟩,⟨Z3319,Z7822,Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5141 u48 48) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,Z6060,Z1177,Z1177⟩,⟨Z2217,(R Z6992 u92 92),Z2217,Z2217⟩,Z3550⟩,⟨⟨(R u65 Z428 65),(R (R Z5401 u48 48) u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,Z6386,Z1585,Z1585⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7353 u92 92),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3787⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1815,Z6620,Z1815,Z1815⟩,⟨Z2825,(R Z7593 u92 92),Z2825,Z2825⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4983 u32 32) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),(R (R (R (R Z5820 u48 48) u56 56) u109 109) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),(R Z6829 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3375⟩,⟨⟨Z295,(R (R (R (R Z5175 u48 48) u56 56) u84 84) u120 120),Z295,Z295⟩,⟨(R u57 Z1248 57),(R Z6194 u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z7193 u80 80),Z2242,Z2242⟩,Z3610⟩,⟨⟨Z519,(R (R Z5435 u32 32) u109 109),Z519,Z519⟩,⟨(R u65 Z1689 65),Z6448,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7449 u80 80) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u1 Z823 1),(R (R Z5623 u32 32) u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1847 116),Z6700,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2947 57),(R Z7688 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4478⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5068 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R (R Z5860 u56 56) u60 60) u120 120),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3445⟩,⟨⟨(R u71 Z325 71),(R Z5241 u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z6260,Z1341,Z1341⟩,⟨(R Z2291 u76 76),Z7223,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3670⟩,⟨⟨(R u12 Z565 12),(R Z5465 u109 109),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1735,Z6506,Z1735,Z1735⟩,⟨(R Z2635 u52 52),(R Z7491 u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4147 u84 84)⟩,⟨⟨Z882,(R Z5672 u109 109),Z882,Z882⟩,⟨Z1866,Z6751,Z1866,Z1866⟩,⟨(R u121 Z2963 121),(R Z7741 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4562 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5115 u32 32) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5996,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2171 74),Z6880,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3503⟩,⟨⟨(R u71 Z361 71),(R (R Z5344 u32 32) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1391 u92 92),(R Z6324 u80 80),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2401,Z7265,Z2401,Z2401⟩,Z3733⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5513 u32 32) u93 93) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1761,(R Z6552 u92 92),Z1761,Z1761⟩,⟨(R u116 Z2706 116),Z7547,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z926,(R (R (R Z5729 u56 56) u109 109) u120 120),Z926,Z926⟩,⟨Z1924,(R Z6785 u80 80),Z1924,Z1924⟩,⟨(R u121 Z3060 121),(R Z7763 u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4667 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4949 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,(R (R Z5798 u48 48) u117 117),Z984,Z984⟩,⟨Z1974,Z6810,Z1974,Z1974⟩,Z3323⟩,⟨⟨Z259,(R (R Z5146 u60 60) u84 84),Z259,Z259⟩,⟨(R Z1205 u56 56),Z6072,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2223,(R Z6996 u92 92),Z2223,Z2223⟩,Z3568⟩,⟨⟨(R u74 Z476 74),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6406,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z7359 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3808⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,Z6638,Z1819,Z1819⟩,⟨(R u63 Z2839 63),Z7605,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5000 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5829 u56 56) u109 109) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6839 u92 92),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3384⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1271 121),Z6208,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2257 12),(R Z7199 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3632⟩,⟨⟨(R Z541 u76 76),(R (R Z5439 u32 32) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1698 65),Z6464,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2587 116),(R Z7461 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5632 u32 32) u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z6717,Z1851,Z1851⟩,⟨(R u121 Z2951 121),(R Z7692 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5075 u32 32) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z5964,Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z6860,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3451⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5283 u60 60),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1352,Z6276,Z1352,Z1352⟩,⟨Z2310,(R Z7238 u92 92),Z2310,Z2310⟩,Z3690⟩,⟨⟨Z603,(R Z5483 u109 109),Z603,Z603⟩,⟨Z1740,Z6516,Z1740,Z1740⟩,⟨(R u116 Z2644 116),Z7500,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨Z897,(R (R Z5680 u48 48) u109 109),Z897,Z897⟩,⟨Z1879,Z6757,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7745 u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4594 u48 48)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5121 u32 32) u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1148 7),Z6012,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2180 74),(R Z6907 u92 92),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3517⟩,⟨⟨(R u71 Z367 71),(R (R Z5350 u32 32) u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u12 Z1397 12),(R Z6340 u80 80),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2423 u48 48),Z7269,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3741⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z5517 u32 32) u93 93) u117 117),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1765,(R Z6568 u92 92),Z1765,Z1765⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7565,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4292⟩,⟨⟨Z942,(R (R Z5758 u56 56) u120 120),Z942,Z942⟩,⟨Z1937,(R Z6790 u80 80),Z1937,Z1937⟩,⟨(R u126 Z3198 126),Z7771,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4688 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4962 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5807 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6814,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3351⟩,⟨⟨Z270,(R (R Z5157 u84 84) u109 109),Z270,Z270⟩,⟨Z1222,Z6092,Z1222,Z1222⟩,⟨Z2230,Z7021,Z2230,Z2230⟩,Z3574⟩,⟨⟨(R u74 Z486 74),(R Z5420 u93 93),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6416,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R (R Z7413 u80 80) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3825⟩,⟨⟨(R u71 Z748 71),(R (R Z5594 u32 32) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z6652,Z1825,Z1825⟩,⟨(R Z2848 u56 56),Z7623,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4448 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5040 u48 48) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5841 u48 48) u60 60),Z1082,Z1082⟩,⟨Z2071,(R Z6843 u92 92),Z2071,Z2071⟩,Z3390⟩,⟨⟨(R u7 Z315 7),(R Z5200 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1288,Z6224,Z1288,Z1288⟩,⟨Z2273,Z7204,Z2273,Z2273⟩,Z3642⟩,⟨⟨(R u12 Z551 12),(R Z5452 u60 60),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1704 65),Z6480,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),(R Z7469 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u65 Z851 65),(R (R Z5641 u32 32) u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,(R Z6721 u92 92),Z1857,Z1857⟩,⟨(R u121 Z2955 121),Z7708,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4516⟩⟩,⟨⟨⟨Z88,(R (R Z5086 u60 60) u84 84),Z88,Z88⟩,⟨(R Z1126 u94 94),Z5976,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z6865,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R (R Z5300 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R Z6296 u80 80),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7249 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3707⟩,⟨⟨Z615,(R Z5499 u117 117),Z615,Z615⟩,⟨Z1749,Z6532,Z1749,Z1749⟩,⟨(R u116 Z2649 116),(R Z7522 u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z909,(R (R Z5691 u48 48) u60 60),Z909,Z909⟩,⟨Z1894,Z6763,Z1894,Z1894⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7750 u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5127 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1163 71),Z6028,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6913,Z2194,Z2194⟩,Z3524⟩,⟨⟨(R u1 Z404 1),(R (R Z5379 u56 56) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1459,Z6356,Z1459,Z1459⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z7278,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3763⟩,⟨⟨(R u74 Z696 74),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1789,Z6584,Z1789,Z1789⟩,⟨Z2738,Z7582,Z2738,Z2738⟩,(R Z4313 u93 93)⟩,⟨⟨(R Z964 u84 84),(R (R Z5770 u48 48) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1953,Z6795,Z1953,Z1953⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7781,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4971 u93 93) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R (R (R Z5814 u56 56) u60 60) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z6819 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3357⟩,⟨⟨Z289,(R (R (R Z5168 u84 84) u109 109) u117 117),Z289,Z289⟩,⟨(R (R Z1233 u84 84) u120 120),Z6180,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2238,Z7184,Z2238,Z2238⟩,Z3593⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1659,Z6432,Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R (R Z7444 u80 80) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3854⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z5611 u32 32),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1833,Z6672,Z1833,Z1833⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z7648 u92 92),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5054 u56 56) u60 60) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5848 u48 48) u60 60) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6848,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3433⟩,⟨⟨(R u71 Z319 71),(R Z5209 u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z6244,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2280,Z7214,Z2280,Z2280⟩,Z3649⟩,⟨⟨(R u12 Z555 12),Z5459,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1724,(R Z6496 u92 92),Z1724,Z1724⟩,⟨Z2613,(R Z7483 u80 80),Z2613,Z2613⟩,(R Z4123 u84 84)⟩,⟨⟨Z864,(R (R (R (R Z5650 u32 32) u56 56) u60 60) u120 120),Z864,Z864⟩,⟨(R u116 Z1861 116),Z6726,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2959 121),(R Z7736 u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5102 u32 32) u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6874,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3495⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5310 u56 56) u60 60) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,(R (R Z6310 u80 80) u92 92),Z1386,Z1386⟩,⟨(R u126 Z2391 126),(R Z7254 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3713⟩,⟨⟨Z623,(R (R Z5509 u32 32) u93 93),Z623,Z623⟩,⟨Z1757,(R Z6544 u92 92),Z1757,Z1757⟩,⟨Z2665,(R Z7527 u92 92),Z2665,Z2665⟩,(R (R Z4184 u60 60) u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5705 u56 56) u60 60) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6779 u80 80),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z3047 121),(R Z7756 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4654 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z6048,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2206,(R Z6961 u92 92),Z2206,Z2206⟩,Z3534⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5390 u48 48) u109 109),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1553,(R Z6364 u92 92),Z1553,Z1553⟩,⟨Z2485,Z7289,Z2485,Z2485⟩,Z3782⟩,⟨⟨(R u7 Z710 7),(R (R Z5551 u93 93) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1799,Z6604,Z1799,Z1799⟩,⟨(R u126 Z2815 126),(R Z7589 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4343 u48 48)⟩,⟨⟨Z971,(R (R Z5780 u56 56) u120 120),Z971,Z971⟩,⟨Z1962,Z6800,Z1962,Z1962⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7800,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩,(R (R (R Z4723 u56 56) u60 60) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31481 ok31481)
