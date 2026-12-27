import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s15487 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 112162400469046) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 855785094336987158) (lf 130304007577741) (lf 130304007577741)) (lf 14832803997) (lf 1116991672695062580)) (node (node (lf 1302667) (lf 1026926274868330560) (lf 1302667) (lf 1302667)) (lf 12416639157) (lf 15906480301) (lf 10201022488)) (node (node (lf 711652314142883974) (lf 1080987063388209238) (lf 711652314142883974) (lf 711652314142883974)) (lf 125907840311491) (lf 1121531563521802424) (lf 1026906483658801180)) (node (node (lf 12013838499) (lf 828755799051681800) (lf 12013838499) (lf 12013838499)) (lf 132506252353681) (lf 3375461) (lf 112161729380396))) (node (node (node (lf 1089541) (lf 1035927978309894198) (lf 1089541) (lf 1089541)) (node (lf 16040452267) (lf 8781541976481743814682) (lf 16040452267) (lf 16040452267)) (lf 123709823844560) (lf 136348770959418)) (node (node (lf 14026940557) (lf 14227947604) (lf 14026940557) (lf 14026940557)) (lf 9150449853405433594008) (lf 1080995317645164718) (lf 126454038577176)) (node (node (lf 119307280490633) (lf 1117024657037197418) (lf 119307280490633) (lf 119307280490633)) (lf 113263053914246) (lf 3227913) (lf 126454307012636)) (node (node (lf 15369281669) (lf 7453340364479616499720) (lf 15369281669) (lf 15369281669)) (lf 1531272257522401300) (lf 3424633) (lf 9150666019036560490540))) (node (node (node (lf 1122439) (lf 15301640250) (lf 1122439) (lf 1122439)) (node (lf 132504104607889) (lf 8781559997477323096102) (lf 132504104607889) (lf 132504104607889)) (lf 1603338648727093284) (lf 16644104312)) (node (node (lf 46731190542357) (lf 15033417824) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956087) (lf 2007267) (lf 6641602571436743295004)) (node (node (lf 18143888236557) (lf 5682272789415183171592) (lf 18143888236557) (lf 18143888236557)) (lf 130306155323589) (lf 3195179) (lf 7084360466799689891884)) (node (node (lf 11208532105) (lf 7969687071156861091852) (lf 11208532105) (lf 11208532105)) (lf 48934106603545) (lf 10201653272) (lf 8486367063997741006900))) (node (node (node (lf 1663115) (lf 126452293746746) (lf 1663115) (lf 1663115)) (node (lf 1098977826827436180) (lf 1071978769453793374) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1108012517094375590) (lf 702645108646051864)) (node (node (lf 6641530511650192507012) (lf 9150621000632472748108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953518256) (lf 8121147447) (lf 8412526031313100505116)) (node (node (lf 12819095707) (lf 7674539163777948139528) (lf 12819095707) (lf 12819095707)) (lf 16040730831) (lf 3195211) (lf 1008900880973905964)) (node (node (lf 58827831894059) (lf 7969669061156398088212) (lf 58827831894059) (lf 58827831894059)) (lf 136354476007576) (lf 11543830572) (lf 8855464075059188760628)))) (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 7969930271034297679894) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12913288357382309134366) (lf 12214951990)) (node (node (lf 1433759) (lf 8486529200181396406336) (lf 1433759) (lf 1433759)) (lf 136902151184567) (lf 69826572574827) (lf 105563317338136)) (node (node (lf 1253401) (lf 126452293746774) (lf 1253401) (lf 1253401)) (lf 125907840311429) (lf 16376496348) (lf 105563585773596)) (node (node (lf 15235113123) (lf 7453250292487068925960) (lf 15235113123) (lf 15235113123)) (lf 1080987069898670224) (lf 3457383) (lf 125355869110316))) (node (node (node (lf 4630618117) (lf 918839882200645690) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446957) (lf 122058139484192) (lf 62126769446957) (lf 62126769446957)) (lf 7181492323) (lf 1035933476740448320)) (node (node (lf 1812127763) (lf 15033172054) (lf 1812127763) (lf 1812127763)) (lf 483381) (lf 1657386792259289136) (lf 10201579544)) (node (node (lf 972861642219094152) (lf 5682227753418909384712) (lf 972861642219094152) (lf 972861642219094152)) (lf 12175328513094792527882) (lf 3260687) (lf 10470015004)) (node (node (lf 125906229436549) (lf 7453367386077380771848) (lf 125906229436549) (lf 125906229436549)) (lf 9003002018649834406036) (lf 3539321) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 16643981370) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 972878685991010346) (lf 3959873587) (lf 3959873587)) (lf 1099004218327990436) (lf 126452897726550)) (node (node (lf 117108257235091) (lf 136354743648356) (lf 117108257235091) (lf 117108257235091)) (lf 106115691372703) (lf 2023603) (lf 94568469331996)) (node (node (lf 120956816408724) (lf 7231799291609604079624) (lf 120956816408724) (lf 120956816408724)) (lf 8707854109071898132676) (lf 3522869) (lf 8486313016404165951532)) (node (node (lf 12416589989) (lf 972854491231813644) (lf 12416589989) (lf 12416589989)) (lf 66526963769429) (lf 1116976279800709144) (lf 12080300084))) (node (node (node (lf 42333143932933) (lf 116561118134336) (lf 42333143932933) (lf 42333143932933)) (node (lf 11437512784544503578646) (lf 1071964470836527172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66527500755045) (lf 702645113209454616)) (node (node (lf 7822230220957683957892) (lf 1080980466318360660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 13624713411) (lf 7986798679) (lf 819740897981153308)) (node (node (lf 14966841503) (lf 999873890375434248) (lf 14966841503) (lf 14966841503)) (lf 16040714439) (lf 3391821) (lf 1080958476085575724)) (node (node (lf 783720904639398026) (lf 747678904554356756) (lf 783720904639398026) (lf 783720904639398026)) (lf 122060556353738) (lf 1116987274648551468) (lf 100061329965110)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 7010510430214329516058) (lf 3154468903) (lf 3154468903)) (lf 1843297) (lf 1116992772475125814)) (node (node (lf 1140957193) (lf 126457528238156) (lf 1140957193) (lf 1140957193)) (lf 12953526453) (lf 61030076833871) (lf 864774698452910104)) (node (node (lf 48930482233367) (lf 8855473106447699329120) (lf 48930482233367) (lf 48930482233367)) (lf 1026932878448541828) (lf 3195139) (lf 8486367050803601473564)) (node (node (lf 15369281699) (lf 7305703361494888349704) (lf 15369281699) (lf 15369281699)) (lf 5839151171) (lf 3408241) (lf 136350985551916))) (node (node (node (lf 11074084997) (lf 1035933474257109050) (lf 11074084997) (lf 11074084997)) (node (lf 16174686383) (lf 7969759141945038684196) (lf 16174686383) (lf 16174686383)) (lf 15369789603) (lf 13691347020)) (node (node (lf 14161191059) (lf 16107044950) (lf 14161191059) (lf 14161191059)) (lf 532525) (lf 132507124760752) (lf 954846691000483864)) (node (node (lf 1269787) (lf 7010393326728413020168) (lf 1269787) (lf 1269787)) (lf 13893198019) (lf 3490073) (lf 85770363387932)) (node (node (lf 56628540203047) (lf 8191264170624869285896) (lf 56628540203047) (lf 56628540203047)) (lf 52232641470487) (lf 3359103) (lf 918833285130829876))) (node (node (node (lf 684626317392527492) (lf 125351037157434) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388643) (lf 972878686393663536) (lf 12282388643) (lf 12282388643)) (lf 61029942616135) (lf 1080990363735162982)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 105565935485086) (lf 1108019663920054450) (lf 774704904928591900)) (node (node (lf 2214846487) (lf 8191029983444245594120) (lf 2214846487) (lf 2214846487)) (lf 8707854107422429315212) (lf 3391803) (lf 100067101294636)) (node (node (lf 828759099600830600) (lf 7969759128750899150860) (lf 828759099600830600) (lf 828759099600830600)) (lf 136904298930389) (lf 10470088732) (lf 12080463924))) (node (node (node (lf 7526974222789667537028) (lf 126456722931776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642742935) (lf 1071975465952804952) (lf 105015642742935) (lf 105015642742935)) (lf 1630363545429098570) (lf 94568200896536)) (node (node (lf 30238650343447) (lf 8486529211176512684116) (lf 30238650343447) (lf 30238650343447)) (lf 14161600707) (lf 16577781943) (lf 7822239228152575868956)) (node (node (lf 53330676293661) (lf 7305649318299359805448) (lf 53330676293661) (lf 53330676293661)) (lf 53331750395921) (lf 3490133) (lf 7527136367765052981292)) (node (node (lf 26941055131685) (lf 972858889278324756) (lf 26941055131685) (lf 26941055131685)) (lf 1843421) (lf 98965375107124) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 1026920777310191670) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 999900282681540634) (lf 12819243183) (lf 12819243183)) (lf 123709890961617) (lf 123154631229498)) (node (node (lf 2214731785) (lf 13691240524) (lf 2214731785) (lf 2214731785)) (lf 16711622837) (lf 131957436235982) (lf 116558433779736)) (node (node (lf 10330573015638421454868) (lf 9150621013826612281444) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 56630687948871) (lf 3514795) (lf 116558702215196)) (node (node (lf 12148121765) (lf 972878683709308936) (lf 12148121765) (lf 12148121765)) (lf 14295916691) (lf 3391859) (lf 8486529189186280128556))) (node (node (node (lf 13221601413) (lf 13690830906) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 7305676356389798494246) (lf 132504104607917) (lf 132504104607917)) (lf 57731139018789) (lf 15301959780)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 368669) (lf 811091) (lf 8486529178191163850776)) (node (node (lf 10537361555) (lf 5682263782215928414216) (lf 10537361555) (lf 10537361555)) (lf 42336231399437) (lf 3195173) (lf 1026906485403975708)) (node (node (lf 127005875298467) (lf 7305577262904345001996) (lf 127005875298467) (lf 127005875298467)) (lf 103367511432038939215052822) (lf 702645114081869848) (lf 98963160514612))) (node (node (node (lf 614411) (lf 1080989262411497530) (lf 614411) (lf 614411)) (node (lf 101716973625493) (lf 1071965575314260038) (lf 101716973625493) (lf 101716973625493)) (lf 108203214782563847118798886) (lf 9329164394)) (node (node (lf 117110136316053) (lf 136355548954736) (lf 117110136316053) (lf 117110136316053)) (lf 35738356162593) (lf 2007221) (lf 6715425576528734748700)) (node (node (lf 4228112407) (lf 7010456377123196321800) (lf 4228112407) (lf 4228112407)) (lf 6375989319) (lf 3211591) (lf 11543199788)) (node (node (lf 101166882275464) (lf 1071957875780075532) (lf 101166882275464) (lf 101166882275464)) (lf 136354476007636) (lf 810742500255236140) (lf 8412670159695316156468))) (node (node (node (lf 1187975) (lf 12885934144) (lf 1187975) (lf 1187975)) (lf 9076626847213796245654) (lf 16175177933) (lf 98966247473176)) (node (node (lf 100615582834835) (lf 9150621005030519259220) (lf 100615582834835) (lf 100615582834835)) (lf 8338874188302428700867) (lf 206716307161176) (lf 864776894657544220)) (node (node (lf 2885984291) (lf 7305658325498614562824) (lf 2885984291) (lf 2885984291)) (lf 132506252353743) (lf 3408225) (lf 8486367059599694495788)) (node (node (lf 24741897609229) (lf 7010456384819777716246) (lf 24741897609229) (lf 24741897609229)) (lf 15101305045) (lf 1026919680415924276) (lf 8265006136212335362102))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 116560447045686) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 130303739076749) (lf 972878684648833046) (lf 130303739076749) (lf 130303739076749)) (lf 14832738461) (lf 1116991672963498036)) (node (node (lf 1433739) (lf 105560230510656) (lf 1433739) (lf 1433739)) (lf 101717107974297) (lf 1080994217999302828) (lf 1026904284635545624)) (node (node (lf 819738705199775878) (lf 1035953265466703958) (lf 819738705199775878) (lf 819738705199775878)) (lf 125908377182403) (lf 1121531563521802424) (lf 85769020981276)) (node (node (lf 15235063971) (lf 7010528434717234380808) (lf 15235063971) (lf 15235063971)) (lf 1080987069898670284) (lf 3391845) (lf 116559775957036))) (node (node (node (lf 872488965) (lf 100064014712886) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 8781559990880253329434) (lf 12819226791) (lf 12819226791)) (lf 1859683) (lf 9329164346)) (node (node (lf 11879456905) (lf 131955623329876) (lf 11879456905) (lf 11879456905)) (lf 34638576050203) (lf 131407076245678) (lf 10201415704)) (node (node (lf 119309428007061) (lf 136347898544234) (lf 119309428007061) (lf 119309428007061)) (lf 126457663250566) (lf 3162383) (lf 10469851164)) (node (node (lf 99517413499013) (lf 8191210127429340741640) (lf 99517413499013) (lf 99517413499013)) (lf 119311307415701) (lf 3449251) (lf 1080958477025542188))) (node (node (node (lf 1237127) (lf 15435874362) (lf 1237127) (lf 1237127)) (node (lf 8855301943827497320592) (lf 828759099868315690) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 130307497435301) (lf 16644137080)) (node (node (lf 46732801155093) (lf 126459138850916) (lf 46732801155093) (lf 46732801155093)) (lf 69823350956063) (lf 2007219) (lf 6715389547731715719196)) (node (node (lf 15944730714125) (lf 6272568599774962565128) (lf 15944730714125) (lf 15944730714125)) (lf 114912724033677) (lf 3244331) (lf 98967589650476)) (node (node (lf 12416589991) (lf 8781343810401557757964) (lf 12416589991) (lf 12416589991)) (lf 66526963769431) (lf 10201686040) (lf 864790091615698996))) (node (node (node (lf 1155085) (lf 131948912394298) (lf 1155085) (lf 1155085)) (node (lf 1098979476296204436) (lf 130854232637544) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1108016365720617126) (lf 7084252369413516525592)) (node (node (lf 7822122132367603810436) (lf 1026937269984608340) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4765294659) (lf 8523800679) (lf 8486313007608072929308)) (node (node (lf 14966579355) (lf 101164196823048) (lf 14966579355) (lf 14966579355)) (lf 13893198023) (lf 3260747) (lf 1026915279751823404)) (node (node (lf 58827831861283) (lf 693635708623208468) (lf 58827831861283) (lf 58827831861283)) (lf 1117015867454554264) (lf 11543863340) (lf 1026919679543509044)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 972859989864153110) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101321423) (lf 100064618528822)) (node (node (lf 1695903) (lf 1026926276613275712) (lf 1695903) (lf 1695903)) (lf 12416639129) (lf 69826572574823) (lf 7822284261949826400280)) (node (node (lf 18143619768341) (lf 1117024657037197398) (lf 18143619768341) (lf 18143619768341)) (lf 125908377182341) (lf 1720444884563640414) (lf 7822284264148849655836)) (node (node (lf 1351717) (lf 8191120055436793167880) (lf 1351717) (lf 1351717)) (lf 1080987069898653840) (lf 3391851) (lf 126455380754476))) (node (node (node (lf 4630814725) (lf 954868679756480570) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446929) (lf 130854232637472) (lf 62126769446929) (lf 62126769446929)) (lf 7181459523) (lf 1116998270033264704)) (node (node (lf 10134659219) (lf 15301640278) (lf 10134659219) (lf 10134659219)) (lf 483373) (lf 132507191877809) (lf 7822338305145354944536)) (node (node (lf 972878684850667668) (lf 6051162634893771505672) (lf 972878684850667668) (lf 972878684850667668)) (lf 113813212455107) (lf 3293455) (lf 918820091662532636)) (node (node (lf 8412526040113556504708) (lf 7453376393276635529224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9002984002601856041108) (lf 3187075) (lf 8412535051706494795828))) (node (node (node (lf 1188963496839159812) (lf 1032250) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12282405043) (lf 101166479114282) (lf 12282405043) (lf 12282405043)) (lf 9003074083391570215076) (lf 126453166162006)) (node (node (lf 99516339626131) (lf 15301853284) (lf 99516339626131) (lf 99516339626131)) (lf 864796144030826654) (lf 1859795) (lf 7822194192156302082076)) (node (node (lf 120956816408716) (lf 7305586267904576503816) (lf 120956816408716) (lf 120956816408716)) (lf 8117504253868195217548) (lf 3359031) (lf 810742499382820908)) (node (node (lf 11879620745) (lf 7010501415318493364236) (lf 11879620745) (lf 11879620745)) (lf 53332287332377) (lf 810733704162213916) (lf 123157382692916))) (node (node (node (lf 95118293049477) (lf 12885606464) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 8781560015069509140550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66528037642343) (lf 6641602569237720039448)) (node (node (lf 7822230220957885309060) (lf 1117009263874195540) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 14161584323) (lf 7986667575) (lf 7084369465202851627036)) (node (node (lf 35736342749209) (lf 6272631650169745866760) (lf 35736342749209) (lf 35736342749209)) (lf 16040845519) (lf 3244369) (lf 1116987273641410604)) (node (node (lf 94569476931722) (lf 101165002129428) (lf 94569476931722) (lf 94569476931722)) (lf 122060556353690) (lf 1116987274916986924) (lf 1026920777309962294)))) (node (node (node (node (lf 1204363) (lf 12214845494) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 8781415875692177211418) (lf 4228243499) (lf 4228243499)) (lf 53332689952801) (lf 105562444922938)) (node (node (lf 2214731789) (lf 13691076684) (lf 2214731789) (lf 2214731789)) (lf 106115288703129) (lf 61030076833839) (lf 9150449835259330035736)) (node (node (lf 48929945346057) (lf 1035951068054077536) (lf 48929945346057) (lf 48929945346057)) (lf 1026937276495052932) (lf 3318163) (lf 864776897476165660)) (node (node (lf 99517413499043) (lf 7453277314084833198088) (lf 99517413499043) (lf 99517413499043)) (lf 5839151123) (lf 3457393) (lf 11543756844))) (node (node (node (lf 13221568645) (lf 105560230330426) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607919) (lf 7010555471708161441828) (lf 132504104607919) (lf 132504104607919)) (lf 15504007363) (lf 14228185172)) (node (node (lf 10403111059) (lf 16643981398) (lf 10403111059) (lf 10403111059)) (lf 532509) (lf 132506990543024) (lf 8855392002071987912728)) (node (node (lf 10404098780955983101962) (lf 7305541231908302716936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 927853687049044106) (lf 3195163) (lf 8412724189696705167388)) (node (node (lf 1324114368627269666) (lf 972852293282758664) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 52232641372183) (lf 3383707) (lf 1008905279020417076))) (node (node (node (lf 1138699) (lf 7114244154) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 891817192172601406) (lf 12282388627) (lf 12282388627)) (lf 61029942616103) (lf 1117019160754192486)) (node (node (lf 117108525703317) (lf 15436071014) (lf 117108525703317) (lf 117108525703317)) (lf 864796144030826654) (lf 2040053) (lf 8855211860285916020764)) (node (node (lf 2080595991) (lf 6125012661583527231496) (lf 2080595991) (lf 2080595991)) (lf 5436465223) (lf 3350935) (lf 819749695953223724)) (node (node (lf 101166882275492) (lf 7010555458514021908492) (lf 101166882275492) (lf 101166882275492)) (lf 123709622493337) (lf 954848892238331932) (lf 131953475846196))) (node (node (node (lf 7527046280383705464964) (lf 12885770304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 7010591510958326464662) (lf 1630363545429098538) (lf 7822194189957278826520)) (node (node (lf 47832447000599) (lf 8855464092651374805076) (lf 47832447000599) (lf 47832447000599)) (lf 15235342531) (lf 2039929) (lf 819740899860201500)) (node (node (lf 53330676293657) (lf 7453223270889304653832) (lf 53330676293657) (lf 53330676293657)) (lf 12396644407632502292496) (lf 3359063) (lf 7822284272944942678060)) (node (node (lf 3288703019) (lf 972878684514615316) (lf 3288703019) (lf 3288703019)) (lf 1810645) (lf 12080701492) (lf 7527136373262611120182)))) (node (node (node (node (lf 1597587) (lf 1035927976699150390) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 7305766421785276301338) (lf 16040468655) (lf 16040468655)) (lf 123709958095064) (lf 126453166161978)) (node (node (lf 5435957257) (lf 14227783764) (lf 5435957257) (lf 5435957257)) (lf 12953526425) (lf 131957436235950) (lf 10201251864)) (node (node (lf 10330573015638421454856) (lf 1117019159479009382) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1468229558850871362) (lf 3547567) (lf 10469687324)) (node (node (lf 15369347237) (lf 1071957875511640072) (lf 15369347237) (lf 15369347237)) (lf 1728707) (lf 3252619) (lf 9150611975841031946284))) (node (node (node (lf 11074183301) (lf 14227767354) (lf 11074183301) (lf 11074183301)) (node (lf 12953460881) (lf 8781415882289246978086) (lf 12953460881) (lf 12953460881)) (lf 1603338648727339076) (lf 15436144742)) (node (node (lf 7748434236364146507923) (lf 15033253984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564735) (lf 811059) (lf 8855464059666025971736)) (node (node (lf 711654513434574986) (lf 828743704423596040) (lf 711654513434574986) (lf 711654513434574986)) (lf 44535388872717) (lf 3227941) (lf 1035913684658733084)) (node (node (lf 8486322024707295297670) (lf 7453151215494289850380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1777753) (lf 774702708119928856) (lf 98964502691892))) (node (node (node (lf 1155211) (lf 1117018059967332410) (lf 1155211) (lf 1155211)) (node (lf 1098979476296319140) (lf 111063023288394) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1108016365720846534) (lf 1117024658312331376)) (node (node (lf 99516339626117) (lf 16107159664) (lf 99516339626117) (lf 99516339626117)) (lf 106115624272048) (lf 8523817079) (lf 810733698726395932)) (node (node (lf 6375596055) (lf 7231817306008113594376) (lf 6375596055) (lf 6375596055)) (lf 7449862223) (lf 3227975) (lf 918828887084318764)) (node (node (lf 101166882259080) (lf 1071933684510949388) (lf 101166882259080) (lf 101166882259080)) (lf 123159866671256) (lf 819749699509993516) (lf 1026919677798563892))) (node (node (node (lf 1302673) (lf 954868679890862144) (lf 1302673) (lf 1302673)) (lf 9076653869361651826838) (lf 16175177901) (lf 810731501582188568)) (node (node (lf 100615985504407) (lf 1080980466318524500) (lf 100615985504407) (lf 100615985504407)) (lf 1613893) (lf 206716307046488) (lf 10469457948)) (node (node (lf 2886000675) (lf 7453232278088559411208) (lf 2886000675) (lf 2886000675)) (lf 132506252353741) (lf 3440993) (lf 864785693569187884)) (node (node (lf 3288703013) (lf 8191048005539336503318) (lf 3288703013) (lf 3288703013)) (lf 15101305037) (lf 1035926879670681652) (lf 8412580088802280210486))))) (node (node (node (node (node (lf 1106053) (lf 12214517814) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 1071957876451164182) (lf 792728653582860428) (lf 792728653582860428)) (lf 1826911) (lf 100064886734902)) (node (node (lf 1695883) (lf 8412724209487914467392) (lf 1695883) (lf 1695883)) (lf 12953526455) (lf 1957999) (lf 83569997725720)) (node (node (lf 819742003801809030) (lf 1080989262411497558) (lf 819742003801809030) (lf 819742003801809030)) (lf 125908377247941) (lf 136905573990584) (lf 1080949679992553500)) (node (node (lf 11476983971) (lf 7231889363602151653384) (lf 11476983971) (lf 11476983971)) (lf 1008921229322190992) (lf 3424613) (lf 11543429164))) (node (node (node (lf 1409359877) (lf 1116992771602710582) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 104465953177632) (lf 16040583343) (lf 16040583343)) (lf 6913040483) (lf 12886007872)) (node (node (lf 14026940553) (lf 136353669906516) (lf 14026940553) (lf 14026940553)) (lf 11584834533905444192282) (lf 1657386792662138960) (lf 131951596797976)) (node (node (lf 119309428007049) (lf 1117024657439916144) (lf 119309428007049) (lf 119309428007049)) (lf 1663051) (lf 3211535) (lf 131951865233436)) (node (node (lf 125906229502117) (lf 8781505937789120135176) (lf 125906229502117) (lf 125906229502117)) (lf 121510330671253) (lf 3473785) (lf 1116987274044571692))) (node (node (node (lf 1368199) (lf 868410) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 7969786166841337839658) (lf 1466419) (lf 1466419)) (lf 1099008066820260036) (lf 1106046)) (node (node (lf 46732801187861) (lf 15301689444) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705591) (lf 2023651) (lf 774704901707366428)) (node (node (lf 18143888187405) (lf 828744803935240200) (lf 18143888187405) (lf 18143888187405)) (lf 130306155323533) (lf 3309867) (lf 7527082324569524437036)) (node (node (lf 11879637129) (lf 891789696731185164) (lf 11879637129) (lf 11879637129)) (lf 53332287348761) (lf 954846693215076376) (lf 8855301945472603127860))) (node (node (node (lf 24740957921293) (lf 1117024657037197370) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307581975) (lf 8781532989073698357310) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 85772107743256)) (node (node (lf 7822230220957885309074) (lf 1035944469373567060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 5033746499) (lf 8523800663) (lf 810733701947621404)) (node (node (lf 12819095703) (lf 891787497707929608) (lf 12819095703) (lf 12819095703)) (lf 16040714443) (lf 3293515) (lf 1035922479140782124)) (node (node (lf 90067113590792198824411146) (lf 7305604288900155785236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14967005339) (lf 94567328825388) (lf 864791188308705334)))) (node (node (node (node (lf 1597573) (lf 12214681654) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 891797393312579610) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101321375) (lf 1035927979182309430)) (node (node (lf 1695919) (lf 1035933475868033088) (lf 1695919) (lf 1695919)) (lf 16711622839) (lf 69826572574767) (lf 864774697110732824)) (node (node (lf 13745439023113) (lf 8486529217773582450784) (lf 13745439023113) (lf 13745439023113)) (lf 1026937276964839618) (lf 1720444884563640382) (lf 864776896133988380)) (node (node (lf 10773132750418740527108) (lf 8781415865796572561416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1728595) (lf 3441003) (lf 11543593004))) (node (node (node (lf 9463472261) (lf 105558888153146) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 118754235842592) (lf 11879702701) (lf 11879702701)) (lf 15504023779) (lf 105562445430848)) (node (node (lf 10403094675) (lf 15435874390) (lf 10403094675) (lf 10403094675)) (lf 483357) (lf 132507124990160) (lf 8412670144302153367576)) (node (node (lf 972878684850667656) (lf 6272523563778688778248) (lf 972878684850667656) (lf 972878684850667656)) (lf 13893214411) (lf 3326223) (lf 8412670146501176623132)) (node (node (lf 1368103) (lf 7969885227341442498568) (lf 1368103) (lf 1368103)) (lf 9003002017000365523092) (lf 3219847) (lf 864790088797077556))) (node (node (node (lf 145136608681988) (lf 1026937269984591930) (lf 145136608681988) (lf 145136608681988)) (node (lf 12148170915) (lf 8781505956480817807402) (lf 12148170915) (lf 12148170915)) (lf 1099008066820014244) (lf 125353654730852)) (node (node (lf 117108525670547) (lf 15435907174) (lf 117108525670547) (lf 117108525670547)) (lf 105565935550638) (lf 1859763) (lf 774704903586414620)) (node (node (lf 990878240020267148) (lf 7453160220494521352200) (lf 990878240020267148) (lf 990878240020267148)) (lf 8707800064226900869260) (lf 3424567) (lf 819749694074175532)) (node (node (lf 12416491657) (lf 7969732107153134878732) (lf 12416491657) (lf 12416491657)) (lf 66526426865689) (lf 85771235573788) (lf 125356405981236))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091735) (lf 1071965570348154950) (lf 105015777091735) (lf 105015777091735)) (lf 66528037642341) (lf 774702702684110872)) (node (node (lf 1237015) (lf 8855446078252865290324) (lf 1237015) (lf 1237015)) (lf 15235326147) (lf 16712130791) (lf 100066027552796)) (node (node (lf 35736342732825) (lf 6493992579054663139336) (lf 35736342732825) (lf 35736342732825)) (lf 1712209) (lf 3375445) (lf 94566456180780)) (node (node (lf 95668988559498) (lf 891794094777696276) (lf 95668988559498) (lf 95668988559498)) (lf 120960373571738) (lf 94567329153068) (lf 1035927976698921014)))) (node (node (node (node (lf 1335435) (lf 954863182332723254) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 855785094605422618) (lf 4228243495) (lf 4228243495)) (lf 1585320401457315872) (lf 1105978)) (node (node (lf 3288473613) (lf 131955086458956) (lf 3288473613) (lf 3288473613)) (lf 136902151184565) (lf 132507192058063) (lf 864774699795087384)) (node (node (lf 18143619751945) (lf 9150666047623862812768) (lf 18143619751945) (lf 18143619751945)) (lf 1026937276964839556) (lf 3449251) (lf 8855301932278463594524)) (node (node (lf 125905692565667) (lf 855785093397463048) (lf 125905692565667) (lf 125905692565667)) (lf 1745107) (lf 3482023) (lf 954857684774584364))) (node (node (node (lf 10000375941) (lf 1080969471201902650) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 7969786163542802956324) (lf 12953460909) (lf 12953460909)) (lf 15504007331) (lf 1106006)) (node (node (lf 12013723795) (lf 1032278) (lf 12013723795) (lf 12013723795)) (lf 434221) (lf 974947) (lf 9150539907251877609496)) (node (node (lf 10404224882845128286218) (lf 7453115184498247565320) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1679437) (lf 3277083) (lf 1008892086894460956)) (node (node (lf 12282355879) (lf 1071931485487693832) (lf 12282355879) (lf 12282355879)) (lf 103367511432038939215151126) (lf 3441023) (lf 1026919677798334516))) (node (node (node (lf 221195) (lf 8456421434) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 972881985465417790) (lf 1482805) (lf 1482805)) (lf 57731273252903) (lf 126453166358630)) (node (node (lf 99516071190661) (lf 16107044970) (lf 99516071190661) (lf 99516071190661)) (lf 105015575691422) (lf 2007269) (lf 9150359765465805717532)) (node (node (lf 4228112411) (lf 6272586614173472079880) (lf 4228112411) (lf 4228112411)) (lf 5302214727) (lf 3547567) (lf 819749698637578284)) (node (node (lf 96768164659336) (lf 7969786150348663422988) (lf 96768164659336) (lf 96768164659336)) (lf 136903762026649) (lf 1080949681536499740) (lf 136351522422836))) (node (node (node (lf 9961593105864873607178) (lf 131954281152576) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 9076653869361651925158) (lf 1630361895557480490) (lf 774702704563159064)) (node (node (lf 10256777031044749778962) (lf 1026937271729553492) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 14161633475) (lf 1693419988264484952) (lf 8264961085922410414108)) (node (node (lf 87046201075363972919787536) (lf 6272640657369000624136) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 123709085573325) (lf 3277151) (lf 864785692227010604)) (node (node (lf 26941055131661) (lf 972858890352525332) (lf 26941055131661) (lf 26941055131661)) (lf 1810637) (lf 12080734260) (lf 7822284278442500816950)))) (node (node (node (node (lf 1597603) (lf 100064014549046) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 8191210137324945391642) (lf 11745452199) (lf 11745452199)) (lf 123709958095056) (lf 9329000506)) (node (node (lf 9731940489) (lf 123159530176596) (lf 9731940489) (lf 9731940489)) (lf 16711688377) (lf 1080995317645164718) (lf 123155503644696)) (node (node (lf 101715094462613) (lf 9150666050922397696102) (lf 101715094462613) (lf 101715094462613)) (lf 12027736550504854511682) (lf 3383707) (lf 123155772080156)) (node (node (lf 12148056197) (lf 7231979435594699227144) (lf 12148056197) (lf 12148056197)) (lf 1531272257522516036) (lf 3375481) (lf 8855473077860397006892))) (node (node (node (lf 13221666949) (lf 704570) (lf 13221666949) (lf 13221666949)) (node (lf 16174817457) (lf 855785095410728998) (lf 16174817457) (lf 16174817457)) (lf 1603338648727339044) (lf 1138794)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 35738356244535) (lf 679987) (lf 1026904286380720152)) (node (node (lf 1286173) (lf 7305577260705321746440) (lf 1286173) (lf 1286173)) (lf 1495239061920104516) (lf 3211559) (lf 9150666010240467468316)) (node (node (lf 11879637157) (lf 7969660049559096819724) (lf 11879637157) (lf 11879637157)) (lf 53332287348821) (lf 810731505138958360) (lf 105565196386356))) (node (node (node (lf 1269899) (lf 125352782102586) (lf 1269899) (lf 1269899)) (node (lf 1098979476296319124) (lf 1071971072872398928) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1108016365720846502) (lf 136348771008632)) (node (node (lf 117110136348821) (lf 16644030584) (lf 117110136348821) (lf 117110136348821)) (lf 12953567416) (lf 8121147495) (lf 7084360458003596869660)) (node (node (lf 6375858207) (lf 7305604282303086018568) (lf 6375858207) (lf 6375858207)) (lf 14027448523) (lf 3260743) (lf 954857684640153644)) (node (node (lf 1400875) (lf 5682272796012252938260) (lf 1400875) (lf 1400875)) (lf 1117015867454554264) (lf 94567328596012) (lf 8412724202890844700724))) (node (node (node (lf 1433745) (lf 8412670166292385923136) (lf 1433745) (lf 1433745)) (lf 9076653868811560468630) (lf 15906676941) (lf 8412526029114077249560)) (node (node (lf 100615985488019) (lf 9150666041026793046100) (lf 100615985488019) (lf 100615985488019)) (lf 55531042086981) (lf 136905708437720) (lf 954848888547131420)) (node (node (lf 11208532131) (lf 8781397851398063046664) (lf 11208532131) (lf 11208532131)) (lf 123709085556881) (lf 3490145) (lf 8855301941074556616748)) (node (node (lf 26941055082509) (lf 101165136347158) (lf 26941055082509) (lf 26941055082509)) (lf 15101304989) (lf 98965375500340) (lf 8486367065097252634678))))) (node (node (node (node (node (lf 1138821) (lf 123157516910646) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 8191210135125922136086) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 69825498701911) (lf 864791193341919286)) (node (node (lf 1695879) (lf 1008911878103760960) (lf 1695879) (lf 1695879)) (lf 106115288719513) (lf 62129856929895) (lf 1116976278525132824)) (node (node (lf 819742003734659206) (lf 125352782102614) (lf 819742003734659206) (lf 819742003734659206)) (lf 117111747289221) (lf 1941725) (lf 1116978477548388380)) (node (node (lf 12013887651) (lf 7305676339897124077576) (lf 12013887651) (lf 12013887651)) (lf 1080978823360118928) (lf 3506533) (lf 123156845821996))) (node (node (node (lf 2483134469) (lf 12885426234) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 118759604551712) (lf 1450033) (lf 1450033)) (lf 7181475939) (lf 12886040640)) (node (node (lf 14027202705) (lf 14228111444) (lf 14027202705) (lf 14027202705)) (lf 532539) (lf 1657386792662138928) (lf 136349643374616)) (node (node (lf 828746454143238280) (lf 5534653800828964536328) (lf 828746454143238280) (lf 828746454143238280)) (lf 12175202411205714526218) (lf 3244303) (lf 136349911810076)) (node (node (lf 125905692565637) (lf 7305793433487435923464) (lf 125905692565637) (lf 125905692565637)) (lf 9003002018649834406084) (lf 3506553) (lf 7084369478396991160372))) (node (node (node (lf 1630343) (lf 16107044922) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 891813892698193962) (lf 3691421747) (lf 3691421747)) (lf 1099008066820260004) (lf 1138814)) (node (node (lf 99516071190675) (lf 131956697071716) (lf 99516071190675) (lf 99516071190675)) (lf 106115691372719) (lf 2023635) (lf 7084324429206577840156)) (node (node (lf 86321998758028) (lf 7010438362724686807048) (lf 86321998758028) (lf 86321998758028)) (lf 130305886822541) (lf 3391797) (lf 8264952087519248678956)) (node (node (lf 12416508041) (lf 909804095509102604) (lf 12416508041) (lf 12416508041)) (lf 66526426882073) (lf 1035911486507892760) (lf 116560312827956))) (node (node (node (lf 42333143965709) (lf 136347898544186) (lf 42333143965709) (lf 42333143965709)) (node (lf 11437512784544503578662) (lf 8781623061066245931070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 62129454243941) (lf 702645111867277336)) (node (node (lf 7822230218758660702340) (lf 116555346788436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 13356277955) (lf 8523800631) (lf 8855247889082935050268)) (node (node (lf 14966579351) (lf 972852292208558088) (lf 14966579351) (lf 14966579351)) (lf 14966972615) (lf 3342667) (lf 94565114003500)) (node (node (lf 90068884478223274941366282) (lf 7969687075554907602964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14966939803) (lf 1026915282100977708) (lf 12214288438)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 972862187813208090) (lf 3288719403) (lf 3288719403)) (lf 123160269275294) (lf 100064887128118)) (node (node (lf 7600842271574581133446) (lf 1116998269160849472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 136901614297241) (lf 69826438324327) (lf 8412580072309605793816)) (node (node (lf 18143619768329) (lf 8855464099248444571744) (lf 18143619768329) (lf 18143619768329)) (lf 954875284410613892) (lf 1720444884563509310) (lf 8412580074508629049372)) (node (node (lf 12148056227) (lf 7010555456314998652936) (lf 12148056227) (lf 12148056227)) (lf 5839167571) (lf 3285391) (lf 131952938975276))) (node (node (node (lf 10000343173) (lf 1026926274868150330) (lf 10000343173) (lf 10000343173)) (node (lf 12953460911) (lf 828755800930730020) (lf 12953460911) (lf 12953460911)) (lf 15369789635) (lf 13691314252)) (node (node (lf 12013707411) (lf 868438) (lf 12013707411) (lf 12013707411)) (lf 532533) (lf 132507124990128) (lf 8486457120597125791768)) (node (node (lf 972878684850651272) (lf 6493884492663606050824) (lf 972878684850651272) (lf 972878684850651272)) (lf 13758980291) (lf 3277079) (lf 1026906483659030556)) (node (node (lf 56628540137507) (lf 8781541966586139164680) (lf 56628540137507) (lf 56628540137507)) (lf 9003002018649834291348) (lf 3416479) (lf 12080070708))) (node (node (node (lf 10268844169) (lf 1080980466318344250) (lf 10268844169) (lf 10268844169)) (node (lf 12148170899) (lf 8781541985277836836906) (lf 12148170899) (lf 12148170899)) (lf 1892455) (lf 126453166194790)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (lf 105565935550622) (lf 1728691) (lf 8412490002516081475612)) (node (node (lf 120956816359564) (lf 7969669054559328321544) (lf 120956816359564) (lf 120956816359564)) (lf 8707854109071898132620) (lf 3522871) (lf 7084369473998944649260)) (node (node (lf 12416589961) (lf 828755799320117260) (lf 12416589961) (lf 12416589961)) (lf 66526963769369) (lf 864776899690758172) (lf 126455917625396))) (node (node (node (lf 6346382602072256233604) (lf 125357211287616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015642841239) (lf 1071971067906293840) (lf 105015642841239) (lf 105015642841239)) (lf 61030076604459) (lf 7084324427007554584600)) (node (node (lf 30238247673875) (lf 9150593983432754987092) (lf 30238247673875) (lf 30238247673875)) (lf 13624729795) (lf 16712130743) (lf 7527091322972686172188)) (node (node (lf 53328528777241) (lf 7010501413119470108680) (lf 53328528777241) (lf 53328528777241)) (lf 62128917192781) (lf 3391829) (lf 105564659515436)) (node (node (lf 1417261) (lf 909808493555613716) (lf 1417261) (lf 1417261)) (lf 122059885199514) (lf 819754097556504628) (lf 1116992771199549494)))) (node (node (node (node (lf 1597579) (lf 8412670160794827784246) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 972878684917268506) (lf 11879702695) (lf 11879702695)) (lf 123710025179345) (lf 1138746)) (node (node (lf 5435957261) (lf 136353133035596) (lf 5435957261) (lf 5435957261)) (lf 12416622745) (lf 132507192058031) (lf 112160387203096)) (node (node (lf 48930482233353) (lf 1080987064327864416) (lf 48930482233353) (lf 48930482233353)) (lf 1630279) (lf 3482023) (lf 864776898818342940)) (node (node (lf 125906229436579) (lf 891813890416492552) (lf 125906229436579) (lf 125906229436579)) (lf 14295916739) (lf 3359091) (lf 8265096202707324796972))) (node (node (node (lf 11074117765) (lf 1116998268757737530) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 828755801064947750) (lf 16174686381) (lf 16174686381)) (lf 1876069) (lf 15033491552)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (lf 434205) (lf 974931) (lf 1008889887871205400)) (node (node (lf 10404224882845061103626) (lf 8190984947447971807240) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 44535388921925) (lf 3244321) (lf 8855464061865049227292)) (node (node (lf 15503646887) (lf 666609712812425228) (lf 15503646887) (lf 15503646887)) (lf 103367511405016791359471638) (lf 3506559) (lf 1035926877187293236))) (node (node (node (lf 352267) (lf 1026943867054456890) (lf 352267) (lf 352267)) (node (lf 1387137825643986964) (lf 1071961177267748926) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 108203214782563847118798918) (lf 136348770959466)) (node (node (lf 117108257235077) (lf 1032298) (lf 117108257235077) (lf 117108257235077)) (lf 1581121) (lf 2007253) (lf 774704906270769180)) (node (node (lf 6375596059) (lf 6493947543058389352456) (lf 6375596059) (lf 6375596059)) (lf 6375989323) (lf 3162439) (lf 864785690750566444)) (node (node (lf 101166211170440) (lf 999900281742016524) (lf 101166211170440) (lf 101166211170440)) (lf 136904298930329) (lf 1116978478555529244) (lf 12080627764))) (node (node (node (lf 1187979) (lf 136352327729216) (lf 1187979) (lf 1187979)) (lf 9076653869361651925142) (lf 16175177957) (lf 7084360455804573614104)) (node (node (lf 10256777044239291965458) (lf 8855473099850629562452) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 15235375299) (lf 206716307161192) (lf 8412535038512355262492)) (node (node (lf 2617548835) (lf 7010510420318724866056) (lf 2617548835) (lf 2617548835)) (lf 132505178595533) (lf 3318163) (lf 8412580083304722071596)) (node (node (lf 3020251173) (lf 693636808134836246) (lf 3020251173) (lf 3020251173)) (lf 1810589) (lf 954862086377865268) (lf 864791189785149494)))) (node (node (node (node (lf 7158066364012550996100) (lf 1026920779055136822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 8781505947684724785178) (lf 12819226795) (lf 12819226795)) (lf 123709958062288) (lf 131950724382778)) (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (lf 16711622809) (lf 131957436039342) (lf 125354526933016)) (node (node (lf 119307280507029) (lf 1117019159881777254) (lf 119307280507029) (lf 119307280507029)) (lf 127007486173379) (lf 3178761) (lf 125354795368476)) (node (node (lf 15369412773) (lf 7305766411889671651336) (lf 15369412773) (lf 15369412773)) (lf 1531272257522515988) (lf 3408249) (lf 1080958476085968940))) (node (node (node (lf 13221798021) (lf 15033172026) (lf 13221798021) (lf 13221798021)) (node (lf 16174686353) (lf 7453376409769309945894) (lf 16174686353) (lf 16174686353)) (lf 1603336999258325028) (lf 16107266160)) (node (node (lf 29139004497941) (lf 136354475212896) (lf 29139004497941) (lf 29139004497941)) (lf 69823350956091) (lf 1666396739890462770) (lf 9150666008041444212760)) (node (node (lf 18143888236565) (lf 7969660047360073564168) (lf 18143888236565) (lf 18143888236565)) (lf 1495239061920055308) (lf 3309863) (lf 6715425585324827770924)) (node (node (lf 12416508069) (lf 7305604284502109274124) (lf 12416508069) (lf 12416508069)) (lf 66526426882133) (lf 83572212318232) (lf 8412580087702768582708))) (node (node (node (lf 1400971) (lf 1080990361923141690) (lf 1400971) (lf 1400971)) (node (lf 9002839869819446395028) (lf 118759604682840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1071983720075411622) (lf 6346382606463792283672)) (node (node (lf 117110136283269) (lf 954875276960628812) (lf 117110136283269) (lf 117110136283269)) (lf 12953567408) (lf 8121147479) (lf 98966515908636)) (node (node (lf 10671579287) (lf 7453178234893030866952) (lf 10671579287) (lf 10671579287)) (lf 14966989007) (lf 3293511) (lf 94563771826220)) (node (node (lf 58827831877675) (lf 828744804740546580) (lf 58827831877675) (lf 58827831877675)) (lf 136354006204568) (lf 864785695783780396) (lf 8486529193584326639668))) (node (node (node (lf 1695889) (lf 8855392024062220468288) (lf 1695889) (lf 1695889)) (lf 106115288719541) (lf 15906676909) (lf 100065759117336)) (node (node (lf 6715326495144419672198) (lf 1080980467258097748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 117111747289283) (lf 136905708437688) (lf 85767678803996)) (node (node (lf 11476967587) (lf 6494019600652427411464) (lf 11476967587) (lf 11476967587)) (lf 132505178579089) (lf 3514795) (lf 864785694911365164)) (node (node (lf 97318390243469) (lf 972859988789952534) (lf 97318390243469) (lf 97318390243469)) (lf 14832804045) (lf 1080962875944468532) (lf 9150449851752004452406))))))
set_option maxRecDepth 524288 in
private def p15487 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2cce0bc81f915892cc603f807d093d2cbe0af80b3020d08061008b2d813e01ca54dc2c515352c1e2018b068aaf0b742ab82e0965715dc0a44b299646101c2b68a7b0a151eee3dd82b50ed9155e2ab8420964f1bf4159882a964b109421e4b23871e0ef41cf4a9f871e0ef42038a9f073d16de1de8407158215d620a85750b6d2c861fe841a963f08d41704b1d81a2097258dc19904b52c66068829704b92c5e06c829304b92c561fc850882770fe41d340eb815a04ea072c0eb00120392589c4890a192c4626584448b1b0e541d345698ad2163218ac47709650c36186800d06292c3e0508072961b13342254b0b8a42160c21d84b907392c260d28260960f01b40a74b058526098a581c23d095d2c060cf826295ff092c12f4afd89b21422557c3bf155d2bee218801e95f308f41704af78b3e13e257ac431085e007a579c3c9073e02f40a74af1872a0fa2577c37b08392bb606e826095d7034c1d44ae9833e096a573c29b05c12b96091814893f7016402b89fa95c70a44131456f8ade163250ec56f09f1281e1af8381011d27ee213847493f3016c0a5415d807201c20aac15502a6281a0aac15513f2056c50e415582b205540ae89fa940f055c0aa8a068a3f0b9418d851f009914be1d981e70a5e03da570c3fd029d2b7e016807095bb057c059813a86a312041a840b9817204ea56dc1650201106620c850895b310042844ad785e60bc42684a958496096a549c4790a11155e10c81690aad16be0b485ae9523028c02840af81c603ac057825a8f4702ac08345b38202006c19045af844a2a4a2d6c367008d168e189847d1521166e173830e8b2f007418844d389a614222cac0cb031e007a2c7c3ff0a11162655f804c8b0b00c4028457f803202d412e81aa868f0bb417584d0840700dc101834700e515f6073827b8802052a139c273099209ea1abc02f00a1079602b81e483cf0d5c3d1413380ae079a02ac055026504de02a8136826b015409a432780b20c9a194c059065115a62d185848aab16bc2b4453b8b3614ea2a4c5550a9115d62bf857c8ae315fc2b845398b2a162225fc5b3097d14462c78574800716b400145038b5a14e225fc597097d000e288800283d3017c0f4450189a6140a039c05b00e5111e26a844684bf136412f426189b20982199c061066506ee02281ba83db017c0f641eb80be07aa1d4c4d7075103fe02180fe820f010c083407180b601c2037c05b00dd04060218100888b1354222444d89aa1132224c4d50891112e26a844a875f135c1d743ab89ae0eaa1d3c4d7074d0eb626b83ac84bb136412e426389b2098a12dc4d904b50c8e26985008277017409d4047808e0c8a1b1c2ef06c529d60228a74823b04744f7c0ab0207010c0814105808604124e3c481040d26ee4e38141027e26ea4e3c9c7028627ba2b3c02d00822a522a9c5530acd2a360198a8c8a530aac37c40518082014203ac52900e9155e053835f011d08c6118808e8a3f155c28f4ad58a661562569c28b04e92b462ac85618b5a15822d5c27103b114b629680748a4701d429185ab0a3e0132567c2a30ead2ace0bd8ab2959b08f416f4ab3956606ca2ccc5af0b3212fa553c03b04b2048c070457784322a9a292c00300ea149428845458aee1512565c21b09452b2610d84ac843b017c10e41e585460792563c21905a12b1602b81e48f730abc15387b88aa316bc2a84ab980b6027c0ff8ab8843b061410e81ec895712ac24f4ac3890a119228cc5190ae10e2e1c584148b43136c27b456f8b461682295c52b00e914862d7856e8097166c290804a95831394203850e954f058416a45b18b6616c45534abf8b36148255ec28505a92aee04582d48b0329ec2c04ab9806e01ba2a0c5ad0a811e76244879c8e77122439d45278a4e01d22adc59b0ab52ade0bd81b28f470b941d9831c8f3f023c00981008f3b1e743cf848f0f452ad6030835d011d14d62c785348a6716b429945578b56155a292c5ad0a4914fe14282e08a27144c29f458b8b5e162a559c53f00ea144c29545938746039a28bc5170b252a5604e80509503136c2868a7d09e9153e0cf8a94859f136c54042cd859e0224166451b8a36153a27fc4d3053a13fa558c2ad0d9d2abe1cf8aad8ae213e428cc5190b4d2a6e54d851d8a3a16c2555c04f02592aa60b78414954f136c28745478b5e151a552c4d91549147628e859d09f10a2627784d3051213fa552c24b04b92a8e3bb82a70ec52a8626984fe953f15e420a44fd89a613f254ec4db09f106060c0801e9537139c287454b8b66152a2bcc56f0b5e15e22a6c0f304d114c628c85308a2b14542a682688ae715b4120c5b30ae508ce1208233011d07a610e81e8871716842d1857a87070e0c03f838a953313542228507074d2a5e1c7839c843f002400d830e82ff017c0bf821f03d12a5626c829104b50c8602383208a5f15740c1c58f0a5d06060c0818309a10d8e023836306412a4e1b5808e95230fec1a7450389da140a282c4d30a092a3e26c819f08992a3602080a500a12a2e0d48197003d2a2627083cf09f12a1e2018508950b13dc21e8a838b3e160e2d78582950313dc53fc50d14fb167453dc5b30b61240626f83c709f123b653d88ed077e240253dc3c3079223a253cc4e109f129de1cb8399003d29d60c2821d037529ce40283c3100d) (q (ReplayFast.packedGroup 6 0xc82554c407155122261578888978b0b04560443589e210d42684bc3875a034c1f04b3d856a1dba3a0ca8309e906462188191088d1b7659e8b60873b0e742c346c18d820abc15b86dc8d831d04360489385fa224a57bc2470b322bda564c2fd16150d9656483648e231c442c3450b880e142a57dc44d088e0c2457d4ac9959212ca565cacb09652ee621684f117712f061588742977f0dec2564231847e08c236ec2b50d8d1b0636082b10db92ef61df86cc977710a424784708a7714ec0c6474185660ae43a04bb9836e1182388c57107410d76157871086670d741994bb7846e12ca5dac2fd152d0d961b284a29767066c10346df855a1b7a5d8c46d0fa52ebe2368724975b2e9c54d4bab89b628725d4c28504e52e9e15782a9104d2e960b082d0974701b41e487c109f52e861e488b695e708dc106450d89ce0b0428647c18806167c2908af28dc71b8c15987c08e2b0f2445d44bd897a0e7a2b4c7150ad12e7e2cf84fa972710b45ce46e597261b925cec4ed08b51c5615b82af0e29233e244848f119d2446244848f122123de244848f11ed2e561e58b9497370f0c44d4b99856e1baa062c38f01892ab655683a08f471e8c0964aaf8b6213e247cc23504191b9e47c88d4818b031437347c589122a02373c4df155d15a637382b30f89069e18481a70895138e24584e2887b15a421e47ad8b3e13d237cc6f90f591f0e15986e08dcb1b9415987c2972f0f241de88b2972b0ef434d46f9855e0adc15486f897270abc15b871297230adc2e847ad8f5a1b6e15982a70db52e3e1e487d48f5b1b7415687ac95371ef415387ae86e7026c1b949cb89ce2a6a0b3c167020d16560ce85948aff02ac2bf45f7939617da594c4e5165114be0ad852e8b4702941ab415787f6168a09bc157026d2d262348b48876b0e3c1da41e5842607925c1c46716492c061488b00946703445194b2786660e5417483ac90ab215428c890094b708d416f485581862d32254c4a9044e0b8227fc4ed09fd1e8e08287a3025d1c2e59382a7055a1c2a386c2a7055a1c32398c731055a2152507ca5b14c611bc525418985fa2cea09fc13f0312283a5a3c3f9075113a627484df09ca247a469c8f911a6121c46b48f98916122446648e18d4e11ac35048d191f20bf447048c988ce11b446848c391922d1c4614adf813a2b7a4e0c39507d507a621a801e830b06140f4449b87fa2e0a0bec17d0375126624c808d093523be01c806e8a6f0f041e283c711dd14ae1ff83ac8a3b14742854145958a1514295413f828a04fc4e0404b809614da549c3fb15252e3622284cb075903a6007800501d20f4c0704b8b88ee10b42224b8989160b042714b8789be13e255bc211156d2e162d885a0970711ec2844a0d8596267a4e2c51909e926fe216844688c71364543445f88c6131422f4143937e28340a189c4937f051409f89be97030fcc2844b7f851a2dca5bec47708891096212843a96f70fd457e40f185521852077c0f101de14925bcc0c3074125164cc811112892dde085894496eb2dd4087811513bd2dd64f5810d13f92dce2778aa096e30014008847d090206aa5b7c6370b8205cc312458f88f2163a5b6c3f70a111cce21684608b13030c591456b8e5e0f0c399437386e616242b540f782a602a407b4b6b850a0b723cfc0430f3d2da626e84f496cf0e5c1884b61884e10ea5adc3fd083928ce1418aa4939f136c27a40358a0e052c0a4803500e5272612780cf04c1186602d805f08fe069410545ff80b6017c11a85fd833208122fcc19904c50eae17d83aa8be308f40a382e08b47018402d8017000e168c1a545ef81822d322f2c1fd139d17660a3808301020b5416e45bf89da2a822b9c0850102018402e84c7081e0fba1cec5710739152623b8508841303cc2f24147853a15cc519814704120a4415485d8841308d42a4805b00be0824102847f0b7e0a442e6c2a90bfd16fe0c582910b9a16fc2cf8583055217f45ad85f88b9b13842f745bf89ee16a6236863884b3066c10241479466177414e85730c0a051c12c85cc8a93016c02f823916b9096614889c8828f2d445b086190316051c05e82590be2091c12b85490b522a2414d85be828f016c02e814696c7141c1044a3385560a4415a85f093a70b1416749cb83f207c44e945f7939607d451945d3884e10f22e2c4cd04c11536030805d07e62d8a05fc54d017e16f406285c4817f030405f85f68a9b16e42e580c30ba513ae275854c969b0e3c1e0839e8ae72d3431043b589d603cc1e080c1076a15cc1cf4b65855617aa2bec05b0026001c02e857d028d2d361488b4c96c70e541f64b6180b6017c02e820b16bf141c0a54b5d88f6082228fc3550a3d2d6e213846d08792d660cc820a96af13845ab45158a2a16d228dc51b04d12d5e13484f90a37146c2d44b5583960b825a9c389069d17be15485ee96a3016c02e83fd02952d3e153862a969b0aa43014ad18026020408349c9856e17c20c4c1431391061e0c3818909a114ae02b820f0a550ca61aa82e5063a2b441944b4b8526035413144e389c614325a4c46d119d1e6644482b10f312d1e2358469118d16c62d8859c968b109c5424b4390ee0ac43c84b4185621e2259fc46d08822cf654184f69677109c21f4b3994ea07522b7c56f08e52cde2538b358a2e1692073c03b01cd) (ReplayFast.packedGroup 6 0x2c3a4dec36b044902c623e844c815b02b405883ea937310041d6494585022a52446ca5308aa28f23fec88d10620b143fe4221844207b249cc3ff075d221e1e884fc8e6b1cd451f845114811cd622a845314d51ade35b89b88e2f26f44f3814113e11ade4f6814113c90896112849e822f251408b810f14051a5626b8b148097008c025431b85ca0d5418d408b80f6022c1c3466993ba043c49c415f81460b82059c0b302bd0416082810300f60024028416f8cd2221c34a816f0e2d19a6334873502da1ada334c17302e219a2618c477160530be2b381d0985b03641314c2b8532067c614cbe304b50bb614b82ec8f570f0c3d54c279492007c063825c85db11dc0cf8191151e111c12f82ed007a031c00f4c2581ba2a92611c1b705a9308653b83a697070b2416d4581833e2f22271c4e30b022e0a60fc28705b509fe13f8aa4979309fc54a42cf89120b3c16f82271791253e01f894e80b30b941aa805902a614b42a9832693830fcc4e04c1b8086010460d4c1d89e60f8228ac4e50a2a2b020d8c1b108b12bae2008aea81e303c42f94c1b81a6049a60cc29b0259305e12284be847311ec11c84ae98132424266827c97d7061c0f64bcd80da30225cdc4771735069e24081a68b1b0abc36d419588fe06521a6c3f30b190a3e277828f17990d2e1a68507069500c60188180979b0f5c191430f807a0c3a5bbc24f04b92bce0c58440959711dc22349d187a62d1a447cacb09591c5638a88a08b6316c44e740898112022c24f438589aa11dc1c2819f181e111c1488297099a1a345f38261017a03744e8840313f2223c5674a9f83362bca1c2ca9f07092dbe07c827893f301744fc4abd88ee0c245cd4a9f88061522522c42d148713c40db8bc6813b02740394a35885e0c0c2224a31889a111c217830e84ef13342628276945f10045e6459b8102103a1c2c38508ee135434641a188ee26fc21681b7121206842cd490989e211821c2c477175a08f41c2807d00f60b8455e82de906f0c2c41b488f8c8a18cc5b78637153e18d20cac431032a111a412c825111d13a627489088fff06a43ff486990d20efc435493b96ea258c5bb893a93ab0c0c1cb83ac93a32fac21784468bcb290c2f28a2e929f01844a749cd939a29144ea81f9146927364e681f103fa27424e6c9cd03ea28c2608c2c1057e1d325f5c447089a13345f3830e93ff131c5e349e180f62faa167c2bb059d057e0af810092cf057c05980fe929f0ba400f4761856a0aa43b0474b85560aa43a5493f929e27c449f810f13c1253e4b3894f022a27fa4b3c10b021a259a433c27915b609d23d2cc110f49209643382bd1049201e4018807079220421c2c4b3070a12ba28dc4db0a362a723ffca8b1492305a268c4f1142e13423f7c7ef0ffd305e065825c982b0afc3f34823857a077c411416782ce049a5e9cbd517a5304e05b84d085a301f403d82d09823248c0ef8866981f111c266825a959f111c266842f0862098453fc0cb003d2926126824f003d20de1818836942f094453f42d9942e0b645248acf14a901fe03e807f09450e161b0838494ff094c00f4a5d89b629fa28ec4db0a3920de06e8c0c882729742098a2a8fff20dc16287fe981b2724130824d003d294646e8a51114d2fbe068826294a30f2446042d994aa294416c8a26972b2e545f747ef85820afc3f744d387fa134a605c401029d30262018350980f0fdc1f44c0585a209ca484c4dd121121ee0cd820a8d1b0ff4284468b8d160efc34583cd0d191a2e43d83c70d150f0645286a7078222ca473c2b50fa51ac635883cd0d4519d647383bf079a19d2473c795078e19ca358c8e7078e1ac2457c8a1077e22ba601cb2f02513006236878e88eb0774192847497ff109c2384bfd83b216140e94bfb85222be25fcc0f314052eae388825a9743122459b89ce80c702f4031437d852a0b720f9c467090e07ca1bac37d06ea023a591c40107512bde5d083c311c5018e031814e846708cc17041e9886607a2557c2ff07592a0e26d8aae8f572b045d585b48e23063c0ce801e8b230a6c57c418985fa1c440c44473855e1eaa107c0bd164507ce0f985910b06162c2e981f708e505161078144922f138457b491389ea2a0c2e9443d8b0614842e9843d073d244624185088aeb244448989168a1f15d42874bf78b02174a253c28f1541105606e825c879705cc1e58414887b02f40fdc18b04c107ce21384a703e607ec21e8472887f0bec21f4bf5855e1f8a239c42708e52fce3e682af10dd2f065e08b3d0f792f061578bc097e302f41d04347868e0c425f7c89b078a1a625f6c8a907821a7253fca7f09f12fae045838497d3067c2244b35966a273a5f3c0db035209825f2c3db0a092f8e2648aa0845308a42534913890e244a5f0c42d08912f7e23b89be97bb11dc2264bdb853604ba5cdc1a108992e5e180844a971f0f241e6869c8adf15bc27b4b538f962e3c3e348eb80b6018403b808516a51ad65ed8b971736229229bcbdb172e2f5435a853711d52f6e44e88bf077e22a25ecc3c30f912f5e214848708e51cfe158873e8cf70f3c1e1867a97ab0f3c1e1869a97a71a741e388a8829b017402d814c97a3138426f87f6978710045e183a68a9313542a44bcf837e2a825e6c0d3029d2f2e27881b7085a11725e4cb370b412f1e230845d06d2))) (q (q (ReplayFast.packedGroup 6 0x261c22884a3131901d6041807700b6017c03a824280d328dc22a8a4680ab009c5dc8000804f0004042808300aa009c03481cb038a2f7c05440698bb201a2054c49f08bd01a6216808301020b2c4f6808300ee090c5ef81c901ea184431582090cb9019e4c3845512e9009e092800100aa01a404280830946019c0138afa812b11fc02d805f10f501a602d805f00d201d623f887a80d3072c0e7808300ee17641218477088e1314550808301020b2c00a81bb0c2218ac3108653057a223202ac12500a901960a186b680b3016c02f811100b224ac0f8892e80b307d40fc896c80ab0004030805b00a6017c02e85d901de019430886570c562b443108135057a25644c189311342263c4a381e103c602541aa82e502a602a402c80750a4a14d4034805480cb000407785d90106005409b80f5037618a4309813508aa01944bb4137800203bc042808301ea128c033813708ee12ba033c083010a128c00a81bb00ce192a09bc083010a128c32886550c1a193c24482c1134903d60428083172603d423b849e804f009c033864e826b017c02e898702f62572033c45500cd03d621684ed08c22f3c4df40ef81de04d415381350c0a020c00a80f51542188c27682c10376223430d40f580ee001c07a41358bb2184c2ec80f70556177a077c5d901dd03de02d805f04b1000607b8000824b020c040812481ef03dc32141258bb20b2a077c0ef0c55042e030805d098e04942b940f7810a0204030805d01ee131c085840f024b0fc41f6410b81ee0184263805d07dd03de55080f700ee001c092805081ef01dc003832301eb0a7c02840ef854e188204bc1c10bc900060008b7f0c85019602f805d12ea0a8c4a94001800201940854067810600540dd80850102017c02e897512a6019c25082d512ee17c415186130c0a0b043114067810600540dd806112f6017c033897d08a2193a049c2af0bf5019604180150376020416a80270c1e193c32c861d08aa0b144bb402795a2020c00a81bb010a017c251802700ca019c22a860d0caa0b1430d406792ea11bc4be4065930611bc4d24027810600540dd8061134225344bd873504ca1832000c00101060204030805d00ca009c1f74065800203bc041808100c201741f883ed004f131c2658c2308c10006085806100b6014c00b800700be0174013814715a20ca4049815500ce2504493894312a225341ac82e500020c9c19a833906222522000c213054615942b185530a8a14d42968137026a019400081e48127051c5688329010a02042a686170126103c02f80611312016c49684ed002e001c27e8313082e03d44c240938a9a13b4030805b002e001c02e82a31252257c07784fd0626105c07a895a80cf051c2df8ad106520564227806100b6014c02f8067136224dc4c583550426025c2ad8527012625a204bc061063626c2033c159089e018400b800700be01741ac83b300ce257c4c482a30426025c18e82e313521534189409780c2017c4c4805b126a0d6402985590ab615042938b33012a25cc0e4899280cf113c02d805d03ce1564299809700ce24a415180a9026d025e0f3855d0a22060c1d9835902b2017c02e8955015203dc0f782c50811019e22781e70ab60d640ac80850106014c02e821300ce149c04a809712ae25840e184ab08bd0ca6227806100b6014c02f805d126226844ac89830652251c03389a2865301844d0805b126213b400b800701de221c27e8313082e267407ac34b067218c2077c0850b35019e0a980a905ca0d541d9852f03ce0ca42ac855d0a6615840c1813700aa0c9c07a81e103c6019c03480ee86a3208c2f6418d80be26020a3c4ed051a07f2013c0850106020403b8351004e13c40db828b121213343cf827c804f0d4432e844f021618440a3862b0582009c1578602804f01844d082e506aa017c4c1805b1262184412a829715a217244a380f3063a15642af85030a262adc4bb81bf038625bc2fb802702f206321a8c65d06a213c40fe43518c2208242ec862a84130b044ca41fd836e11842668274828f0a140a341ef80be01744aa89431316079c56a8136822324b44b581fd12fd042e08581110c8505ee151899e822313b4550805f130e016c27f829f05320a340bd81c3037e04444c8820512e207c42dd417b889e01744ae805f130e020c0408007002a25e40bd8ab70a7a15041a88971035607bc104435180be261c0bd805d12ba016c4998083010207e4104c1e5141904460408013051a0a7c07f894b00be261c02d81c3037e2644102897103e208242ed410b8102004c2e38643132e0d4414f8299051a03fc4a585c312ca004c003810b022224f42c989ac86a3016c49980611356001c02f8015134e0ce43188639087225c414c81c903562d8c1a8499795420214041801509de128c0dd864b935e114c4bc45c78ca602040098b7f0c1a265c14f85c701fe252c079864a95f7017c4c38061135626bc23786571726193a25cc47d15f510fe1c684b9087e26e256cc47d088929ae0cc8bee8e831d045b0432d865a102c1f44a538332081a520c2fd16c105761a1815c947f13c413e4a3d97ee2c4a2b7c429090e11ac2b74a0389ae2b624f8c23b05c1165e58587ac8017002c2cb49ed833611fc22349e787fe0c141d345238046148a4f2c4d7170102762008c20805b00b404e49dd806e) (ReplayFast.packedGroup 6 0xb0616083c90f0d11961b18464878b0ab415c875c84f709ec383834f85561b521a4c0a707110cd65e988bf078a1a9a160c2c10f2d0ca619a8328813f0fec1bd84b3069e027c1a44503899e0e5c1cc871115d913f65e988b289df1324266845c86930d3c477834889db024c42544e9833608dc050cbdd062a028410644e597621f52088c7dd0dc205c43df410f821e0442261c82f05661c02257c4c90986133c5f544ab975e1cda083c46d10820ab438f40b5816a041a110c4cd0992133c0c3821d04421172253c2c51581128e27084db1039128626b858e86430d8c190836702b9032606480d7003d127e14d8aaa893b1394285439b89960e6a245c48116f50d5e0908356886b0ffc557432d87e20cb21f9c29714d50f061438b8284a313cc128415d87e62bc2050c0a102b900c6020803087370e6c4ff4327801215fa128c4db09d1060619383c081ef094421a40e781ee0762070c03b0301027601d801f01c2039c0d58303013907ee0fd844088df0bf41e4859688b70e3c3e04439857a10e222ac2bf0b6d0466079811888a703cc504445181e611421c5c38b170d114616282490a2910e612484ea882f0ff42ab440987a62baa1f7cb3709ed0ef61fe8420874b0bec5f8439f836e2ea21acc3c717f106860d08b8a86ab0fec577435187f60dec210433988fe08d45d94335866a24742478920866b1224245891a8653247c49284871245004e0098994864f0c9c1e383cd11350c9e34c83bf0d350c765ca8bed11390c6e145828101c90c461548742860f088c0dd42e5855a1b22171c29505b3096c264832285a70f4428242cb805a049a160c2c10f050b0e124859885830ef43c2415382a61172151c3c3170d0a7e15f8ac0851b237446083c311690a0e14186c7054e1b12141c2b10a5109ee15c82ad0ed5099656b832084b30a4c12d4243857a0b1443c4023852e0fe406c83a9099e0e5c1cc8022842711ec4f2421195ea06940c64209834a30320fccbe304b907d639482ad109506fe0d28507037e2c34130416f82de289a0f8c1210b4500d623d803483df0a5c5f741e786de12920f2c3971485078e524826083c3171422441df860e14aa06ac24b0506035412f411989f6046429885a6839302f458441c38332251208bc4810419015e108805681eb045c07a41bf86060c2c1d28c0c831b11fc2254039862200e40a74183858a092407983c70a3505f61df8bb482f7132426380dd1372098417d8af282db0aac3d9415982d2103a0aac1a301be09820a9c4cd098a09d20a3c47f033626fa0a1c8c31692232446c413f870e0fec1c4410782ca041a04dc0b51825013604d804c80af015c559403588f200d209bc25b154a00ec071413588f608dc529412590fa0afc42641138ffa218415e88208223207c44582bd10b9043e08787fb058a20ba087c2c1057e1faa086c7fd05820afc3f640ff81fe1d3c3ab82c50efd03fe6088755057a1db207bc17d03b503d65138963022627f2077c7ef104902fe153875c81530abc59e4097939a0b6204ac8d11231024e1608c1481230acc15386fa810713bc2534081855e1f3a03ac2b105661b22032c871054e210a011c71104bd000601185e3056a0194000862717f617d2034c23d03b5019601182a70562177202fc0dd00bd008e011800180ca0002033c1b703b1019604a85e30556185a02fc4010299000600085a90c7d01761c783bf073d016e1408aa480b3016c02f8b5880ab04fc38b401780b6017413d40158cea0ac434540018002021400b8320800f1204543400180022dfc003400180aa00040418081002a06ec2ec82cb00b21884309861b0532188c034888c80b300042ec82a70c560a6403240558002001c029c2990b7d012626484cd08b5001e0008621000e17fc5a7400796ca1882000c001000e180c1548620804708dc02d805f16b9004e512810f1401001e0118b7f00a60a7c2be8081002603fc003805d01c2170c0248055021a04544fb40558cd2278a029cb7f00460164041808100ba0b4c02986130c5a181c1628a1480a716fc02c808301022dfc16980230092021402f801500ba06ec0ec809300a608dc251805500ce01a41a8862280d30afc160860480cf286c22a8a1080a72dfc02c8049010600540dd81d7012602041698023010a128402985cd0c3d014e23380530c4619340cd82ab0bd9014e030805b00a6017c02e848b1426287c51089c31446084c16183550122148a011c023053e01960858aa0804715f4011405985121762011c0230a9a02fa011c00700260384030805b00ba019c03289bb00460adc2de402380b2189c041805b002a05b44db89eb0122008c146851f089e11540dd89e880cf001c00980e10b72172c02c82af0b9d0166040801305120a7407f8b74804f11f44754001804e2dfc00040558152114c2288a388003000403a80f700aa009c02f86570ca617ac02c862103be019c0778477096601a414581cd151a113202cc00100ea03dc2f586570c42077c04b8059037e063204bc05b00be071c04b40ef80aa194c32b80850106017c24e865b090e02a60548a4e80eb015401380850106017c03a8289047a08d432b86530c42127432d85eb03be121c4c68a4f038a02a622a8a3a80eb0154013800100be2dfc32b865300ea08dc2f5862103be02a40e281cf00d102a6042808300be)) (q (ReplayFast.packedGroup 6 0xb143e288a0800f136c15584d90b2a04f4276878f000e2252276c2c5139e167c58582ab09b21f1444980070f1904f609e852b09d9182e4638809058a1f1446246079196236c45387930536122c44c46039076080c42588470c06181616788448c07212c04987c5108915962ad81070ac9180624487228beb17d43f345ff90060f3433f441796a2105a2acc3bb100e182420bc417164114562ac8b8489fb2c4c42244ed9006203c14d8800857b145438c42438ab613f407a409381261fc40498243104d024e27682bd0126204a0c3c18703d517ee2bf88488bef0ad43c545f5855a1bb2188c3110ac517ce155879080470f4c01145ed90220f1c402455d8abe157229ac55f0df500c606c803083470bec59f4193875a14d41cc83970346064c00f45978122165c413403988020ea41d78397007117ae0ec88408bd31f5433c83c70f91179e20080dd0a9a147c5a3803f16cd158e2b18758896b12d442445e597b21f2a019c1d703a600cc54845e392ce05222adc55b1091178606e805a83cb132c0f243458afa2122045c16101162d6c1a28b5e8bbf100420480d307a6106c1f281488b131f3415b871e8a331624151c5190545145639383bf0e350016002851481c300140704503800a140a064c0050191105e0028416813b001404e4231800a08c2011c005004508260028208837f00140df41e3800a078a108c005042107a600281e88bbb001455a45db800a253a268c00509a1175e0028af485db001417645d5800a309a2e8c005159d173e00287fe8b9b001452445cb800a20da1bac00506e917260028a168467001411944b9800a12e22e3c005140d16be00285ae8b8b0014545408f800a023a00fc005003d170e0028a768b830acc38e45bd8e8603143c245bb85661c622dcc2b30e4516de03a870905721dba2d4c87705661c9a2cdc3d503b1165e15382ad0e1105f63c8878102fa1e12045c08b16b512d61538876853711b414d446f81a22c1a1cec2fd08de12d425b839d0875165656487ac8abb157437d45938b2214da2c7c5910d0115fe15687268afb0aa43ea4573855e1f322b2c2ad0e490c4615583108ac70ad43d74561848a096a2afc2a90dbd157615b87ae8ab7210423688468a8b062c0f7452b8ea2001c3764529890201b410544fd854e13f2293c80f08da204227ec87508da21da230c791066b08d414882e085372b245cf4203877e20f20ecc2a90f9906ae42382ab0f1d046608c82ab054e1dba08cc7590562209a07ac09b108103c641d82ab0f05026e153886e810f00145d54079866a13f2022c83d077e20ea021c00501b629fa020c09b02010016230800501e20a542958040800b158c03c800509ae1004284804301e20374252820304c5010e2b08460808317841558614800b00142e086410abe0014021804107be03d2008c3c70231001604381d908c208d42f4829b008a01040eb8005033e0ad43004005810e076423082350bd20a6c022804103ae001400881ab0a4e1592043c461010e14a414985448a5314a40ec8461008a01040028011046a0a6c0d581d68a5303c4230804500820a4c29442cb834a11fc607408788c2021c14985270ac503a614982dc810f0eec23080870ae60b2c2ae80e916b60b7420282bb0ab50b2e2b982cb07b1021e0ec8461010e01e40228041000a00442b9857d047a08d40eb838703562dc426a84188afb11840ec8087047a0d222b9c29b08c107660ec80f08adf0fec57e41d988c20114020829103b1159615c85d68ac7174415686148ac30a44078455f88c218cc14d82910b8217cc42a86348abb010c02081268ab72a0c3224559880a2c822abc38f058514d629a82608aa7037457684cf1371153606e8aed099e0ea22a0c54104c1149e02180410a4d14ae2308045008208d42954545808601040964541899e2d1a114c48704510fbe23583ee8a6b133c1d6453388fe280a1c5c173071514be06e851e87df137424383ee822f01b408b452b83320742294c19f03ad149e0688126894b03744dc84cf04b911f61f8841c88c31894153861487ab11ec57e434f890e1292190c3c715390b2e60d8b910be500c614d84d7162e2c1423e85270a522a942fc84cf09921334127818b07760f4c1ea82cb0e2200c41908c1b0c6e0d3c02284610a5614d411e81d88a57150427a80450a5e14cc561852a8a83137c270860a8a57167c2d285830a2e11040f382fb0a5618ba29ac2ad0ba914ce297853316d213d426f86488a67167c2c18b250c7514be15585e688c30764230823d028514b626f84e10ea60ae437942cb853617e458b84cf086a0b2c172847c8a5303641498aa50bb1149e06c82930a4e2c12172c2ab05c9149e17081cb025d0d3e156834e88fb036414985f9162e133c23e89b90a4b1bec15c875888fb0a4c06c85f908f9148e3b182b90e0111f606c8b05007e0a4c55285d9162e093c23e85230c2a007a291c0d9162e133c21a875905960ae437d42cb81b20a4c55284010292053c59782ca88fb093458b43ff88fa0c141ff8b8c8a3f10041d74337890e0cdc252400f8036003c02d85951289061610681848a3711f44df41419452275c0a08a188947137c251451594ee0eb216dc29305b5144e26e856e8a230abc3e94471879e0e2a101c203029d02e60b080b8866f0cdc238450d94f229f4286450b8f22) (ReplayFast.packedGroup 6 0x1eac24e840705761214277845f062e28fc07683b883b30a1457c413784f20c9c09b417984ea09e41688165158e2ff207dc28b036e13c40008ad303fa09cc277836901f6125c047804f8462013c03340d5851606dc27881670002035204dc4f30286026c27982ad0ab5035626c824b01aa07a40bc40d783ca274409d80d703d2290c17389088137026c23684f303b212ac00784e483b313cc154855a83470abc43a4131880e0e2a083c0cf003d026e0838859013604c2083c09b020d05ee278838d0996133c484827d062e03b41db416784a62dba04dc4f3028606dc04d800102f60a1416e82e1058e0b2411d8167011d05ee0078bf282cf0ff41cd840b07d20cb45ad83310665026e04d817b121e11ac486800f0fba0aa442b415b855e1f7204dc09b02b605ec02d80dd11e602f451986bb03462412007c4f11466092c000800f050206dc433415b8136056c3f0409b82f6059c519846b0002016c00780bd01ba026c478890308d61ae40d1c2a31699026e140824b09e206dc13a82790136064e164810082cf13cc0ec855a82a713c43d58167090a0aec0a9417d82fa20ba04dc4f3013505f6155877682f705ec38f409b8136156a0bdc107055a21620bcc90915ae290a06ac19d01a9059e20383c30a39056e154885882630ab439b40f58fe2033615787a880af015c3f8409d91ce1e3a031c721056e1f3a02bc2b30dd9001e01a8007109201145fd857c808b00d425a4039849e059a01ac045006a0ab401c4045801600d437d82ab0d920cd42af4039856e1ebc15c83350eb100d62cb800b81ea001c0058035008a0eec1468a7300ae2f5406984a10071015e41f817d00620272022c06302f20114066817b00ae084c1884057858a2a742ce82490a96136c13389cb14ba0d6c5ab815b080a167c2aa8551080203741ca8213055627040ae84a1075a1e343c08131064a0bec24782a5067a0dc402b417b84922a742ce854b09b60b1413381ad14ba12142cf85831176109c24782c3117205ec0bec2a90f9505ee06e843f031613bc576404580c6210402282130ac501162008845153a167c2c180dd072a0eb417d8045167505e63f3821305561d42031c84b1196204c46b84e1084e13e42cf85830586068c06e8045087d00d6005800701ea164c00380f5001605e40fa80350b22018a066c3f70556166c3c4406385360fdc54e859d14f6167c031809d094e080a04ec69d030622a2031c52107aa2bf423c82ab02fa1e0a01ac00701ea002c0fa8acd057605ea005c0f5000e17c41fe80630bbe05e40fa819303f60eec590842106f60e042f38039019a168c11e82df02d216bc2e38b030472088c01a81d507ca027400583a683f72a742ce854b09c20ff42ef8a83080a2d6c1aa837903f60924134829b17f6090c351869b0cf2109c1d889168487060c101c2a90f9107ee340883d09d6091c3d7815d01ba2c9a031c0f5000e05e40fa80630b2206044e5840507be2c82031c841032620ec03183cd0b1d018e1fe8a9d1506167c20285550a422d6c1aa836d10720bf419f8063074107d64258bfb03470aa43eb417981ea001c0bc87e683270aec566417985522fec3d4416787fa2b8424d8a9313ba00b40b3841c81eb024c07a819302f20a9c43687ab10d505e60bc80068327001c04980f502f205ee41f87ab107905e65d683fd07aa046207ac84b054e21e2010c47908c5001e01088490afe001c0108849054e0aac15488770f2203d43ea41338a060ea207ac0dd0345008601081f5040603d415687250e3e2ebc30089d281eb00840fa855b0b2e181442340218406001c010831101ea0aa43eb87cd0fa60b142728133077614540bc87cb01a619ea099c2c5048503d60108311175a080c423884b0ab604cc07a4179807201b460541338576296a07ac5a10b3a29ec27084fc8043001c200820309c203740c980f502f60a9c15580210776153428f80391816062c17d806d167e1e3a010c0dd004221d40d1878e80430b14124805f01ba095423689cf150216c43e2859f091a10142c18551072a27040ae89b902620ba417d82a5088207ec0bc81330b9a150c010853a83470a442fc417b800e080c0c980f501ba1384423855b03460eec4e7859f0b060e540bd89b905f61094220843b1086062c21184bb04c60af41488092857b273c2ce854b09c22a042d88267090a10140d6846502b9068e06e84010a9a147c0c581a281eb210407a803105371a7c0c188aa8327001c02f80dd0802080c270884b1196236c15382ab10f21e4c0c982fb008a2cfa101c0070fce17d415382ab05521fc43a887a9006219fc2f68609080203740c982fb1026202429389cf0b3e160c220804583162b8a003c007068a001c022855f05521f5c3e687d30f521394162820304871f143e84203877614545a94045800e0c44420883b108e1f9c3d7884b0ab6139c15b85a10df6167c101858b0b2a2c2c41c82fb179a0c94422848917fd001e00385fb000e159400381f50bea01141568725057a0b143e28722808b210441d88470df6011414d82b91072122c3ac4007800e04f642482a70556118443b4007800e156c12182ab066a30043c440078c060a9c1558007077604f443484ed058a145429b83f30a1513b62ac82930bfd04f61dd88a710f229441e6841705261aa2003c2ab0c0e182c00388031146)))) (q (q (q (ReplayFast.packedGroup 6 0x24154885e80cb10245e1405b80820024007800109e210b40db8bcb028e07943998b310112290c1b4808f146a0c0c10d8507075a2a641ab8067050a02a2020c00f00aa01c4020806500b6003a038c00f001201c4020c04100ff0aa42358255001e210c02dc14706210106004800f00f6010403f83cd056a0aa402d885e80ff0024020807b11fe23ec47b88e9078e297415d8b6b10fe0afc427404180f60424004800f09aa13c421681b71796051c399808906d20104112839f015101ee15a82af00121a943c7887505162c7a032c46b001e1f3c2c0806480e301543e9405b89ba13e42cf852101862de402d82fb0316113423f876880df1d2415587b680b713e42cf85210a8e12f412b4033800211240f0842f086203b200fc42d09e200045f0830b0606026a004c00f08ee00cc5db800f00de11dc00f83f9001200cc1c2837b070201c454f404f81da0822019c06f001e007c23b805b095a00cc1fc836b083900ce23b888f08ee28d4522400980120c2c027803280b7003c23b801f070a0dec02d404f946a1354000844509961314027406f801e0e1423b84e9001e11dc00f838500de027c02dc05b03b21b02037c4f1171610b40db81a106022f1a02ac19f1289007e0078477003e015402dc19100020a04125819f151e111c12f842f01da0c3a02ac00f070a007c37c847700020a1411e8c31096627841b082328067000422684470616175a00fc05b001e0e1423b80a501622f4c0708191157a007c01982810636031403d893f016603f405b805509660ddc20780d680ab08fc11b806f00aa14d203dc477039a01440e381cf089a01fc06a403380b6003c23b8191157a007c1c280a5016203840ec8bd300f602ac019819f018a04042c281cb06fe01fc2584033801e11dc0c88abd003e02ac05980e1089a00cc07c8271018a08740808567038a081404b407b801e11dc1c280a5016203840ec80bb033e0394062893b0b0a070403e807b1809031633286790d36031434c401f8002007a05dc00f08ee303c0078477088e09dc22680a5006606d426684cb01920e1405880e103b203945d280ba820326644f98115144d03e606480ab15fd03861828b1113cd007e00f85d706022df2064c001089a0c0425c40b1983a029600780e1033613cc23b80c907b202c4184830100020e142e482ed0d8211dc11e8c31096602940bc40e1801e02c41848301000211dc0c8801f01f20a2c2e482ed09e603241ec8447098a059c09681c508ee03241c2831509e61ad41ec8343030a08144e686c90b7a1e0a058c4f3001e11dc06483d9000202c422284c517360a2c2eb816701f2070409640d787ea2b741f540c9800228d418283ff088a10c4064405b801e11dc00084f117162f7c216803f01ae003c02d81a081af28d404dcbc70372040202dc00f171610b41808a42801f003c0bd81f50bc217aa007c16f001e21bc02d81c31681016e0b78bf2801f026c070816f001e13cc2348871113e22b41df80d7055e1f3c140824b1466016c12d83df017a062c4668351031222420adc2af10e1035e1598720813f035c23c837b06ca027a088c779055620c2070c16f02f6044444280e103ea17840ad411181c205ec0b7811111160acc39c85e117e90446070817b022207ec0fa85e1055e1f6c33e840702e611c20fac1fb02f60abc3e181c302fb0acc15886ce82630ab4387411183f605ec08881fb02f604c40b8c2b30ad504c60fd81f509ba05ec455840710821c7c15f817081c305ec45b817b02de038409886bd111623d4157890712021f8c2cf805b0a42083a098c0e102f62bdc0be82030d5a04c4471420382f607d457b80e102fa13741018407143a15ec2da83cb053e1a0a101c2a710a105f60b7868f10fa220428c87bf038605f2092c2ab105d0446519857281c305ec57b81fb01c20a9c42e40e182de05ec0fa81fb055e137407081250fb2238c519840702e21cb2070c17b01c228cc3e640e182f605bc08881c301c104463da87db022211520feca330b6d07ee0bd816f10dd07d60bd800f02de22243ef81c30f3107a615382b10ec905c60b8850e82f7003c234816f00c9029616383c1050e00041b0808f093e02942d54179847a307a0b7c1d90135054e172884108d21c84156884281f703ec13c410785661bfa080c4d70b86134207dc24b04da0404055825c81db037c08340e185660a0a06bc479177d03562588a8d03a9013e07083ac801f026c27981d901ae013c07d87bd0bd2026c0ec80d7009e03ec3eb80ed001e06dc278815308ba117c06a84cb06c60de4256850707d1054e2428a5d057e1eba07dc1b709e2054a06bc09b03b2003c157886b01f60f1c1dd886901ae1a2207dc09b03b20abc43c800f036e013c07680fb090a03541bc847c81f72a742ce824110d6136c2788a5d057605ec1f883e907d60d8c0598c0881db06dc202851d090a117c1b380d4809f026c0ec800f036e0fc41cd804f08be03541b1836707d1013e24b849501f60a2c0db800107e20e6c076840d009e16ba076cba507d5035e14581b709e2059c00080d681ab06dc27884ef08ba117c2608264801f06dc27884f3174e03541f08bd3001e03b40a9c24b050205e2076cbd30f9203b43e5400f8fae003c0b740d5974e06dc14580d50fae1f240a987ca82df0a040b740ed953a16741208a7b09b6) (ReplayFast.packedGroup 6 0x6421980310002021c296816509ea00d42cf81330a422fa41d28b00810f02fc0054031852202cc01840038006092c278800b052200f60db8279154a02ac0c982748007002c00183bb02de0a4407e80cf082e2f4a001c00b0522000c00084f302c1000e001800b09e6037402f8401010e0ea41f080dd1602017c148815d17f6044a001c16f00160a44001803d015e13c412581b7026e2512057c16f0016000c01e8035026500f6148842d033e2fa4580803d015d00d62798437006905961e286fd05561b2a07ec9ef16ee040a067c0cf05720aac33086e906b21bfa067c0cf055a19b43af83590e99033e36186cd06b2197a001c00b019e176400140cf852213c412581b7154a09d413c80cf0325000e0b7802b0002128c27a859f0b06000c0c5819f0ba604ca001c00b010e05bc14884d904b6098c12284c9099a09340768187000604cc1818be88007128c0b7802b00160a4422780010006244a015c0fd05720aac38140038002000c0fb8a4a8007000425184f50b3e162c2ce80fd0e82109c4fd802b0b32000c3a682ad0d85000e0b282ad0cda000c3af41658d8a1b3432f81830dad03f63b382ad0da102fe11a82911636066426c80fd02c902a614885f901be08d40b9821d0151002e27980cb017e16dc05d8a330015041e3868107030902fe279814703860112019c033056202fa09ac2b3054e1982065c00102de16dc0c880cb026a0eec00a81b3802e03742818b228357198c15c866e83471bac15c874e8343109c0d041858e1a20b2065c4f1049606dc1408aa504ea09e40658ada826b16dc02d818509ea167c2ce85210a96068c038842d033e2fa417d81a9035604d4155882b152e20b209ac135152e1dd20d5c2b1054e04d454b875e8353017c2e541a3830a13d42ce854b0b3e016c2db87411226109c17d818b0aa6068c0d482ab1056068441641a9826a1dd42ab8756834716dc0c2874105f6244c0c58553084e13d42ce854b0b3e016c15882a7026a1d7c0d0c38f182e10f20c8c1910ef60aac419419185620a9c3b3418589be13845e882a70fd105ee2dc8833055a1c4a0bcc4f3001505de10681770415045e294811702ef08b40f64173963606640e8856700a217f403e84ae82df070c0a3807a8153066405485fc82cf13640aa834682cb076c1108adf0bf9058e0c0816187be297a0aec503086a010a00fc01f0ee1056e000815b116a0efc453415b859e22ba001c3930005035602f80d482a7093407681df0b9904d63b9875d0f2a10e43394019852e173400c40878522133c1cc8397010d04ce29182ab156104b609684c2826304c438282ab0da504c615682b90ed103f624080fc825b0a9c09840038a9603cc275826b02ee08540d9853d000610ac1c884be824b122428640198baa006404340c981ba154c4dc81a90191048e148841682270ff414882e1046a04462418afc801b0034086c1ff165903f614884d9033208d458d8221040d03e614b80e90f46059460c40f7833a2d2a078cadf167103ae11a8ae681cb1b8c15b835c81c3043408940d783d20442020c4dd008102e605c816101d6097206ac0dd026503163a587ba808701fc0ce818f0085025e15882c080ff096c13180db0b99010e02185cd04b9016e02d82b1054e1d3202dc7e505561d3a019c773055620aa00fc2ab105100062798001003e00cc03f8143018a138406a847f032a0b2c4f68a8f052e133421782fb00b62c2405e80ed012e0f3455640d5803e01fc06a846b035503563c582ab01a901fe03f803301c2007c06b819f159613342a785b681c300cc00f815301af0014031c47b026a066411b8a75041a07540e982970acd010626f84e1103500ce00284f30082001c1888533003e018c06b82b70065010600f800509e60c4403180070066066c15b80d7008208d4070846b0345038600f815a808311fc020406380fe018a050c385006901fe1c2807e80c70c4423d801f00c611a411b80a10b11010608b8041041902860cd80a081af1c84235872481ab211c2358842818b0014405846b101d025e44f846b1145007e00f814700fd007e04b800509e6001c00f8311033e031200fc01f0b6d03260cb85c2818b00042e58be0803f025c00284f3000e007c18840c3880203744ea854d07520e642e240bb833e07ba00fc001003e2c042a780b78606093407640b3833e30b2058c2a10153159c0ed40a582c6103a04bc07f028e03c408c831100fe067c04f831100fe13cc5f082fb012e00141488bef04c62e3c05e83a10ae2169c05282ab14f21d42052c83f0fce2a24340409f85ca149204dc09b054e0ac43b4409b8efa0aac41a409785222fbc1ef84168113067c28d4039852e136458c80d1007207ba03fc00500f713cc01a407195460ac4092406788e61fea032c12305b9016e47086a4808301ac518403786022b62007c147178100260db800917c1003601b803b029d0026216873305ce2f1a002c00d0082002400784f300aa00cc27881b717960794522873306060c7c0028065044a02242d9839f153500ce3e9846b0f9d007e0cf8032801b01fc02d400589aa0004278842d036e2f2c0f28a43003e2a6422287331662022407b801b001a0c7c283808f000a086c553835700cd016e03d80410012016c46a88b111b6123c1e383210a3a167c202858b02ba0c945dd405b80b6)) (q (ReplayFast.packedGroup 6 0x942c182b301ed018e1fe80d115c2018c0a44081812e0eec270800109ee167c06c808102e2109c0828a8481030eec27080010102044c0754091801e021c09283f3012102fe06c80be81ef0efc07b872a8193000406c85410192044e0c58b4481ef2904397408189c2000427b859d14f604d200ac015024a000404081130b6e138407b405d834a0172089c001025a138427b859d0b3e1c2c0d081068103049400780bb001e021c092801507e6138400084f70b3a167c01980710342020207bc4f70b3e14840d2870b020e017602e8a96819303644e884cf098e0fe41e983af0192059c0be40c987a6179a031c02d180500560078125002a033c02f80630192030c07b840115ca0c0c09c85c4802b0054092800f01b2044c2db4015801e13840928001002a0fcc03840158e8200544894125828a049409b800f0bca053c3e383bf0f91053e07a86f8824b021c0a78087026e05141c287d3024a1f5a0a7c1450db501ae069806a828b0abc0434135826a22aa09bc1790b1a021a09ac8b7178a232a02ec05d05f602f40c684cd1611033e06c85b7017f033c30c81a5017e2c244ea830b0b99021e04385968267003c094c0d902270a5c2fc4105820a062c1228260820b109c2c1859916c20e341d54101806e1714089402396a2008a035c3fd029e01ac583840907a62d9c28f40f596a20ff420480d307a6053c0a4851f165e0c2c18281290b86065401640e58176003a065c13304b900560c582fb0aa5003e00a800f0d6200540728691001e0eec06582b30ccd039607a80150b72039207ac015001e0f34450800f002a0eec0d987d1055e039600a8872819706cc3dc40b1828a1fd200ac0b1002a015a059c2b30de502c600780150bfe003c1dd8015036603d200ac0b10166005400740b3816216dc06580b30162003c1dd81b305620abc33540cb816202cc337800f07760ad433b81b3035502ce00783bb016606cc05885b68167003c1e380b109e61e1415a85e88163032c05980b10269032e34480b38166003c1e680b10b7602cc345800e8167040405984e10002041415384f70b3a29ec06580e5108e212c5c48842820b003c1e3886a8203003c1e780b10b82003c1e7886c81671be4058c4f3001e0eec05881b3030102c6007808709e60abc2f4408789c2000403d838509ee13842ce8a7b10ea024c589887880c7129402f830300fd013e05981a2809b02c45cc87a6803f007c15382b10eb5004624381e6801f003c008880c801f00440078883054e214a007c00f002213cc1ef804d0d220a9c342404d80020402008c01100b601ec00080870196010427a859f0b16004423f80631016203c1f78bd7044e07745294011820a0004027808701960134158878b0ce21e14008878e809b01ec23f8087033e01342708a8f088e0bec26681c91559045630c847f088e133409b404f809a041453c859f0a42021c0aa807b022a0bec1c282b305622a5c366404d820a29e42d285170b3e162c2c1800f09e60f7c00080870196056c02781010099056e0aa800f0065055604380cb00c5054e0008a5e810f003c043414585661bc208ec2af0e7d02be0c582fb015d046e10b81ba81030ac4153875e809f23a447284290452144c1f7879503ba089c0cc89c714a6237c23f833716c2238a026c6af0d6610a4114851307de19cc0ee82270332271c52986ab08fe0cdc5b086ac804b0acc15886ca802303cc53c859d0a9610e42d385310b4a145c29c84e10852013c04082290a26121c1f7834f08b208ac0d78145158a05ac2a1801102362afc012804c822b11dc54741058fe221ac344800f000213cc1ef810181e60404505811d020a27d44d9811514590406080810506b104de5f385d082030d644f7810081670acc15886c281630abc15986d8810310a4248831908ad013e21484930361003e027800f0082000427a85a50a2e14e427980810fe2202c406807b01420a84058875104520e1440740b183360e1409b880e8103013c0408bc100f602860cf80f68103013c200800f0082000427a85a50a72135c279808110e621c4435868901420a84059847b016102ce03d8875033604da050c19901ee01ea040c04f001e010400084f509e602cc05085a50a72010400084f300f6066c07b82a1010204dc28840b380f6066c07b87b8816313cc34683e101660d62027c5b7001e13cc027847b046e01ec0cd820d00c602c2072c47b0d29013e279804f054201ec00780410dca15a40cd800109ea169429c80e5026f10a4289848707de077422c8227040a06b4617404f80f6066c02740bf939202fc0c684cd02a9013e30c847f146a0654226830b009d04ce2678152807328cc01c412b87920e72089c037097103de0d480c980be0322061c05f018503ae200854c806f10bc01b40b584de02d2067c619037d02fe30c821080ff173c03f40b393de178a007c019001e01ea057c52908ea2f32043c4f3054200040b040198002002c148800300620064278824b036e070c2c08945154a28cc13a818b017a0594015813305762be42e981310b0e15c402e873109b628f200cc0190016000c01884f3015e021c35a40af8032002c00180310b2203ac055c15b02610066001800b00620a442798019163203440f7808707b204bc09581cb016a0b6a043c0d115ce03a41fe8b2a8033000c00580f70bb2) (ReplayFast.packedGroup 6 0x30c10f803b03022fec5e481030522105c0a98383005500de01180d50619006e0038055000e000c297803b03022fec148841701fa176403f801b006e011c0a9802b8d4e22cc408802b08a500ee0688bda800f000c091800300322fec1488007007a012a015c8d9112e0dbc45f40238802100c186401981a2008a001c291003200c400189f100b900a6550850509920e8c12e40038032018c00183f900522f2412d82630bb2093406f8afd007600ac17f80b700d2120a015c019000600a412d84cf02760f442668bc90892001a014cbfb0052006400183f90056110c57e402b803200a40318003007e00ac1fc8afd09060d04210402b87f20e8c13f825d0bb2173402d8afd0606120a014c019069a0064014800307a2067c00340298032000c031802b0082067c1e883f9006200a41b1834b022100a6208805700ce050c24c801514de29b453489db136a0cec1a9802906e5015e0de82e08083018c00c800307a20eec01884d905c20b7411382190592067c0de8067028601d431f86430c8e2e8431e402b95720b82001c01900062f2412d82630bb200ac1d180b705c6001a015c00304b600645e484cd099e00ac17183a70a0e112c003402b803200c401583e080072fec00c80310006015c020819f0097050c025400380c60064018800300ae140413d4063803200c40544057803200c41f0804180820062025c079093229c400ac04b002900ee2e6803a80570a54614401997f60062011c29300c60b7200cc3350056008c279801903020f7c000829114bd0066011829300ca01ac12d8a95049a006402b82db060e074a02bc29300d6098c54a815f02420004279822f14be1ad4074805705a901ae1498b5480cb0a4c011806504b62a54126801903b6075c11781ba808f0e0c023810080cb067c01182930002066403280ab14bd01960cc818f033a008c000829309e60f6417080e91572018c0bf80c700d60c34032856f07f60d0420e89bd141d01ae14982e1045e27c400c806b00f501d620c8375090501ae14984f307b203a400082c9093201d4035848307e22bf203ac5dd141d01ae0ab834b0baa0cac047402385ae008a02bc05702d2107c09f841a80cf092c27882750592092c27880fa80cb176c17481970625018e12e80b5024d012e469804a80bb161402880df04c5016e1d182ff0195011e03b80850711010602d84ff093200c4144805d11a6010438d82ad1079010614a80fd140a0df4020805714c2011c1d98a5880bb22f446d86a5101e22c4228884680b70f44007404f899a0be201dc0ed04b9008e011804f007617ea01ec24b09e200f201dc295051203f401d85bf0932234c5028a63052a16fc615833500b6017407988ab08ce22b202ec80b08ce202202dc6a10ce207cc34f403b852a0a2407e86a50e4a203c45888a30bde030407983b50ada277c202854b07e202b41be80e3057600ec2b084ea809f0a440278be511ba22cc39388a5117e1a9c24480c11651013e18e8be5122a1afc39e890b11fa24942f785791551012e46788da8047008c02585fa809b1e84155886480970a4c170828f07ae0b640e580f8804717ec149850501060a4c2df8499009612640118293009e1c940268a610e36101c394404d890e1cea011c4ff0932008c025c5750526042455084c904b20974090811f05c228ac4cd8a05157202640a889d9009605d2011c293004601340278499052602e402b8aa109920964170834915720504469841280af023455d404f85260104026c06503f101060b48159011a0b52011c293163e04c200ac6e711ad003e14a85048017002c00a880c80170104040800f00160054000804f0162008c05984df010d008e5e8802300ba1fda020c08101ca002a007c00b00c6005400780f50081008e3fa83bf0fed002e0058081002a003c02b846f00b5002e00a800b0ff60a9c3f5400b8102008c00a800f0002002c02684df01662f42026c04f09ee1b742cf8583009a025c15982fd0ddd002e040800f0002002c2138545150901363f98a410fe9008e031800f009a00540948023009d0136000800f002a018c02683d301a601ac28f811d00ce0bec5e886dc80c702040488015001e018c02d807501a2015a031c08101220054007800100b604cc0318097079202ba031c063015f1fe415983f30de9025e3fa82b307e61bc2031c4fb0b3a167c04b8063015e0acc37b86f309be0682057c7fb17a206843fb406380da2e8c22d84b700c6206204bc7f5102e205415984df00c61bc2048c01500ae020407280908083013c05f804c8017002c02040918122005400080af012e013a057c0af05661bd437786f702561bc2057c7f90fe61fec09587f4812f04cc0404091802a016c00783f30103020400a80cc81031fc400ac01503220054040817a810f0efc02ec9c500b9020600783f3010200543dc4081802a21ca03ac1a50902098403a84cd172d01d60d2861904c2078c26681a680c713dc2cf858b0b06109c36e80af0ba5009623f84d516d900560078087024a00541dd806300f601d404080bb004902061dd807507e61c2c1df810680eb0364182893880c7021c00a8091001e04941dd808100c601d2012c2b305622ef40124081812200540438097010200541dd8125001e030c0674081812200541dd812509c2021c00084f70b3e003c04080c900c6))) (q (q (ReplayFast.packedGroup 5 0xfc020800f007e0ff400b89f90085005e26680530006005c1738be90089005e02480531662093c081801b0006002c07782cd002600ba007c03f0006003c02189f90a0e002c02c8017003200da007c003007e003c00e83850089007655080190992105200cc505154200641ed400f8042003c01f801d008e00cc01d8003059a007c52b403b800600fc007800b01de30ac00e8047006600ea023c199022d00ee08780e101fe026c0f981908067003c04480228033132458e400f8066003c01f800305e2007400c4033801e0bcc1738be90047000c0298044803f026c0c8848701ad003e00182cd007e002c010800f003e008c0508c2b017603bc194803a804700fc00784d9004500c603e80e6803f13640248ae91636120c019400f8062008401f8003094a011c58d825b04ba062c0cf80bd0096003c00f8323098e131417c401f8776007a025c433173a00f2007c00300160ca4077801d059a011c5328b1b04b602540f5804d001e062c52684e30f49008e011830d01ba17e44884047899e013a01dc3e30a6e299a018c02105ee00c45ce803f05ea0074001801982322c6c0cc83f30992006401d403185d20bdc5f4803c804300fc010804307ee27e2010c03f00420bc4023802b80c20bbc0214021807e00ac010803100a61262018c003059a012c01f802b0806002c0778031007e00ac025840313f2010c1758046806300fc0188b1d01a2133c266814d05f2010a018c03f094a0f74018404b805600fc030832f008500ae001803f005630ac2828aa10776132458d825b04ba062c05e80dd003d011e1fb8c0707da0dac052404181760112019c0230a1100ae01f8033000600fc1f081b30a6e00aa019c0bb0079007e03880330322062400f402b859a00aa01fc027163613344f6802716361324550803d8006011201dc1db0236075a01bc5f3109100c629b8a54805f1a4c15386868033136400d8567014601f400c402b81262952014c3270205009e00185b680371614028802f04c500665f58204801f1e6c155885a801b1a6434f81890d2d001e1af83868007000c148800716aa098a001c291000e000c06880db13e20142003c00f0512000c5fd8007001e003400c829500360f6c16e82e104320b5426981690115006e02f805b09490036001800f052a006c01382e107fa098c0068ae0804f003c144800301b6003c00d829505ba0b8426982010aee2d7a00dc003001e006414a800707b600a4252400f800e000c148800f07fa0b8416e801907be03746128b2a801f0f6401883e0800f003c5fd8003003600ac2018291082e001c180802700fd00ae00d8003006e067c00d8003006e) (ReplayFast.packedGroup 4 0x3e27988ed0e2a0b3c5284007877a001c590400d850e034c517802d025d0026008823500160024009838500160014000800d050a0e1412882dd0576031427a85b115021694202851716b60db4254800f11ce1e72006c0c5166a0032004c4f10011001e05380068027004411a809e801b003404e40118a7e002a007c7d10552218a006c00d05520ad43b085f70ece00443ad400d8fa2003c009801100dd002e00580250019004e3a282ab0f61003e0b68746801b165c04f847f11f20ce40a3823501e1002e1888005800a0a645b9800c800b04f400280030386002a002c00500aa000c0054005800a004c00b4005802a005c002800f09e6058a00ac015002f13cc01e4013801e004a00ac00303f9004e6128026801f0a0403d400d8006003c0cf800d0532004c08a80148027000c0068299002500560058b428027002c2d4400f801a0a6401e400d801e136400a8a93001e00fc00a8017033e066401c8029033a062c00182cd003a01142828aa105a6006426384c9098a0c3412e80930036042c02182f9017a0eec1fe814b07ce10740f88013001a1a8a00ec017033e008a00bc003007e003c1fe801504b613242a48aa10089005600b8003059a024c24c801514ad006e01585ad180d00660868073005a00c200bc01715d2008a00bc00300a6)) (q (ReplayFast.packedGroup 2 0x414e8b1f00060c42000c001001a00d4002831100122eb2000c0050aba003400283110002002a006c0050689002e005886f000617aa005c0050ae50006005819b0001002e036847f032a066c0bb4009850a2c7a003c005175900060028bad002208d400483bb0022004c1c2800700160004007800d17a5) (ReplayFast.packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15487 : (runProg 6 (evenMask 217) (s15487,get4 s15487 0) p15487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h64 h80 h84 h93 h100 h107 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s15487 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5443 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R Z7248 u28 28),Z1118,Z1118⟩,(R u126 Z2393 126),Z4306⟩,⟨⟨(R u71 Z324 71),(R Z5619 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u84 Z1422 84),(R u126 Z2818 126),(R (R (R Z4814 u36 36) u93 93) u100 100)⟩,⟨⟨(R Z541 u107 107),(R Z5799 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1744,(R Z3120 u128 128),(R Z4973 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z6819 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2076,Z3775,(R (R Z5247 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5502 u127 127),Z35,Z35⟩,⟨(R u71 Z1171 71),Z7382,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2506 u80 80) u128 128),(R Z4416 u93 93)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1443,(R Z2876 u127 127),(R (R Z4844 u36 36) u100 100)⟩,⟨⟨Z587,(R Z5869 u117 117),Z587,Z587⟩,(R (R Z1813 u100 100) u107 107),Z3353,(R (R Z4997 u36 36) u100 100)⟩,⟨⟨(R u84 Z906 84),Z6850,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2162 u46 46) u58 58),Z3860,Z5310⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5526 u36 36) u93 93) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1228,Z7622,Z1228,Z1228⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4506 u36 36) u100 100)⟩,⟨⟨Z453,(R (R (R Z5692 u36 36) u100 100) u127 127),Z453,Z453⟩,Z1560,(R u121 Z2951 121),Z4921⟩,⟨⟨Z654,Z6748,Z654,Z654⟩,Z1962,Z3519,Z5195⟩,⟨⟨(R u84 Z999 84),Z6928,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2246,(R (R Z4002 u36 36) u100 100),Z5347⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5580 u93 93) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1339 u94 94),(R Z7767 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2663 u116 116),(R Z4737 u93 93)⟩,⟨⟨Z487,Z5745,Z487,Z487⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u57 Z3022 57),Z4946⟩,⟨⟨(R u71 Z745 71),Z6774,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2013 71),Z3663,(R Z5228 u93 93)⟩,⟨⟨Z1038,Z7049,Z1038,Z1038⟩,(R (R Z2293 u100 100) u107 107),(R (R Z4206 u36 36) u100 100),Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5448 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),Z7283,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2427 u45 45),(R (R Z4324 u36 36) u100 100)⟩,⟨⟨(R u71 Z330 71),Z5638,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1427,Z2827,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨Z546,(R (R Z5810 u107 107) u127 127),Z546,Z546⟩,Z1757,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R u65 Z856 65),Z6823,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2081 u100 100),Z3789,(R (R Z5252 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5510 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R (R Z7450 u28 28) u80 80),Z1197,Z1197⟩,(R u57 Z2518 57),Z4452⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u62 (R u30 Z1507 30) 62),(R (R Z2904 u54 54) u64 64),(R (R (R Z4848 u36 36) u100 100) u127 127)⟩,⟨⟨(R Z594 u80 80),Z6715,(R Z594 u80 80),(R Z594 u80 80)⟩,(R Z1897 u45 45),Z3386,(R (R (R Z5001 u36 36) u100 100) u127 127)⟩,⟨⟨Z910,Z6857,Z910,Z910⟩,Z2185,Z3864,(R (R Z5315 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5530 u36 36) u93 93) u100 100),Z141,Z141⟩,⟨(R u57 Z1248 57),(R Z7648 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2610 u116 116),(R Z4602 u107 107)⟩,⟨⟨Z470,(R (R Z5696 u36 36) u100 100),Z470,Z470⟩,Z1585,(R u121 Z2957 121),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6756,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1971,Z3570,Z5203⟩,⟨⟨(R u84 Z1007 84),(R Z6942 u80 80),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2254,Z4044,(R (R (R Z5354 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨Z265,(R (R Z5588 u36 36) u100 100),Z265,Z265⟩,⟨(R Z1364 u28 28),(R Z7817 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2668,(R Z4750 u127 127)⟩,⟨⟨Z491,(R Z5758 u107 107),Z491,Z491⟩,(R u65 Z1692 65),(R u57 Z3032 57),(R Z4952 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z6790 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2022 71),Z3672,(R Z5232 u93 93)⟩,⟨⟨(R Z1072 u117 117),(R Z7069 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R u109 Z2342 109) u125 125),Z4246,(R (R Z5422 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5452 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),Z7323,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2454,Z4364⟩,⟨⟨(R u7 Z335 7),(R (R Z5658 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1431 84),Z2837,(R Z4834 u117 117)⟩,⟨⟨Z553,Z5844,Z553,Z553⟩,(R Z1761 u100 100),Z3319,Z4986⟩,⟨⟨(R u84 Z894 84),Z6832,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u57 Z2097 57),Z3827,(R (R Z5256 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5516 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1215 84),Z7508,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2542 121),(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u62 (R u30 Z1515 30) 62),(R (R Z2929 u116 116) u128 128),(R Z4864 u117 117)⟩,⟨⟨Z599,Z6722,Z599,Z599⟩,(R u109 Z1908 109),Z3437,(R (R Z5028 u107 107) u127 127)⟩,⟨⟨Z935,Z6871,Z935,Z935⟩,Z2202,Z3880,(R Z5329 u93 93)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5553 u93 93) u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 Z1276 121),(R Z7693 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2619,Z4700⟩,⟨⟨Z478,(R (R Z5700 u36 36) u100 100),Z478,Z478⟩,(R (R Z1603 u93 93) u127 127),(R (R u121 Z2964 121) u125 125),(R Z4933 u117 117)⟩,⟨⟨(R u7 Z710 7),Z6761,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1975,Z3591,(R (R Z5210 u36 36) u100 100)⟩,⟨⟨(R u84 Z1017 84),Z6978,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2280,(R (R Z4074 u36 36) u100 100),(R (R (R Z5359 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨Z295,(R (R Z5593 u36 36) u100 100),Z295,Z295⟩,⟨Z1384,(R Z7851 u116 116),Z1384,Z1384⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z499,Z5774,Z499,Z499⟩,(R u65 Z1700 65),(R u121 Z3059 121),Z4956⟩,⟨⟨Z774,Z6799,Z774,Z774⟩,Z2045,Z3713,Z5236⟩,⟨⟨Z1077,(R Z7078 u80 80),Z1077,Z1077⟩,(R u126 (R u109 Z2377 109) 126),(R Z4260 u93 93),(R (R Z5431 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5475 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),(R Z7359 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2491,(R Z4396 u93 93)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1435 84),(R (R Z2872 u117 117) u127 127),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R Z569 u28 28),Z5855,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1782,Z3337,(R (R Z4992 u36 36) u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z6844 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2119 121),Z3835,Z5298⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1223,Z7571,Z1223,Z1223⟩,Z2576,(R (R Z4492 u36 36) u100 100)⟩,⟨⟨(R u65 Z430 65),(R (R Z5688 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u62 (R u30 Z1520 30) 62),(R u57 Z2945 57),Z4889⟩,⟨⟨(R u109 Z632 109),Z6732,(R u109 Z632 109),(R u109 Z632 109)⟩,Z1931,Z3489,(R Z5046 u127 127)⟩,⟨⟨Z958,Z6894,Z958,Z958⟩,Z2214,Z3976,(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5574 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1328,(R Z7753 u28 28),Z1328,Z1328⟩,Z2635,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z482,(R (R Z5705 u36 36) u100 100),Z482,Z482⟩,Z1614,(R u126 (R u121 Z2998 121) 126),Z4937⟩,⟨⟨(R u7 Z722 7),Z6770,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1995 7),Z3644,(R (R (R Z5223 u36 36) u93 93) u100 100)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z7000 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R Z2289 u100 100) u107 107),Z4192,Z5376⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5597 u36 36) u100 100) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1391,(R u126 Z2812 126),(R (R Z4787 u36 36) u100 100)⟩,⟨⟨Z522,Z5781,Z522,Z522⟩,Z1706,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4966 u93 93)⟩,⟨⟨(R u1 Z817 1),Z6811,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2064,Z3759,Z5242⟩,⟨⟨Z1082,Z7179,Z1082,Z1082⟩,(R u126 Z2386 126),Z4292,Z5436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5444 u36 36) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1121,(R Z7253 u28 28),Z1121,Z1121⟩,(R u126 Z2394 126),Z4308⟩,⟨⟨(R u71 Z325 71),(R (R Z5621 u107 107) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1423,(R Z2821 u117 117),(R Z4820 u93 93)⟩,⟨⟨(R Z543 u107 107),(R Z5802 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,Z1746,(R Z3121 u116 116),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u65 Z847 65),Z6820,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2077 u100 100),Z3776,(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5505 u117 117) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),Z7387,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2507,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u71 Z366 71),(R (R Z5669 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1461,(R (R Z2877 u117 117) u127 127),(R (R (R Z4845 u36 36) u100 100) u117 117)⟩,⟨⟨Z588,(R (R Z5871 u117 117) u127 127),Z588,Z588⟩,(R (R Z1816 u100 100) u107 107),Z3382,(R (R (R Z4998 u36 36) u100 100) u117 117)⟩,⟨⟨Z907,Z6853,Z907,Z907⟩,Z2177,Z3861,(R Z5311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1232,(R Z7633 u28 28),Z1232,Z1232⟩,Z2605,(R (R Z4508 u36 36) u100 100)⟩,⟨⟨Z456,(R (R Z5693 u36 36) u100 100),Z456,Z456⟩,Z1563,(R u121 Z2953 121),Z4922⟩,⟨⟨Z657,Z6752,Z657,Z657⟩,Z1963,Z3521,(R (R Z5196 u36 36) u100 100)⟩,⟨⟨(R u84 Z1001 84),Z6931,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2248,(R (R Z4004 u36 36) u100 100),(R Z5348 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5581 u93 93) u117 117),Z247,Z247⟩,⟨(R Z1340 u94 94),(R (R Z7768 u28 28) u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2664 u116 116),Z4738⟩,⟨⟨Z488,(R Z5755 u107 107),Z488,Z488⟩,(R u1 Z1663 1),(R u57 Z3029 57),Z4947⟩,⟨⟨(R u71 Z746 71),(R (R Z6783 u28 28) u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2016 71),Z3666,(R Z5229 u93 93)⟩,⟨⟨Z1041,(R Z7053 u80 80),Z1041,Z1041⟩,(R Z2294 u100 100),(R (R Z4208 u36 36) u100 100),(R Z5407 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5449 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),(R Z7288 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u109 Z2429 109),(R Z4334 u107 107)⟩,⟨⟨(R u71 Z331 71),(R Z5642 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1428 84),Z2830,Z4828⟩,⟨⟨Z547,(R Z5814 u107 107),Z547,Z547⟩,Z1758,(R (R Z3232 u61 61) u64 64),Z4981⟩,⟨⟨Z864,Z6826,Z864,Z864⟩,(R Z2082 u100 100),Z3803,(R (R Z5253 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5511 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1202,(R (R Z7452 u28 28) u80 80),Z1202,Z1202⟩,(R u57 Z2524 57),Z4464⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u62 (R u30 Z1509 30) 62),Z2914,Z4849⟩,⟨⟨(R Z595 u80 80),Z6717,(R Z595 u80 80),(R Z595 u80 80)⟩,Z1898,Z3388,(R Z5003 u107 107)⟩,⟨⟨Z915,Z6863,Z915,Z915⟩,Z2186,Z3866,Z5321⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u121 Z1265 121),(R (R Z7650 u28 28) u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2611,(R Z4604 u107 107)⟩,⟨⟨Z472,(R (R (R Z5697 u36 36) u100 100) u127 127),Z472,Z472⟩,(R Z1600 u93 93),(R u121 Z2961 121),Z4927⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6757,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1972,Z3572,(R Z5207 u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6950,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2255,Z4060,(R (R Z5356 u36 36) u100 100)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5589 u36 36) u100 100) u107 107),Z290,Z290⟩,⟨(R Z1365 u28 28),Z7822,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2671,Z4768⟩,⟨⟨Z492,(R Z5759 u107 107),Z492,Z492⟩,(R u65 Z1694 65),(R u57 Z3034 57),Z4953⟩,⟨⟨Z764,Z6794,Z764,Z764⟩,(R u71 Z2023 71),Z3691,(R Z5233 u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z7072 u28 28) u80 80),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R u109 Z2344 109) u125 125),Z4248,(R Z5425 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),Z7342,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2463,(R Z4372 u93 93)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1432,Z2838,Z4836⟩,⟨⟨Z555,(R Z5846 u127 127),Z555,Z555⟩,(R Z1762 u100 100),Z3326,(R Z4987 u117 117)⟩,⟨⟨Z895,Z6833,Z895,Z895⟩,(R u57 Z2099 57),Z3829,(R (R (R Z5257 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5517 u93 93) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1217,Z7513,Z1217,Z1217⟩,(R u121 Z2547 121),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u62 (R u30 Z1516 30) 62),(R (R Z2930 u116 116) u128 128),Z4865⟩,⟨⟨(R Z621 u45 45),Z6724,(R Z621 u45 45),(R Z621 u45 45)⟩,(R Z1920 u117 117),Z3443,Z5036⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6879 u116 116),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2207,Z3881,(R Z5333 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5555 u93 93) u107 107) u117 117),Z194,Z194⟩,⟨(R u121 Z1277 121),(R Z7734 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2620,Z4704⟩,⟨⟨Z479,(R (R (R Z5701 u36 36) u100 100) u127 127),Z479,Z479⟩,(R Z1604 u127 127),(R u126 (R u121 Z2992 121) 126),Z4934⟩,⟨⟨(R u7 Z716 7),Z6766,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1984 7),Z3613,(R Z5213 u107 107)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6983,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2281,Z4084,(R (R Z5360 u36 36) u100 100)⟩⟩,⟨⟨⟨Z296,(R (R (R Z5594 u36 36) u100 100) u117 117),Z296,Z296⟩,Z1388,(R (R Z2741 u54 54) u61 61),Z4774⟩,⟨⟨Z503,Z5776,Z503,Z503⟩,(R u65 Z1701 65),Z3071,(R Z4957 u107 107)⟩,⟨⟨Z777,Z6800,Z777,Z777⟩,(R Z2052 u36 36),Z3716,Z5237⟩,⟨⟨(R u30 Z1078 30),(R Z7133 u28 28),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u126 (R u109 Z2380 109) 126),(R (R Z4266 u36 36) u100 100),Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5476 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z7363,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2503 u80 80) u128 128),(R Z4404 u93 93)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1437 84),(R (R Z2873 u117 117) u127 127),(R (R (R Z4840 u36 36) u100 100) u107 107)⟩,⟨⟨(R Z571 u28 28),(R Z5864 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1788 u3 3) u36 36),Z3339,(R (R (R Z4993 u36 36) u100 100) u107 107)⟩,⟨⟨(R u84 Z903 84),(R Z6847 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u121 (R u109 Z2126 109) 121),Z3854,Z5301⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1225 84),Z7577,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4494 u36 36) u100 100)⟩,⟨⟨Z436,(R (R (R Z5689 u36 36) u100 100) u117 117),Z436,Z436⟩,Z1553,(R u57 Z2946 57),Z4891⟩,⟨⟨(R Z646 u93 93),(R Z6738 u28 28),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1937,Z3491,(R Z5050 u127 127)⟩,⟨⟨Z969,Z6895,Z969,Z969⟩,Z2242,Z3984,(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5575 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1336 u94 94),(R (R Z7757 u28 28) u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2660 u116 116),Z4724⟩,⟨⟨Z483,(R (R (R Z5706 u36 36) u100 100) u127 127),Z483,Z483⟩,(R (R Z1653 u80 80) u94 94),(R u57 Z3019 57),(R Z4938 u93 93)⟩,⟨⟨(R u7 Z723 7),Z6771,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1997 7),Z3645,(R Z5224 u93 93)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z7036 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z2290 u100 100) u107 107),Z4196,(R Z5384 u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5608 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1392,(R u126 Z2813 126),(R Z4790 u107 107)⟩,⟨⟨Z525,(R Z5783 u117 117),Z525,Z525⟩,Z1712,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z4967 u36 36) u93 93) u100 100)⟩,⟨⟨(R u1 Z823 1),Z6812,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2070,Z3760,(R Z5243 u117 117)⟩,⟨⟨(R u30 Z1087 30),Z7185,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u126 Z2388 126),Z4296,Z5437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1123 u94 94),(R Z7256 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2401,(R Z4316 u93 93)⟩,⟨⟨(R u71 Z326 71),Z5632,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u84 Z1425 84),Z2825,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R Z544 u107 107),(R Z5804 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,Z1755,(R (R Z3123 u116 116) u128 128),(R Z4976 u93 93)⟩,⟨⟨(R u65 Z849 65),Z6821,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2078 u100 100),Z3778,(R (R (R Z5249 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5508 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),(R (R Z7444 u28 28) u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2509 57),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R u71 Z367 71),(R (R Z5670 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1473 u61 61),(R (R Z2899 u54 54) u64 64),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨Z592,(R Z5872 u127 127),Z592,Z592⟩,Z1871,Z3384,(R (R Z4999 u36 36) u100 100)⟩,⟨⟨Z908,Z6855,Z908,Z908⟩,Z2180,Z3862,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z7639,Z1235,Z1235⟩,(R Z2607 u116 116),(R (R (R Z4510 u36 36) u100 100) u127 127)⟩,⟨⟨Z459,(R (R (R Z5694 u36 36) u100 100) u117 117),Z459,Z459⟩,Z1566,(R u121 Z2955 121),(R Z4923 u93 93)⟩,⟨⟨Z663,(R Z6754 u28 28),Z663,Z663⟩,Z1966,Z3524,Z5197⟩,⟨⟨(R u84 Z1002 84),(R Z6939 u80 80),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2249,Z4012,Z5349⟩⟩,⟨⟨⟨Z261,(R Z5584 u93 93),Z261,Z261⟩,⟨Z1358,Z7775,Z1358,Z1358⟩,Z2665,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z489,(R Z5756 u107 107),Z489,Z489⟩,(R u1 Z1672 1),(R u57 Z3030 57),(R Z4948 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z6786 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2019 71),Z3668,(R Z5230 u93 93)⟩,⟨⟨Z1044,Z7061,Z1044,Z1044⟩,(R u109 Z2334 109),(R Z4220 u107 107),(R Z5418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R Z7300 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u109 Z2431 109),Z4352⟩,⟨⟨(R u71 Z332 71),(R Z5646 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1429 84),Z2834,(R Z4829 u107 107)⟩,⟨⟨Z548,Z5838,Z548,Z548⟩,(R Z1759 u100 100),(R (R Z3233 u61 61) u64 64),(R Z4982 u107 107)⟩,⟨⟨(R Z885 u20 20),Z6828,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2083,Z3805,(R (R (R Z5254 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5512 u93 93) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1209 84),(R (R Z7484 u80 80) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2535 121),(R Z4468 u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u62 (R u30 Z1510 30) 62),(R (R Z2925 u116 116) u128 128),Z4862⟩,⟨⟨(R Z597 u80 80),Z6719,(R Z597 u80 80),(R Z597 u80 80)⟩,(R u109 Z1899 109),Z3390,Z5015⟩,⟨⟨Z917,Z6865,Z917,Z917⟩,Z2187,Z3868,(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z5545 u93 93),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u121 Z1270 121),Z7659,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2612 u116 116),(R Z4692 u127 127)⟩,⟨⟨Z473,(R (R (R Z5698 u36 36) u100 100) u117 117),Z473,Z473⟩,(R (R Z1601 u93 93) u127 127),(R u121 Z2962 121),(R Z4928 u107 107)⟩,⟨⟨(R Z703 u94 94),Z6758,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1973,Z3575,(R Z5208 u93 93)⟩,⟨⟨(R u84 Z1010 84),Z6955,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2258,(R Z4068 u93 93),(R (R Z5357 u36 36) u100 100)⟩⟩,⟨⟨⟨Z293,(R (R Z5591 u36 36) u100 100),Z293,Z293⟩,⟨Z1373,(R Z7832 u116 116),Z1373,Z1373⟩,Z2677,(R Z4770 u93 93)⟩,⟨⟨Z493,Z5771,Z493,Z493⟩,(R u65 Z1695 65),(R u121 Z3046 121),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨Z770,Z6795,Z770,Z770⟩,Z2030,Z3707,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z7075 u80 80),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R u109 Z2346 109) u125 125),(R Z4252 u127 127),(R Z5426 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5464 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),(R Z7353 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2477 u46 46) u64 64),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R u7 Z337 7),(R (R Z5660 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1433,Z2857,(R Z4837 u127 127)⟩,⟨⟨Z557,Z5850,Z557,Z557⟩,(R Z1764 u100 100),Z3333,Z4988⟩,⟨⟨Z897,(R Z6839 u28 28),Z897,Z897⟩,(R u121 (R u109 Z2115 109) 121),Z3830,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5518 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1219 84),Z7518,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2548 121),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5679 u36 36) u100 100) u107 107) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u62 (R u30 Z1518 30) 62),(R u57 Z2939 57),Z4866⟩,⟨⟨(R Z623 u45 45),Z6725,(R Z623 u45 45),(R Z623 u45 45)⟩,Z1924,Z3446,(R Z5041 u127 127)⟩,⟨⟨(R u84 Z948 84),(R Z6883 u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2212,Z3883,(R Z5334 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,(R Z7737 u28 28),Z1288,Z1288⟩,Z2623,(R Z4708 u127 127)⟩,⟨⟨Z480,(R (R (R Z5702 u36 36) u100 100) u117 117),Z480,Z480⟩,(R (R Z1605 u93 93) u127 127),(R u126 (R u121 Z2996 121) 126),Z4935⟩,⟨⟨(R u7 Z719 7),Z6767,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1990 7),Z3620,(R Z5221 u127 127)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6988,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2284,Z4110,(R (R Z5361 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z5595 u36 36) u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,Z1389,(R (R Z2744 u54 54) u61 61),(R Z4775 u107 107)⟩,⟨⟨(R Z515 u3 3),(R Z5778 u127 127),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u65 Z1703 65),(R (R Z3092 u58 58) u64 64),Z4959⟩,⟨⟨Z783,Z6806,Z783,Z783⟩,Z2058,Z3754,(R Z5238 u107 107)⟩,⟨⟨Z1079,(R Z7168 u116 116),Z1079,Z1079⟩,(R u126 (R u109 Z2382 109) 126),(R (R Z4268 u36 36) u100 100),Z5433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5480 u107 107) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z7367,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2504 u80 80) u128 128),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u71 Z361 71),(R (R Z5665 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1438 84),(R Z2874 u117 117),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨Z575,Z5866,Z575,Z575⟩,(R Z1791 u3 3),Z3341,(R (R Z4995 u36 36) u100 100)⟩,⟨⟨(R u84 Z904 84),Z6848,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z2157 u46 46) u58 58),Z3858,Z5304⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1226 84),(R Z7588 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2582 u54 54) u58 58),(R (R (R Z4500 u36 36) u100 100) u117 117)⟩,⟨⟨Z440,(R (R Z5690 u36 36) u100 100),Z440,Z440⟩,Z1554,(R u57 Z2947 57),(R Z4893 u127 127)⟩,⟨⟨Z652,Z6741,Z652,Z652⟩,(R (R Z1945 u46 46) u54 54),Z3500,Z5054⟩,⟨⟨(R u84 Z997 84),Z6897,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2243,Z3988,(R (R Z5340 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5576 u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1337 u94 94),(R Z7762 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2661 u116 116),(R Z4732 u127 127)⟩,⟨⟨Z485,(R (R (R Z5707 u36 36) u100 100) u127 127),Z485,Z485⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u57 Z3020 57),Z4939⟩,⟨⟨(R u7 Z725 7),Z6772,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2007 71),Z3647,(R Z5225 u93 93)⟩,⟨⟨Z1023,Z7037,Z1023,Z1023⟩,(R Z2291 u107 107),(R Z4200 u93 93),Z5397⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5611,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1393,(R u126 Z2815 126),Z4793⟩,⟨⟨Z531,Z5786,Z531,Z531⟩,Z1729,(R (R Z3118 u116 116) u128 128),(R Z4969 u93 93)⟩,⟨⟨(R u65 Z840 65),Z6817,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2071,Z3762,Z5244⟩,⟨⟨Z1088,(R (R Z7192 u28 28) u80 80),Z1088,Z1088⟩,(R u126 Z2390 126),(R Z4300 u117 117),Z5438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5447 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),Z7262,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2407,Z4320⟩,⟨⟨(R u71 Z329 71),(R Z5637 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1426,Z2826,(R Z4824 u93 93)⟩,⟨⟨(R Z545 u107 107),(R (R Z5806 u107 107) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1756,(R u126 Z3207 126),(R Z4977 u93 93)⟩,⟨⟨(R u65 Z854 65),Z6822,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2079 u100 100),Z3782,(R (R Z5251 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R (R Z7449 u28 28) u80 80),Z1182,Z1182⟩,(R u57 Z2512 57),(R (R Z4424 u36 36) u100 100)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u62 (R u30 Z1504 30) 62),(R (R Z2900 u54 54) u64 64),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨(R Z593 u80 80),Z6714,(R Z593 u80 80),(R Z593 u80 80)⟩,(R Z1893 u45 45),Z3385,(R (R Z5000 u36 36) u100 100)⟩,⟨⟨Z909,Z6856,Z909,Z909⟩,Z2183,Z3863,Z5314⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R Z7645 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2608 u116 116),(R (R (R Z4512 u36 36) u100 100) u127 127)⟩,⟨⟨Z469,(R (R Z5695 u36 36) u100 100),Z469,Z469⟩,Z1584,(R u121 Z2956 121),Z4924⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6755,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1969,Z3564,Z5201⟩,⟨⟨(R u84 Z1004 84),(R Z6940 u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2252,Z4032,(R (R Z5353 u36 36) u100 100)⟩⟩,⟨⟨⟨Z262,(R (R Z5586 u93 93) u127 127),Z262,Z262⟩,⟨(R Z1363 u28 28),Z7793,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2667,(R Z4747 u117 117)⟩,⟨⟨Z490,(R (R Z5757 u107 107) u117 117),Z490,Z490⟩,(R u65 Z1689 65),(R u57 Z3031 57),Z4949⟩,⟨⟨(R u71 Z749 71),(R Z6789 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2021 71),Z3670,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z1046,Z7064,Z1046,Z1046⟩,(R u109 Z2336 109),Z4230,(R (R (R Z5419 u36 36) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5451 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R Z7303 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2452 u107 107) u127 127),(R Z4356 u117 117)⟩,⟨⟨(R u71 Z333 71),(R Z5652 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1430,Z2836,Z4832⟩,⟨⟨Z551,Z5840,Z551,Z551⟩,(R Z1760 u100 100),(R (R Z3234 u61 61) u64 64),Z4985⟩,⟨⟨(R u84 Z892 84),Z6830,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u57 Z2086 57),Z3823,(R (R Z5255 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5515 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1213 84),(R Z7502 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2541 121),(R (R Z4470 u36 36) u100 100)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5676 u36 36) u100 100) u107 107) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u62 (R u30 Z1513 30) 62),(R (R Z2926 u116 116) u128 128),Z4863⟩,⟨⟨(R Z598 u80 80),Z6720,(R Z598 u80 80),(R Z598 u80 80)⟩,(R u109 Z1902 109),Z3427,(R Z5023 u107 107)⟩,⟨⟨Z932,Z6868,Z932,Z932⟩,Z2188,Z3875,(R (R (R Z5328 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5548 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u121 Z1271 121),Z7672,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2613,(R Z4696 u117 117)⟩,⟨⟨Z476,(R (R Z5699 u36 36) u100 100),Z476,Z476⟩,(R (R Z1602 u93 93) u127 127),(R u121 Z2963 121),Z4931⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6760,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z1974,Z3579,Z5209⟩,⟨⟨(R u84 Z1013 84),(R Z6972 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2261,Z4072,(R (R Z5358 u36 36) u100 100)⟩⟩,⟨⟨⟨Z294,(R (R Z5592 u36 36) u100 100),Z294,Z294⟩,⟨Z1379,(R Z7848 u116 116),Z1379,Z1379⟩,Z2735,Z4771⟩,⟨⟨Z496,Z5772,Z496,Z496⟩,(R u65 Z1698 65),(R u121 Z3048 121),Z4955⟩,⟨⟨Z771,Z6797,Z771,Z771⟩,Z2044,Z3708,(R (R Z5235 u36 36) u100 100)⟩,⟨⟨Z1076,(R Z7076 u80 80),Z1076,Z1076⟩,(R (R u109 Z2347 109) u125 125),Z4256,(R Z5429 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),(R Z7358 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2485,(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨(R u7 Z338 7),(R (R Z5661 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1434 84),Z2858,(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z564,(R Z5851 u127 127),Z564,Z564⟩,Z1765,Z3335,(R Z4990 u127 127)⟩,⟨⟨Z899,(R Z6841 u28 28),Z899,Z899⟩,(R u121 Z2117 121),Z3833,Z5270⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5519 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1221 84),(R Z7568 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2560,(R (R Z4486 u36 36) u100 100)⟩,⟨⟨(R u65 Z428 65),(R (R Z5687 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u62 (R u30 Z1519 30) 62),(R u57 Z2940 57),(R Z4888 u127 127)⟩,⟨⟨(R Z625 u45 45),Z6728,(R Z625 u45 45),(R Z625 u45 45)⟩,Z1925,Z3471,Z5044⟩,⟨⟨(R u84 Z952 84),(R Z6886 u80 80),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2213,Z3885,(R Z5335 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5566 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7740 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2634,(R Z4716 u117 117)⟩,⟨⟨Z481,(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),Z481,Z481⟩,Z1606,(R u126 (R u121 Z2997 121) 126),(R Z4936 u127 127)⟩,⟨⟨(R u7 Z720 7),Z6768,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1992 7),Z3642,(R Z5222 u93 93)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6998 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2287,Z4114,(R (R (R Z5362 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5596 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1390,(R u126 Z2809 126),Z4786⟩,⟨⟨(R Z519 u3 3),Z5780,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u65 Z1704 65),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4960⟩,⟨⟨(R u1 Z814 1),Z6809,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2059,Z3756,Z5241⟩,⟨⟨(R u30 Z1081 30),(R Z7173 u80 80),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u126 (R u109 Z2384 109) 126),Z4276,(R Z5434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5498 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),Z7369,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2505 u80 80) u128 128),(R Z4412 u93 93)⟩,⟨⟨(R u71 Z363 71),(R (R Z5667 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1440 84),(R (R Z2875 u117 117) u127 127),(R (R Z4843 u36 36) u100 100)⟩,⟨⟨Z576,(R Z5868 u127 127),Z576,Z576⟩,Z1803,Z3351,(R (R Z4996 u36 36) u100 100)⟩,⟨⟨(R u84 Z905 84),Z6849,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2159 u46 46) u58 58),Z3859,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1227 84),Z7612,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4504 u36 36) u100 100)⟩,⟨⟨Z452,(R (R Z5691 u36 36) u100 100),Z452,Z452⟩,Z1557,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4901⟩,⟨⟨Z653,Z6744,Z653,Z653⟩,(R (R Z1950 u46 46) u54 54),Z3505,Z5193⟩,⟨⟨(R u84 Z998 84),Z6925,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2245,(R Z3996 u93 93),Z5346⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5578 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1338,(R (R Z7764 u28 28) u116 116),Z1338,Z1338⟩,(R Z2662 u116 116),Z4734⟩,⟨⟨Z486,(R Z5708 u107 107),Z486,Z486⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u57 Z3021 57),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R u71 Z742 71),Z6773,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2012 71),Z3649,(R (R Z5226 u93 93) u107 107)⟩,⟨⟨Z1032,(R Z7043 u28 28),Z1032,Z1032⟩,(R (R Z2292 u100 100) u107 107),Z4204,Z5403⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5614,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1421,(R u126 Z2816 126),(R (R Z4801 u36 36) u100 100)⟩,⟨⟨Z540,(R Z5787 u127 127),Z540,Z540⟩,Z1743,(R (R Z3119 u116 116) u128 128),(R (R Z4970 u93 93) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6818,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2072,Z3763,(R Z5246 u127 127)⟩,⟨⟨Z1114,(R Z7198 u80 80),Z1114,Z1114⟩,(R u126 Z2391 126),Z4304,Z5441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15487 ok15487)
