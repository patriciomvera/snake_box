import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 8412553052910864777244) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 9371954898024021098554) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 122056528871456) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 327691) (lf 1302673) (lf 1302673)) (node (lf 3557187619) (lf 1008908577555300392) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 8486457149184428113996) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783975) (lf 127556637229126) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942551) (lf 12483387450) (lf 14563942551) (lf 14563942551)) (node (lf 106115691405487) (lf 1026926274868150316) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621381278) (lf 1144040757645852758) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3285391) (lf 1071957876316946452) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 139647037456470) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 1026932871938015284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 101166881873968) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 112160655638556) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085573325) (lf 8412670166292385923136) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 11140628518) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 126453166161964) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 1008918473160097832) (lf 12819308695) (lf 12819308695)) (node (lf 15101272265) (lf 8486529206778466173004) (lf 15101272265) (lf 15101272265)) (node (lf 1040507) (lf 7453151215494289850380) (lf 1040507) (lf 1040507))) (node (node (lf 10671595675) (lf 1008916274136809483) (lf 10671595675) (lf 10671595675)) (node (lf 1581121) (lf 1026937269984591916) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 9150639026026098540640) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178773) (lf 828750302701420570) (lf 3178773) (lf 3178773))) (node (node (lf 12953329823) (lf 15436144742) (lf 12953329823) (lf 12953329823)) (node (lf 127557309112518) (lf 126450683002932) (lf 127557309112518) (lf 127557309112518)) (node (lf 8781695141208057757862) (lf 108861046964236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260747) (lf 936849888971980842) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 918820090991050763) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786243596) (lf 9150593952646429409308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 9372062987713613070400) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 130853293113386) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 116557561364532) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 1053965465221333032) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1144030862041071700) (lf 1810525) (lf 1810525)) (node (lf 1810621) (lf 7010528436916257636364) (lf 1810621) (lf 1810621))) (node (node (lf 88521223397525) (lf 13691314252) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1035953265466703916) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 139653681234026) (lf 6913024067) (lf 6913024067)) (node (lf 3211553) (lf 8560199061995336056858) (lf 3211553) (lf 3211553))) (node (node (lf 2886000675) (lf 1144050653854679160) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 15704342580) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 87970996813846) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 972881985465417790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 9328492584) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 112155286667304) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 13422477384) (lf 119311307530389) (lf 119311307530389)) (node (lf 958565) (lf 15570763880) (lf 958565) (lf 958565))) (node (node (lf 117108525670547) (lf 900822189115768890) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844155546) (lf 116553870114860) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832738461) (lf 9371999948313946046548) (lf 14832738461) (lf 14832738461)) (node (lf 1153061708849987774) (lf 8781343814799604269076) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8117414157133615890572) (lf 14228217940) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 12482723892) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 16443441240) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211569) (lf 828759099465662500) (lf 3211569) (lf 3211569))) (node (node (lf 55528894308389) (lf 85767678689308) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062970472298815690) (lf 9371864826031473524794) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 109412288176133265261609002) (lf 93468823470106) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 972891874627551300) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 10920940892388331929636) (lf 7822284264148849655836) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972619) (lf 128655343566906) (lf 14966972619) (lf 14966972619)) (node (lf 7315693645) (lf 96768029491236) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 139647037456424) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 918839882200645672) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 9371900864724097204300) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440295513) (lf 122059347443786) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14564139157) (lf 1144016569262653498) (lf 14564139157) (lf 14564139157)) (node (lf 12953575583) (lf 918844280247222316) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 16643981398) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 7969930269934786052116) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1117004865827602484) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 130854232694894) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 891813892429758502) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 102263641554955) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 8412670146501176623132) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 1008911876090413120) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 118758396592166) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805715085) (lf 360459) (lf 10805715085) (lf 10805715085)) (node (lf 12819259543) (lf 116554004594728) (lf 12819259543) (lf 12819259543)) (node (lf 14967087259) (lf 126457528238156) (lf 14967087259) (lf 14967087259)) (node (lf 1007709) (lf 6493929530858903093260) (lf 1007709) (lf 1007709))) (node (node (lf 12550660251) (lf 13422362631) (lf 12550660251) (lf 12550660251)) (node (lf 175926222913568) (lf 1144030862041055276) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345441489) (lf 9372063005305799114848) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277079) (lf 7453232287984164061210) (lf 3277079) (lf 3277079))) (node (node (lf 15100813469) (lf 1117019160754192486) (lf 15100813469) (lf 15100813469)) (node (lf 12175202411205714526218) (lf 139646433148980) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1908841) (lf 122055186694156) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 855785096081817648) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 85767678558219) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 9371972895929856196636) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 8633995070778330677320) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 108863462883376) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 125353654517812) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 1117018059967332392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 9150593983432754987092) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 7453277316283856453644) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 103914386186389) (lf 116554004594699) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 1144039658134208556) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 9396248588) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 828759099197227040) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 954848888546983964) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 17046683700) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 96767089967126) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440993) (lf 122058139484228) (lf 3440993) (lf 3440993)))) (node (node (node (lf 81000834017446539126980612) (lf 105557411561483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 360488) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 123158724870216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007269) (lf 114361960628286) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 954865381221548043) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 426028) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001951) (lf 1026943867054456918) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249067233) (lf 8781370836397368541204) (lf 17249067233) (lf 17249067233))) (node (node (lf 2080595991) (lf 1144030862041055243) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 1008911876090232884) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 792710508485935116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 8191147092427720228900) (lf 3473717) (lf 3473717))) (node (node (lf 125355399856260) (lf 10469343260) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464460) (lf 8486457139288823463994) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407546245323) (lf 114359544709146) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539307) (lf 8191327255104513048646) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 7822320292945868685340) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 139650460008506) (lf 16040845519) (lf 16040845519)) (node (lf 15906726093) (lf 108862657576996) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695879) (lf 102258474057739) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703204) (lf 1026926274868150312) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 1117004865827684428) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988130267224) (lf 130855843250256) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 118759605059732) (lf 12886007872) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819325103) (lf 13422362668) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517712) (lf 8634103170363527299168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 6493992586751244533782) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 1117015862219309152) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 1026937269984591924) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643239) (lf 84671790792716) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 7674737338654227218470) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 1105931) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1008892084881113116) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 123158187999296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1144045712428351662) (lf 96768432144426) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027071633) (lf 102263641554996) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287270054) (lf 14227767336) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14967005339) (lf 136353133035596) (lf 14967005339) (lf 14967005339)) (node (lf 2105581) (lf 7453178237092054122508) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 1117002667811340360) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 704556) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 9371999957110039068772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244315) (lf 7453277323980437848090) (lf 3244315) (lf 3244315))) (node (node (lf 12953329809) (lf 15704342539) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 1117015860944044084) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500755017) (lf 12349243412) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 972878686393663536) (lf 3473749) (lf 3473749)))) (node (node (node (lf 106507) (lf 10470088732) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 128653330300956) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 8265096218100487585864) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 127555160834096) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122323) (lf 1105972) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559963) (lf 1117021358502264872) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810645) (lf 125358553464916) (lf 1810645) (lf 1810645)) (node (lf 141304358953183) (lf 936849886958714892) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 103914654638221) (lf 1008922874092453972) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734143692867) (lf 1144042956669141036) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 16443015204) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 999900283084193824) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 1053928081825529884) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947084) (lf 864793388808405050) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 111060741341206) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391845) (lf 936859785516154954) (lf 3391845) (lf 3391845)))) (node (node (node (lf 702640716170477700) (lf 116553870016523) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105564995960976) (lf 112155286732840) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106488855) (lf 9150611991234194735176) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 13556596804) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 102263910219834) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956091) (lf 918836583665713196) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382309134366) (lf 1117015860944044118) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17248821441) (lf 6494019607249497178132) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596055) (lf 125351037157387) (lf 6375596055) (lf 6375596055)) (node (lf 113812943986883) (lf 1144019866924613684) (lf 113812943986883) (lf 113812943986883)) (node (lf 1099008067021611234) (lf 936825696562053132) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3391803) (lf 936849888569327652) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 918820090991247388) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 9371900854828492554298) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 96767761055776) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391859) (lf 8781695132953935151192) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 102816082649251) (lf 7822338307344378200092) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750395977) (lf 8633995066380284166208) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324327) (lf 93469628776486) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 5771722763) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308723) (lf 954873077803057192) (lf 12819308723) (lf 12819308723)) (node (lf 136903762026697) (lf 8634085144969901506636) (lf 136903762026697) (lf 136903762026697)) (node (lf 9445854497302812360888) (lf 130856782774366) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85231410240267290920763402) (lf 1144019867529101376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866527) (lf 13690830892) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025212121) (lf 8634112177562782056544) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 8781541974282720559126) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207516225552) (lf 15301959780) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128107132035271) (lf 1117009263874179124) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805726941383) (lf 93467883945996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457353) (lf 828759099868315690) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 85764859985931) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 1144000075715493916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 128655746220096) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 108863060230186) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 109955995041803) (lf 1812111379) (lf 1812111379)) (node (lf 1107989973884518550) (lf 128649974693928) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122060556353690) (lf 1035944469373567060) (lf 122060556353690) (lf 122060556353690)) (node (lf 2007261) (lf 828752500785184780) (lf 2007261) (lf 2007261))) (node (node (lf 10478164982626875818004) (lf 112155958018059) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933595545760) (lf 1035951066443415596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 136354877866086) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 7453340374375221149722) (lf 3440925) (lf 3440925))) (node (node (lf 8265006124671624773776) (lf 16644137080) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893198019) (lf 1117018059967332404) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 118757188632596) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408215) (lf 7969849220534656024624) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155211) (lf 1116978478823964700) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 139648446742556) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 9150539933640156676168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 13289062470) (lf 1859763) (lf 1859763))) (node (node (lf 10182836931262867980292) (lf 136348770959412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 102258474123308) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 126458065109076) (lf 15101305037) (lf 15101305037)) (node (lf 140204310257855) (lf 8191264172823892541452) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117288054694580748428) (lf 1053958870097805396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042054213) (lf 918836583665713204) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264549) (lf 2007108) (lf 57731139264549) (lf 57731139264549)) (node (lf 3440941) (lf 7010528450110397169700) (lf 3440941) (lf 3440941))) (node (node (lf 29140078338083) (lf 837755296490553372) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912724082829) (lf 109963645616186) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030211084331) (lf 127553416003606) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539301) (lf 1071975470918910040) (lf 3539301) (lf 3539301)))) (node (node (node (lf 647185) (lf 125353654517800) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 426024) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511405016791359471638) (lf 136352864600136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 15570108484) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805764245) (lf 1035930178205564986) (lf 10805764245) (lf 10805764245)) (node (lf 11732417495893935505438) (lf 900825483422728236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202833862863) (lf 15301640278) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195139) (lf 101165002424340) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 704523) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 13422362676) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1099008067021611172) (lf 792723702625468452) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3522875) (lf 8560145024297365651492) (lf 3522875) (lf 3522875))) (node (node (lf 11745419427) (lf 1035913683047710748) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 8412724206189379584058) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690218) (lf 108862389141536) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 8633913981795782049820) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 8634103149472806371386) (lf 14966989007) (lf 14966989007)) (node (lf 7315742821) (lf 127554087092256) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 1138728) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 1053944574500093992) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 8634031101774372962380) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089207) (lf 130855172161606) (lf 2089207) (lf 2089207))) (node (node (lf 14564139159) (lf 1116994971229945914) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405471) (lf 1053947873035026476) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 15704342614) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 139646433148939) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1035940071326974004) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 101166881923120) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 7305676356389798494246) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1053944579064422538) (lf 9150503880653881835548) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123709085573321) (lf 8634031095177303195712) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485231) (lf 108862791794726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604689) (lf 128649974349831) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 1026932871938015272) (lf 16577454265) (lf 16577454265)) (node (lf 16711950553) (lf 125358016593996) (lf 16711950553) (lf 16711950553)) (node (lf 1007723) (lf 8781316788803793485836) (lf 1007723) (lf 1007723))) (node (node (lf 102814874558611) (lf 1026930675263766600) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 1035944469373550636) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 9371999954911015813216) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 7453205266386399789082) (lf 3227925) (lf 3227925))) (node (node (lf 15100813471) (lf 15435874315) (lf 15100813471) (lf 15100813471)) (node (lf 127557845983430) (lf 128649974693940) (lf 127557845983430) (lf 127557845983430)) (node (lf 9076843046387410583718) (lf 111060070252556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293515) (lf 972878685991010346) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 954848888546885643) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 8486529180390187106332) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 7822338331533634011208) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 12349472816) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 9060401204) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 15033172008) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 8412724220483030745172) (lf 6510321749) (lf 6510321749)) (node (lf 1153055660864929980) (lf 7453250294686092181516) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 88521223397517) (lf 13690830859) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1053967664244621356) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 9372063010803357253738) (lf 6913024035) (lf 6913024035)) (node (lf 3244321) (lf 8560027928508030550048) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 1144050654123114616) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 1117021358502264884) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608659657) (lf 90170020102166) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342687) (lf 108863999754308) (lf 3342687) (lf 3342687)))) (node (node (node (lf 42334217805837) (lf 3489988619) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 116553870049320) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 1117002666804428872) (lf 121510599237781) (lf 121510599237781)) (node (lf 958549) (lf 15973417070) (lf 958549) (lf 958549))) (node (node (lf 10537312389) (lf 900822184887795723) (lf 10537312389) (lf 10537312389)) (node (lf 846779546229620890) (lf 5771788332) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 136353669906516) (lf 1826911) (lf 1826911)) (node (lf 1153061708313116862) (lf 6272613642368306118676) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2214846487) (lf 1117009264881107028) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 1116994970222805044) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 16443490398) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 7010555471708161441828) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 1008892084880769052) (lf 55528894341157) (lf 55528894341157)) (node (lf 990906280989769868) (lf 954865381355978810) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 109412288176133265261412394) (lf 12349292570) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391851) (lf 1044953867785797700) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058085924) (lf 105563585773596) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16040714443) (lf 9150639005135377612858) (lf 16040714443) (lf 16040714443)) (node (lf 7315693613) (lf 12349374500) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 139646432772107) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 954868679756480552) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 1026932871938097228) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 118761215164496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139169) (lf 105562176667712) (lf 14564139169) (lf 14564139169)) (node (lf 17114341567) (lf 954873077803057196) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 17046683734) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 8781695095570539806740) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293663) (lf 15033171979) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852103) (lf 1144026463994478644) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 1044953869060997208) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 999900283486847014) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487435) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 116558702215196) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 12885606464) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144045712696983726) (lf 122056931524646) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879456909) (lf 1138732) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 1008922871206674472) (lf 12819161239) (lf 12819161239)) (node (lf 14832787611) (lf 128656551526476) (lf 14832787611) (lf 14832787611)) (node (lf 893021) (lf 7453160222693544607756) (lf 893021) (lf 893021))) (node (node (lf 12550627475) (lf 13422878792) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 123151745466412) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622460577) (lf 126459138850916) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 828755800259641370) (lf 3293463) (lf 3293463))) (node (node (lf 106113677893777) (lf 1144040758250029158) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 1026943867054456884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755045) (lf 82473304375316) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 101166881472560) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 1008892084880637963) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 8634112140179386712092) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 112163608428616) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 111062486171696) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 126452897726516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 1144039658134208552) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 9371954912317672259668) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529086) (lf 101164465553420) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103914386186381) (lf 116557561380948) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 15435874348) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 16442900502) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 101165807730720) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 85767678656540) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162629) (lf 1144050653250650164) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 12349259798) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490145) (lf 130854232637508) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112709673787525) (lf 105562444922920) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622121) (lf 136347495268392) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269854716052) (lf 9150593976835685220424) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2007253) (lf 118760007204926) (lf 2007253) (lf 2007253))) (node (node (lf 954848892909928580) (lf 954865384912748602) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559197) (lf 136347495333932) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701855) (lf 1035951066443415638) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067201) (lf 6272631656766815633428) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228112411) (lf 123154362794070) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1026926274868150324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304034852) (lf 101164466003980) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506485) (lf 8560081973902582349860) (lf 3506485) (lf 3506485))) (node (node (lf 125355399856260) (lf 1144000075715149852) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472298815628) (lf 8634031091878768312378) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 131407546245291) (lf 90170691190816) (lf 131407546245291) (lf 131407546245291)) (node (lf 3285391) (lf 8781623065464292442182) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 8265042150715703230492) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 9372062984415078187066) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 114360215797796) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 109960223064108) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 1053947873035026472) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709622493385) (lf 1144026463994560588) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956185305) (lf 122060286967896) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118759605141654) (lf 12885426187) (lf 118759605141654) (lf 118759605141654)) (node (lf 12819325087) (lf 954875276826345516) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517664) (lf 125359358771296) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326221) (lf 8191102048734865047574) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293649) (lf 1035953267949748324) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874309) (lf 1035944469373550644) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777095) (lf 87970325725196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 8781541983078813581350) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 136348502523915) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 1026906483659030556) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322190992) (lf 9371954901322555981888) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007735) (lf 12349423658) (lf 1007735) (lf 1007735))) (node (node (lf 14027202705) (lf 102263909990452) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287270038) (lf 1144030862041055272) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14966939803) (lf 139651667968076) (lf 14966939803) (lf 14966939803)) (node (lf 2105565) (lf 6272613637970259607564) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 1144024265575612488) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 136347495612460) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 136354743648356) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277083) (lf 7969786158045244817434) (lf 3277083) (lf 3277083))) (node (node (lf 15100813457) (lf 15704612970) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 1144037459110920244) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 9932668948) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 999900284157935664) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 10469212171) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9150638988642703196188) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 8412670170690432434248) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 130853695766576) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465157) (lf 425995) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916399583387) (lf 1144042956669141032) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810637) (lf 9150611997831264501844) (lf 1810637) (lf 1810637)) (node (lf 141304358887647) (lf 972878683977744396) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 121506840682637) (lf 1026937272333533268) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 16643981356) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442819) (lf 16443031590) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 8191246169420499304480) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 10469310492) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939107644646129676) (lf 8265006138411358617658) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080077512) (lf 114359276273686) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424613) (lf 1071971072872398928) (lf 3424613) (lf 3424613)))) (node (node (node (lf 918813498284261508) (lf 9060401192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12886352046) (lf 116553870114856) (lf 12886352046) (lf 12886352046)) (node (lf 52232641372183) (lf 126457259802696) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 13959299140) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 1008908580172857402) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956079) (lf 1053944574500093996) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321423) (lf 1144037459110920278) (lf 15101321423) (lf 15101321423)) (node (lf 1157564758855778496) (lf 828759098391920660) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 6375858207) (lf 125353654517846) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 954873077803057204) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074085041039229092) (lf 972854493581082636) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 999900283352629284) (lf 3440955) (lf 3440955))) (node (node (lf 10846892702916925472774) (lf 954848888547082268) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302214727) (lf 1008908577555529786) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 12349341728) (lf 131407411765419) (lf 131407411765419)) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 8265060165114212745244) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750363153) (lf 112163071557696) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485287) (lf 96768163708966) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187857) (lf 123151745122315) (lf 1187857) (lf 1187857)) (node (lf 12416606375) (lf 109956934729768) (lf 12416606375) (lf 12416606375)) (node (lf 14564368585) (lf 123158993305676) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 130857453863016) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404098780955983101962) (lf 918844284206678088) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325167) (lf 1144026463994478636) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 126458870415456) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 8781623039076013375510) (lf 3260687) (lf 3260687))) (node (node (lf 10805829789) (lf 1117018061242564708) (lf 10805829789) (lf 10805829789)) (node (lf 128107668971721) (lf 1144030862041055284) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407143297191) (lf 96766418878476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 7010555475006696325162) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 85771235459100) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 8412724189696705167388) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 9150639008433912496192) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 111062083518506) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 112155286732811) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 704552) (lf 1581241) (lf 1581241)) (node (lf 122060556288154) (lf 1053958868151484500) (lf 122060556288154) (lf 122060556288154)) (node (lf 2007229) (lf 7010501415318493364236) (lf 2007229) (lf 2007229))) (node (node (lf 10478164982626875817996) (lf 112159514869836) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595480224) (lf 1053965465221333036) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 139653412798566) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 7453376403172240179226) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 15772278987) (lf 1144039658134208564) (lf 15772278987) (lf 15772278987)) (node (lf 57731139051561) (lf 122055723565076) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424599) (lf 8560262124484747264048) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1269899) (lf 1144000076319801372) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 9372062967922403770396) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 9371900862525073948744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 13960151120) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 139647037456436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 105557411659820) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 9371981933915436531796) (lf 15101304989) (lf 15101304989)) (node (lf 140203773386943) (lf 6272586620770541846548) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414157133615939732) (lf 14227767303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042086981) (lf 102260353220660) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 16443293766) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457325) (lf 7453250307880231714852) (lf 3457325) (lf 3457325))) (node (node (lf 29140078370853) (lf 900805692213264412) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871693) (lf 8412634134196832010298) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930564976683) (lf 87971265249306) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359079) (lf 1044957171689521246) (lf 3359079) (lf 3359079)))) (node (node (node (lf 81605370723245044590002182) (lf 126453166161960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12886352016) (lf 136347495333928) (lf 12886352016) (lf 12886352016)) (node (lf 103367511432038939215052822) (lf 139651399532616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114800375) (lf 114362497499206) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416376981) (lf 1053944576715079738) (lf 12416376981) (lf 12416376981)) (node (lf 11732696719620923834398) (lf 918839882200645676) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862815) (lf 1144039658134208598) (lf 140202833862815) (lf 140202833862815)) (node (lf 3219847) (lf 891813891221798932) (lf 3219847) (lf 3219847))) (node (node (lf 14966595743) (lf 1138774) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 1144024264971190324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 909817292937314340) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 8560181053094384680996) (lf 3211583) (lf 3211583))) (node (node (lf 15503515811) (lf 10469408796) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 8486511182484352008250) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458493610) (lf 111061412429856) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 102265050841116) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 125356808634426) (lf 16040730831) (lf 16040730831)) (node (lf 7315742797) (lf 91270471270436) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 136348502523944) (lf 1695889) (lf 1695889)) (node (lf 3959840787) (lf 12482723880) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348809) (lf 116561923440716) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023655) (lf 114362765934666) (lf 2023655) (lf 2023655))) (node (node (lf 12416458901) (lf 1144016568994218042) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117051) (lf 12885426220) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690051161) (lf 1117021358502264918) (lf 53332690051161) (lf 53332690051161)) (node (lf 3350935) (lf 8191246162823429537812) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 1026943867054456843) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 1053954470104891444) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 972874284790382640) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 8781415882289246978086) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 9371864809538799108124) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085556937) (lf 116561118134336) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 111061815083046) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 128649974349835) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 13690830888) (lf 12416508055) (lf 12416508055)) (node (lf 16711885001) (lf 9150611993433217990732) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 6051207673089068548108) (lf 1007675) (lf 1007675))) (node (node (lf 10537361555) (lf 1035937874518523976) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028272) (lf 1053958868151468076) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490593) (lf 136354475212896) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543))) (node (node (lf 10805813393) (lf 15436177510) (lf 10805813393) (lf 10805813393)) (node (lf 127557846040777) (lf 704564) (lf 127557846040777) (lf 127557846040777)) (node (lf 9076870068535266164902) (lf 114358605185036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391821) (lf 1071957877793341482) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 8634103132980131954716) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 104465416306736) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 5771788299) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1144037459110920232) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 8486511196778003169364) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 828759097855049740) (lf 2089087) (lf 2089087))) (node (node (lf 103914654638235) (lf 13691347020) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 15301640236) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 139654620758136) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 85764860084252) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 1144042956669141044) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 91269531746326) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375457) (lf 111063023042628) (lf 3375457) (lf 3375457)))) (node (node (node (lf 80999653353768227677749252) (lf 9328558120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 123151745122344) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269854716114) (lf 1144024264971305032) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 958517) (lf 108864402407486) (lf 958517) (lf 958517))) (node (node (lf 14295474325) (lf 918836587893719098) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 123151745187884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 139652204838996) (lf 53332690001999) (lf 53332690001999)) (node (lf 1148553160883421374) (lf 828750302298767380) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 1144016568389681204) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 16443572328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 7305703376888051138596) (lf 3391797) (lf 3391797))) (node (node (lf 11074289796) (lf 1035913683047645212) (lf 11074289796) (lf 11074289796)) (node (lf 1062963875027697804) (lf 8265096210403906191418) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 109412288167125515646877738) (lf 10335322138) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 8781560015069509140550) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 1333122667527872548) (lf 9150449837458353291292) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 14966972615) (lf 9371999934020294885434) (lf 14966972615) (lf 14966972615)) (node (lf 7315497005) (lf 104464611000356) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 139647305891880) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 105558888153128) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1053954470104973388) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583272) (lf 122059750096976) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101165808402580) (lf 1026926277485690944) (lf 101165808402580) (lf 101165808402580)) (node (lf 140200686117039) (lf 109956934729772) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332555800609) (lf 1144050653250650198) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 8191075027137100775446) (lf 3178765) (lf 3178765))) (node (node (lf 35736342732817) (lf 15033524320) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874311) (lf 116554004594740) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 81373255860236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 8191210143922015158310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 112159246352395) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322191048) (lf 8412724209487914467392) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1076488969238724782) (lf 127554489745446) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14026940557) (lf 139647037456428) (lf 14026940557) (lf 14026940557)) (node (lf 16577454231) (lf 1026937269984591912) (lf 16577454231) (lf 16577454231)) (node (lf 14832722075) (lf 9150639015030982262860) (lf 14832722075) (lf 14832722075)) (node (lf 1711434936395595868) (lf 6272586616372495335436) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6862900449933387776138) (lf 13422362635) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691323553) (lf 125351037157420) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005191888) (lf 128658162139236) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326231) (lf 7453250302382673575962) (lf 3326231) (lf 3326231))) (node (node (lf 123705863938193) (lf 1144040758518464614) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175328513094859710474) (lf 1053965465221333044) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 57731273498697) (lf 87970862596116) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 891813893100847152) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 1026906483658555403) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 126454307012636) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 9150503904843137646664) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 114361021104176) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 126453166161972) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 15435874344) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 8486529211176512684116) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 891813890684928012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 121506572230797) (lf 1008922873824018516) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 15704342572) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 16442982432) (lf 15772475619) (lf 15772475619)) (node (lf 3408169) (lf 891813892027105312) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 1008892084880736284) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 7527136375461634375738) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 10066886678) (lf 128108541542600) (lf 128108541542600)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479126669) (lf 109960223064104) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605737) (lf 139646432804904) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 8486529204579442917448) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 127556100358206) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 102263641784378) (lf 1237015) (lf 1237015)) (node (lf 105565801365660) (lf 139646432870444) (lf 105565801365660) (lf 105565801365660)) (node (lf 12913153249393488019486) (lf 1053965465221333078) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17249018081) (lf 6493992585651732906004) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596059) (lf 123151745466379) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 12885426228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425509) (lf 909804098797781004) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522869) (lf 891813892295540772) (lf 3522869) (lf 3522869))) (node (node (lf 125355399856260) (lf 837755296490618908) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 116560715481146) (lf 5436465223) (lf 5436465223)) (node (lf 130307900137643) (lf 91270202834976) (lf 130307900137643) (lf 130307900137643)) (node (lf 3482023) (lf 8781695123058330501190) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 8412616103305648078876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 109964048269376) (lf 1712209) (lf 1712209)) (node (lf 130307833233612) (lf 118758262374436) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1695903) (lf 112155286667275) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 12885426216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930389) (lf 8412724216084984234060) (lf 136904298930389) (lf 136904298930389)) (node (lf 136904835801273) (lf 127557845188696) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118759605141652) (lf 12886040640) (lf 118759605141652) (lf 118759605141652)) (node (lf 17114325179) (lf 1008918473160097836) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600452128) (lf 9150612004428334268512) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383))) (node (node (lf 10625612834976808796176) (lf 15301927012) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12101532535098593321030) (lf 1053958868151468084) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407277777063) (lf 90169349013516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 8781559997477323096102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 85770966990876) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 1035913683047989276) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322158224) (lf 125357211287616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 104465013653546) (lf 974947) (lf 974947))) (node (node (lf 936845490254913676) (lf 105562444922932) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1107986675349635222) (lf 123151745466408) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14161633435) (lf 1008922871206690900) (lf 14161633435) (lf 14161633435)) (node (lf 2105533) (lf 828750301761896460) (lf 2105533) (lf 2105533))) (node (node (lf 15944730714125) (lf 954875280248963148) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 139646433148972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746397715736690848) (lf 139653278580836) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293467) (lf 891813891624452122) (lf 3293467) (lf 3293467))) (node (node (lf 15101075617) (lf 16644104312) (lf 15101075617) (lf 15101075617)) (node (lf 129206375243971) (lf 1035953265466703924) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273269289) (lf 108861583835156) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539285) (lf 1044936280431722544) (lf 3539285) (lf 3539285)))) (node (node (node (lf 352267) (lf 10470121500) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 9371999917527620468764) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 8634031099575349706824) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023603) (lf 12752191550) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1138740) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 16643981352) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810589) (lf 9371972926716181774420) (lf 1810589) (lf 1810589)) (node (lf 141304358756543) (lf 1071957875780075532) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103914386137229) (lf 1026937269984591883) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 17046683692) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 16443113520) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 8781695102167609573408) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 1144000075715117084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 105565599039546) (lf 121510062301387) (lf 121510062301387)) (node (lf 1925227) (lf 118757322850326) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 999917876880851032) (lf 3457381) (lf 3457381)))) (node (node (node (lf 918820095555379338) (lf 5771689995) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879694480) (lf 5771788328) (lf 11879694480) (lf 11879694480)) (node (lf 103367511432038939215151174) (lf 128656283091016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 14496235588) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237139) (lf 1026922978950807610) (lf 1237139) (lf 1237139)) (node (lf 69823350956063) (lf 12482723884) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114603743) (lf 1035953265466703958) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 7969786154746709934100) (lf 3162371) (lf 3162371))) (node (node (lf 10805829787) (lf 704519) (lf 10805829787) (lf 10805829787)) (node (lf 127007486189767) (lf 109956934729780) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099005867797004452) (lf 1044912087619141644) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473723) (lf 1044936279626416164) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 1008892084880834588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1026922976333447226) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 104464342564896) (lf 129207851638955) (lf 129207851638955)) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 8412634117704157593628) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396576851988690042896) (lf 954868679890862144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407411994831) (lf 12349390886) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 125351036813323) (lf 2214731789) (lf 2214731789)) (node (lf 12416606359) (lf 13422362664) (lf 12416606359) (lf 12416606359)) (node (lf 16711885013) (lf 9150593979034708475980) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 6272559594774731063308) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10404224882845128286218) (lf 954873077803057163) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325151) (lf 116554004594732) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179345) (lf 9150621011627589025888) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 8781695096670051434518) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910173) (lf 1144039658738401380) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044953874766045382) (lf 123151745466420) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870068535266394310) (lf 12349177868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 7969786166841337839658) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 85770967089180) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 8634085118581622439964) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839151123) (lf 136352327729216) (lf 5839151123) (lf 5839151123)) (node (lf 1007699) (lf 114360618450986) (lf 1007699) (lf 1007699))) (node (node (lf 5570224147) (lf 116557292929076) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 139646433148968) (lf 16711688377) (lf 16711688377)) (node (lf 120960373571738) (lf 14227783764) (lf 120960373571738) (lf 120960373571738)) (node (lf 1941725) (lf 7305658327697637818380) (lf 1941725) (lf 1941725))) (node (node (lf 10478164980977407000588) (lf 1008918473160097803) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933327044768) (lf 15033172012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181475939) (lf 9372063008604333998182) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 7969903251635556663322) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 17046683659) (lf 2885984291) (lf 2885984291)) (node (lf 15772246211) (lf 15435874356) (lf 15772246211) (lf 15772246211)) (node (lf 66527500509225) (lf 127553281785876) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490135) (lf 8781695110963702595632) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1400971) (lf 1144000075715018763) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 3490021416) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 1026930672914841672) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1108019663920054450) (lf 14497022040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537312403) (lf 139646432870411) (lf 10537312403) (lf 10537312403)) (node (lf 855787295844221098) (lf 109955995041836) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832804045) (lf 128657088397396) (lf 14832804045) (lf 14832804045)) (node (lf 1153061708850118878) (lf 828747003763834900) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8117414157133615939724) (lf 14228185172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042021381) (lf 1026922976333217844) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430971941) (lf 16443326538) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506477) (lf 8191120070829955956772) (lf 3506477) (lf 3506477))) (node (node (lf 55528357437477) (lf 918820090991181852) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301325) (lf 8633995063081749282874) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076604459) (lf 90170288537626) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 1071978769453793374) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1187979) (lf 327687) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 139646432870440) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8265096220299510841420) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 118760544075846) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860629) (lf 12483354682) (lf 14563860629) (lf 14563860629)) (node (lf 11732696719070832476190) (lf 954868679756480556) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114587343) (lf 15435874390) (lf 17114587343) (lf 17114587343)) (node (lf 3227907) (lf 936849887495585812) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 136348502523990) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 954875276826345524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273482311) (lf 972867687720615972) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277119) (lf 8560262117887677497380) (lf 3277119) (lf 3277119))) (node (node (lf 15503581351) (lf 1116978477548339228) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 123157785346106) (lf 7449862223) (lf 7449862223)) (node (lf 1062978719843958954) (lf 114359947362336) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 57727649128485) (lf 7527136358968959959068) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893198023) (lf 126456320278586) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 93469494558756) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 136348770959400) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 1116994970222805032) (lf 1532083) (lf 1532083)) (node (lf 66526963769431) (lf 9150539935839179931724) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 118760812511306) (lf 2039929) (lf 2039929))) (node (node (lf 14563942549) (lf 1144016568389681163) (lf 14563942549) (lf 14563942549)) (node (lf 12953575599) (lf 1116998268757737516) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018385) (lf 1144042956669141078) (lf 53332690018385) (lf 53332690018385)) (node (lf 3449251) (lf 8560181044298291658772) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 1053965465221333003) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 13690830900) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 134705745166440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 7305703377987562766374) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 85770966892555) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 8265096193911231774748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724066449) (lf 9150539929242110165056) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773452463) (lf 114360350015526) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 1105964) (lf 5436219409) (lf 5436219409)) (node (lf 12819259559) (lf 1144026463994478632) (lf 12819259559) (lf 12819259559)) (node (lf 1117015867454554312) (lf 9371972922318135263308) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007725) (lf 6272568601973985820684) (lf 1007725) (lf 1007725))) (node (node (lf 12550643867) (lf 1053952273028038728) (lf 12550643867) (lf 12550643867)) (node (lf 175926223028256) (lf 14227767340) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 139653010145376) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 7453223280784909303834) (lf 3227927) (lf 3227927))) (node (node (lf 12953329821) (lf 1117019160485757030) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 136347495612468) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 118756651761676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 8781541985277836836906) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 85770967367708) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 125354795368476) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 8412634141893413404744) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 11811717168) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 9328836660) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 15301640232) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 123159530176596) (lf 6510321693) (lf 6510321693)) (node (lf 69826438225983) (lf 7010555458514021908492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 116557292945492) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1117018059967332396) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 16442818572) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 8191102054232423186464) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 918820090991149084) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 16643981364) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899593) (lf 93468555034646) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 114361557975108) (lf 3408225) (lf 3408225)))) (node (node (node (lf 81000833945388945089052676) (lf 102263909990440) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 125351036813352) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 8634085142770878251080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 111063425695806) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 954865384644313146) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 128649974415404) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 9372062998708729348180) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067257) (lf 7453205263087864905748) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375612447) (lf 1144030862645379156) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 954868679756480564) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678058756990325784612) (lf 765688910721662988) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 7969786163542802956324) (lf 3424565) (lf 3424565))) (node (node (lf 15302172834) (lf 1053928081825562652) (lf 15302172834) (lf 15302172834)) (node (lf 8707854109071898132620) (lf 8412670162993851039802) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176132714901618730) (lf 111061009776666) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457387) (lf 8560226107782356140102) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 136351925076026) (lf 16040714439) (lf 16040714439)) (node (lf 15906726117) (lf 11006410788) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433735) (lf 3490021387) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1008911876090232872) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 13690912844) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 127557308317776) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118757994446996) (lf 1035933476740448320) (lf 118757994446996) (lf 118757994446996)) (node (lf 140200686117023) (lf 1053952271081603116) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332287299617) (lf 8486529217773582450784) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 6272631657866327261206) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777233) (lf 1117015861950873696) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745223) (lf 1008922871206674484) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608643271) (lf 82472767504396) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178821) (lf 7453376409769309945894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 116557292929035) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 9371900838335818137628) (lf 59926403964965) (lf 59926403964965)) (node (lf 8265082710607389065360) (lf 8634085138372831739968) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144045712696787118) (lf 130853024677926) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 11879587985) (lf 139646432804875) (lf 11879587985) (lf 11879587985)) (node (lf 855785096216887446) (lf 1053958868151468072) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14967005387) (lf 9371999943915899535436) (lf 14967005387) (lf 14967005387)) (node (lf 2105589) (lf 828747003226963980) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 13422911560) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 128649974693932) (lf 106115557171377) (lf 106115557171377)) (node (lf 8302034753247350751392) (lf 9150639028225121796196) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195163) (lf 828759098794573850) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454621) (lf 15704580202) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893214411) (lf 15033172020) (lf 13893214411) (lf 13893214411)) (node (lf 57731273498665) (lf 91269397528596) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 909828291610361904) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 1053928081825431563) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 9371981903129110954012) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 954873077937373256) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 118759067680816) (lf 2007219) (lf 2007219))) (node (node (lf 46731190509587) (lf 425991) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559979) (lf 15704342568) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843421) (lf 8634103163766457532500) (lf 1843421) (lf 1843421)) (node (lf 14093884496544365527102) (lf 909828289194442764) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 103914654638229) (lf 1008922871206674443) (lf 103914654638229) (lf 103914654638229)) (node (lf 1017928978064261315) (lf 1117021358502264876) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504007363) (lf 10738425888) (lf 15504007363) (lf 15504007363)) (node (lf 3457321) (lf 936849888300892192) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 1026906483658653724) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162573) (lf 7822284280641524072506) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425608) (lf 108861718052886) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539297) (lf 999907981276201030) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112710479093893) (lf 116557292929064) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215841098488869093392) (lf 105557411659816) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 125357748158536) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 13288128580) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252017190627065862) (lf 102260353220619) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1564735) (lf 864793387331960876) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 15033172054) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249018049) (lf 8191102047635353419796) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112407) (lf 123154631229526) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 1116998268757737524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132901) (lf 936825696159399948) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359035) (lf 909828290805055524) (lf 3359035) (lf 3359035))) (node (node (lf 15302172804) (lf 900805692213329948) (lf 15302172804) (lf 15302172804)) (node (lf 6376005711) (lf 9150539925943575281722) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 93469226123296) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359091) (lf 8560262138778398425162) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 109961632350236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 7822338327135587500096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 116553870049291) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 1116998268757737512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272277) (lf 8486511192379956658252) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812360920) (lf 130856380121176) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269787) (lf 1116998269764829248) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 1053954470104891436) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944727638820388896) (lf 9371972933313251541088) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211535) (lf 999900282413105174) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164884652048) (lf 15301640203) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119311039013063) (lf 14227767348) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608413863) (lf 91268860657676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 8191327237512327004198) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 85770967023644) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 10469687324) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229187940496) (lf 126456722931776) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 11409063978) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 109960223064116) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287171734) (lf 126450683002920) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122060556353738) (lf 1026937269984608340) (lf 122060556353738) (lf 122060556353738)) (node (lf 2007277) (lf 7453205258689818394636) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 954875276826345483) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 1026943867054456876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746396616225063072) (lf 128658296356966) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391773) (lf 909828290133966874) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454609) (lf 16643981323) (lf 123708011454609) (lf 123708011454609)) (node (lf 15772262603) (lf 15301640244) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738633) (lf 114359142055956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359063) (lf 1071957878195994672) (lf 3359063) (lf 3359063)))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 116561655005256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 1507396) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122309) (lf 136348502523956) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276699) (lf 17046683688) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 8634112170965712289876) (lf 15101305045) (lf 15101305045)) (node (lf 140204310388927) (lf 7453376395475658784780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6936696433977169445004) (lf 1035944471588290644) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55530505183301) (lf 1144050653250650156) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 2007224) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 828755800930730020) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 85765396987932) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 9150449853951027707962) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030211084387) (lf 122055857782806) (lf 61030211084387) (lf 61030211084387)) (node (lf 3506533) (lf 1044953873154637912) (lf 3506533) (lf 3506533)))) (node (node (node (lf 918820095354028164) (lf 123151745089547) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564995960976) (lf 123151745187880) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151126) (lf 9150639012831959007304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 14898937924) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302679) (lf 1035930177937129530) (lf 1302679) (lf 1302679)) (node (lf 69823216705567) (lf 1144016568389681196) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321375) (lf 1053967664244621398) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 855785094202769428) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 1106006) (lf 10805829783) (lf 10805829783)) (node (lf 127007486173379) (lf 1008916274136809524) (lf 127007486173379) (lf 127007486173379)) (node (lf 1099008066820260004) (lf 101165808181280) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506491) (lf 1071957877390688292) (lf 3506491) (lf 3506491))) (node (node (lf 10847144907794593103878) (lf 1026906483658752028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 12482953274) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690250) (lf 10737975328) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 8633995046589074866204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858317001) (lf 8265096213702441074752) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407411994799) (lf 104464745218086) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 125353654517804) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 954875276826345512) (lf 12819308711) (lf 12819308711)) (node (lf 136904298930377) (lf 9371954907919625748556) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854496202495295672) (lf 828743704692031500) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008792731) (lf 109960223178824) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371810785588751483038) (lf 1008922871206674476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490649) (lf 128657893703776) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326223) (lf 6272613645666841002010) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954589) (lf 1144039659006836836) (lf 123705863954589) (lf 123705863954589)) (node (lf 118761216090310) (lf 125351037157428) (lf 118761216090310) (lf 118761216090310)) (node (lf 9076870068535266394278) (lf 9395798028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244363) (lf 891813892698193962) (lf 3244363) (lf 3244363)))) (node (node (node (lf 90169886736517) (lf 900805692213133323) (lf 90169886736517) (lf 90169886736517)) (node (lf 11068532857727317475340) (lf 123155772080156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1745107) (lf 139650862661696) (lf 1745107) (lf 1745107)) (node (lf 1007667) (lf 122057199960106) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 116553870114827) (lf 10403094675) (lf 10403094675)) (node (lf 2039993) (lf 1026943867054456872) (lf 2039993) (lf 2039993)) (node (lf 122059885199514) (lf 1117009263874195540) (lf 122059885199514) (lf 122059885199514)) (node (lf 1941693) (lf 828755799320117260) (lf 1941693) (lf 1941693))) (node (node (lf 10478164982626875768844) (lf 1026932874287022156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602263833815416992) (lf 1144037459110920236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 136355146301546) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 8191264180520473935898) (lf 3178785) (lf 3178785))) (node (node (lf 3422855203) (lf 17046790270) (lf 3422855203) (lf 3422855203)) (node (lf 8634004080183119200394) (lf 1144040757645852724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 84672461881366) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244383) (lf 104465953226814) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1663115) (lf 9060057128) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 105557411594280) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 1053952271081717832) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991349) (lf 14899675230) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 139647305891892) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844221082) (lf 112155286732844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832803997) (lf 9150639019429028773972) (lf 14832803997) (lf 14832803997)) (node (lf 1153061708850118846) (lf 7453178241490100633620) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8117414155484147122316) (lf 14227767307) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 1053944574500094004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 16443375696) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 8560054952304818077732) (lf 3522861) (lf 3522861))) (node (node (lf 29139809902597) (lf 954848888547016732) (lf 29139809902597) (lf 29139809902597)) (node (lf 130306155323533) (lf 112162668904506) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261609034) (lf 91269800181786) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342697) (lf 1071984267011932264) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1187975) (lf 1105960) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 954865381221548072) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 8412670172889455689804) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 122059079008326) (lf 2040055) (lf 2040055))) (node (node (lf 12416458903) (lf 12482723851) (lf 12416458903) (lf 12416458903)) (node (lf 12953575611) (lf 105558888153132) (lf 12953575611) (lf 12953575611)) (node (lf 17114587295) (lf 1117019159478976598) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 999900282278887444) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 136348770959446) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 1008918473160097844) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616135) (lf 1044925281758674980) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 8781695104366632828964) (lf 3309887) (lf 3309887))) (node (node (lf 1035923583015338118) (lf 1144000075715215388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 9150593969139103825978) (lf 14027448523) (lf 14027448523)) (node (lf 1071985919098699946) (lf 118757993938976) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p30492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca3d3c7cd0f4d1cee3e6873a8fc31fb43f347dd8fda1f723ccc7ed0f311f563f687d48dff206c37f47df90361f823edc81b0fb51e063c087de8f871e043e146f990121be2356c8170d59204640a86ac901b203435647f590261ab23f7c8110d59191e3fa86468dff1fbc323400b8dfe002a37ec6fd00151be637c800a8deb1bd400541f3808a07ca3c8c0bb00861e42859c66521651b3635086cca0b3017482c505180ba4142829c05d20a541163339044a05f199c817503f80ba40fa813c0b1204d01de02c807680e7016403945738cd215ca1dfc05f077d07fe02581fe844f0174113421f80ba087a110c05d0441088e02e8222a01f0174807422580ba089234bc6670d2d119e3358466a0270174809437b809a0dea038c05900e101d602c80748ae319a42b845798cd215e22bac6690ae915de334857688d719ac23544658cd61192234c66b08d11a6633386988d3b199c34e469b8cce1a6a096c05b02590df6026837c86ff01341bf5035868a40d287bc6e90d853b9e3a181949d6f184c3614ea18aa600aa3adc76902b31fb43ad415782b21b040ab47c18f8204cc0988ea08f833adc09a8ee6870301341c0477f8f821dfa19ec6b30d820cda19ac33d0d6a0cd2077c0b701dd43d60f0900c82ef05dc04c50f385760ce2808c05d2021435620685a68e37025486a407b8e3601ea878c4a10a6d43be05990ed88060262852d0a500d143ae12d82788e2b069c19f441d80f6107438a41f3849607ca3cec8090f3943a605590e4a1cf2b34567861915ad439602582570131438e042809704e94386133862ea1bf098431750dd8a5610d238fc71f00f5436e040809304e9436638a807aa1af0b1417e47038e0607d286ac0930c5d1fc640787f10c8d1fae17782b88efb1fac3be46fb801601ec37d86f88ea71f043a950d3812e10d23cbc7810f2d434619582788e6b1dfc3e08734a14b429403d50cf807643360e281e48e2f1c5c03d50cba17e0ca2864c0ab04e142b601e90ac842b0b1410a50c784b20c7a85cc65f217143161368328a1870bc419250c1903a1dc64078770a17f1ff43c350bd8d1a42ee35687fb101e20323a7c7ed0e9d1c2638487b2886f10dc28950b98cde1a323fec7ff0ff942de3de87cd10451eb640787aca16b199413f82928d9b19dc27386cca16709fc14850b1880a18ba40cc81b1032418a857c405013142b60e181e48edf19943b750ab810a18ba3b7c27f0edd1d1e3fb87468e33010c07740f3808601ec38c80f28edf0a4483682c88ec3206c3b747518cca0a443b2868c84df1d443b0826e8e1f2024387470b8e161b32854c65f0e16418a3a2c745214f20243a850a58e2a201c38650a3813e08c413750a193ca27e40f18a428e0b1e5c03d87050e3d1e4e3fb8792a13f0d0c239836ea13b1c3c3b0c8090ec1426e02f83ff01311c06380807a8e4f1fdc39347198e4e1fdc38c47018e021c6a84cc03b03c91e860f08ae88e531ccc39f47018e021ca4077479182d203ba397c8090e5d1cce40387908df7202438b400782361cbc39986fb0e021c5c3d0807b000e0ea284bc7330fd61e8284ac73f032d07be02e81eea12720743f1c80f0fc51d2612c871d815609d2381c74900f61c0c38e41ef84be088a0f3c1e7002607ba0f9c1c103e542460258263038607fa847c6731669423633786cb21173fec3455089802a00a40f250878d961c2e40c870b1017202c3564ffd8cde3ff2842c095063d420e33584dd08c941b6836876e839b07340e7865ca0af0bac27090568e131c24401508180da0faa831c66f20e11ea6831876e8ecb1fec383c80f0ec91bde3fe87070f0e0c9220ec6f70f52107283fc67906ca11d283ac0970a011456356851520ea203283ec67f0cce1bbc15e869aa0f71f2c3848789064d41e60e4802a83d300ec0f450778f5a41d640787c6a0e7064419350718d421b323b3c767064e1c1c3c3506f903241b640d8762a0d70a4c81bc6ad206e1d9a347c65f0d1d41a624283651fd51fce3f98646a0cf1ce43d7c7ff0f5d419633d86dea0c7206c3fc5061835e14da3d5c4750f561ede40d87b6a0bf0b7c170828d044141763ff8766a0b7138403681ad02b941660e982610441415e0d5806d02b9405e3259016a0ab0bac361505384be087a828c25d0441413e30983e0a09b1844825c4d3076e0f82824c511086f1ff43ff87c8885b10b40428436a08f19a42b886bd08c941163738698a087198c240843b08ad071e0e381c505c5410616f82e300ba071412f8220a07f071410f4379809a0de23cac795207b1fac394503b8116024401550398d5a1f4c81bc7ff102107260e381c90cb940d6026840706f140ce2088098a06313641f3502f8cfa1a72816c4d907d540ae03f808d03711a7e333869ea053199c33d869aa04f148c812c4030869408e13c9021812606e280fc25b0c614076290851b0d85406e3568325101a203c3c250198c9a405e175901589c21b0a809c5eb20230984111500f8396087a806c65f0d1a1594805c7fb0fa3203c3e850098476401e356875b0fda204a802c4d90d85400e06180c902b54006211842b01313ffe32f866f0d42168c2d385a90c2e3ff634686cb1ff71fe47fcc81b10313fde7fb8cc7090633ba7fbc487091a32f2221c441088600aa7fac65f0d1e18e41484ff38c0e2b3a345c65f0d15) (ReplayFast.packedGroup 6 0x2322759c53d0ac93ab602f805b09ea12ea74ec05d1d5a3a7409981351dc53a76756805900ba3a740988eb2a437136c0d7815ca2d3130c32f848d10221fbc3d99168a423017c02d84d12421486626287eea42f116490ac29324271db43da5211887e12f2907c00f0042079278fc6eb0dc11dd63f087749db71fd43ea85629d5b016402e805b1d5a3c7c09b8edaa2ab45542f0520d8d4a1f32905c9b30c0e22aa904c5b9110547a635291e8a40f266430189b2a3e31db48f85205886a0f9a901c1a70671480602c805b09b647fe0d4815ca3fb1c2422c51fb80b2016c07e810102ad47e6044807d04e947de8b687eea3eb465422b51f38d820cfa8f8c8050d1947be12e81cb03fd47b612b91e0a3d718d43208474846f199438387cd046e0a5a8f4c6070426202c3b082c6a3cf07440e9865ca3cb1ad4357828d23c719740e982e2a3c3070c0ff51df8a0247760408432a3b702cc21951d9813e028c6c951d782fe0b6409651d58cea1b2a8e9c0af23a305e404c51cf815e05ec04c51cd881e0dfa7fac3270f0a1e1c38387fd1fe9472e2db8c72a01716c42d58c6e903320643fc493fa0161a322b4c53d0ad1246e8e3809900b60b8a3c6c78d12360d6449f478d86b60d54491411982d202ec08c43ad8e1a1e341d651c98f9620428e3c05d04be02628e2c6110bf1470e37486dca383153c8dfc6850cb90dee203837aa37b0b6482951bb85de083c16e51b9863e0b5c885427b815601ca139c27b010609ca8dbd05d0f0d46d617f828705b946ce5e38a790b722eda8d8d1b1067d44ee177913aa36343bc29b51af8a7615928d6c43b08fe11628d4c43b235146ae3e58822a35311fc36684590f5e207a8d3c6ef0d85469626b8464a34702fc09651a1a30611928cfc43f2105467621f8464a337098481f5199815a10ca1bdc34506f5465e0568072a32b1ecc408519389a211aa8c8c603228d463e3d687d10ac6190422b518d89920d6c1e9518b887e11a28c4c12702bd461e269866f0a8e0edc25b85f70c2e138c36451858fea1f842f251838cae15c28c0c4e3097145c6241917108b145fe2a385f6a2fb06bc19c517b85de0b7a8bcc4d3076e12da8bbc4d522e545d63d684e70f8e14428b9c127097145c63d9916f90061a3a8b6c7af08b145ae337868ea2d31ff422c86370d1d459e2a58549005544fe263913ea2cb123422c80cd02c20fac0c484150a2d458e21f84b6a2c3194c25b515f8ce61a3c8aed0bf064d06b60d6819f0131456e06a813ca2b31d7c11f5157890645128aac7e10fe9454e1778326a2a31ce439e87fd229f1ab4319868ea29b42ec345514b84fe0b328a4c1c50441451e02b8055226d451685d868ea28744e439c51418db20b7a89fc05300a244f60c8813aa277062419c51398ffa1a3a89bc53d0bc944d6205862ca26701640548098a26300440f2505789c2415c175809900b20572897c4d30979443e01e81eaa1db02c4887479582f602c487643f5808611cc1fa879501e10be6123832305f144b62a685f6a257136c0b051299bf602746d1512784b64496202862c82fb05f4062812c8a6b1284297c5350d6614ba891c25904e944860b78718828302fc0ba8141025944063079100819304b406484b6a23f09d404b84309d431554750511d8806140288dc6830db90d261a483470cb94466200837aa22f02cc13c41838092060c04c5115865e1b0a889c6110bf944462a38570a2170c7c174910a82ef01240bb510f8a4606e2886c2c502d60462885c28705c50c0e1818098a1df09640c390eea067061c81951098c6218bc883c54d0bf91d060cb80670e1e1d02156c2ad05521972882c40d070140ce1339032a20710341bf51018a8e17f2388c7230e2143fe2068378a1fb09fc16350fb832e43e63a1872701dd4366859906d058d42a63c28324801740f400550a788e603c284ac79b212942961338630a13f071c0f2508d80360792814c34106d9408e20083809ffb1b6c280481b8c221b0a40bc7110e4e1c6240ac6ad10271e2c193480f8dce40a2137c243045206f41378216901b20443e58510856f429c3bd42af855e195415b400780ae001a404c05121491c0e02287028e171a84385421580aa08521fac3f5213d201e35090a88fff1a847fe47f7815e408a077c16301dd1dbe352876e8fe700f40f247ed8d4242322f3c6a30bcd178e35185e28bcb1a8c2f245e18d4617822efc6a30bbd159e33085668ad319842b4411980a60462034c05100d1085e02a82168237014c08d436d808e0db2032c05100c90eae02b83aa86d7011c1b5436f808e0dba08ec053023907de02281f683eb01140fa40f1808603c21d4c05707510eb602b83ac80cf014403342958cca0a52149c66505250a5e332829688b7198c22d445f8cc6117a22ec66308b91166331845885231994148468d8cbe1a32364c6a10d910b1e35282c6859b1a9416642cb8d4a0b2a164c6a505911a4632f869088af198c22b46cb8d421b2a367c6a10d9d15ae330856a8ac719842b145658cc215923f3c7ff0fe51eee3ff87ba8fa71ffc3e947cd901e20323d2c80f0f491d5e40787568e6f203c39b46fd8fee1bf2391c7f70e451e6e40390d88deb201c37a478d900e1e6a3c5c78d0f151de63c687788edb1e343b6475f8f1a1d7a39ec78d0e791f2e3e687ca8f7b1f343de47b38f9a)) (q (ReplayFast.packedGroup 6 0x90e40c90b8806f399495892d50092148c0898383012201fc2188e651b564ac496a8037009a35846ad83871ab100de3f983c10a46148428d8383011e01fc02680490082006c1c78e7d1baa37fc70a8e7502c600dc19786c3244a18441ef8e8704ea08846d383f31c9e090c04e92d710110cbe70a804b1c52023c1978e0f1c9d0e3e3f985230a42146c047804d071e384442f901d250a3924197c32f222d4a16025804d1c46383e100887e90bf0134708804b1c46023c03f801b0c220f7c13a82211b42392496b820110bd0e3e1c1808f00fe012c0248387071e38846e68df71c1e39e40dd847102c64b7436192250c260f7c73885cd04ea367c02b83f30af6391c04e820125094b7670786bf2596012c710808f00fe0b0443982790402391a3f9c01b0fe54b6e21f91a4a5b319ec34b4243809609141218e18a5af08ac1188e06a5ab4a3c4bb52b19cca36ac958851d0212397a958cdab25624b541c281091cad1c361f6804125b238dc02a824b0f361c3496b85d3012201fc00e800d0c2615bc03983bf1c1e367c738822d078a01a296cc08f0036088496bc60f0ba54b5696a8daa926b049c14382de8f1b1e3449a835712a54b560848e5aa56336ac02681091cb14a563419294a51b47ac2c45225812201fc1eb84309e0b489485a4f038862184c2e94e659cca26226dcc639052536ae0268dab1b724ac47814db9809a36ac78280491b7236ee1c192889b731474291810e9b6f024403f84309b5736ec0248dab1b6239949468dad021636e41c584711b6e148c4b5528d9b7601240c4810f251a1474962d2b11b6d4a361c18f17258939961c1809100fe140c4a08e65086a36da732c5031e2e399494652d3871239ca946c9410706024403f928d0212024403f8383128210d474552d18a7a180c2b252cf8a8a15ca728ce511c594b3642b8191122d4b2e2e985d1259315142bb495d811e01fc13a45a58e0e0a5a2d0c5a50ca216824a0c04d1282257472c52c781b611242534f9f9f3e08ac7d64711826e1c42962c4a7258710fc2688468a583137423452bf8cde1b2295cc3b70bed257678b895d1ccb1244242897c92bb25040268e7f106201246e784170836024404680411cfa04240858db51bf202dc0b185010e02012c0268e2304a2093c74186db1cc9250678b838b071a0e144da86910ff61eb44a0895d0986410c4bb4941a57210644a084dd07160e1473a810923154af61789062a577200c3e592b2a56f1fec956c70705214a960f090b2a45348a43484d93a54a364c09a8ddaa54b04dc0988d90a517078c305856a8e23019c38880da9e2f3c5c95692a50d2a4adc94592b9870a395a95bd2ad094a24aa95ac7ad0f8e4ace2618512a0ef41dc22f52a5857e4a94822c67b20894a7e174929ea473182c91c507f887641fa958c04d1b6a0e146d952478cfe0af492352af8876115a956d07d0cfe023c046804b00920afc34d8113055e0ad4373902b063e0b548dc52ab8402393a953d21f05213c5e15f8f16a51f01340248e931bae11c473f4f17a51e4a9c7ea804d1f9e012478b92a988e225da953c091011a4a9c3738500a54f0244046869b0cf614027eecfcf0b0e3f72952c08f011a012c02482af0cfe0ad49238287063d4a8e19292a18f162092728c2011ca14a7e26a812702b54a7682e87c8a53708147045299811e01fc13c529789aa1b0a94ac04b00920c5414382b8a51f129415f928ea527013402592918a8a168a947c09100fe4a3621a8e5aa517013472c5289812201fc21a52878096012418582ae85f3059417c5285848a1c0a941c6570cb60752940c4d502c149fe1a0838706d507d612881f4a4fb137c232527b8a9a17fa93cc6830dbd40561749014a4ef0d3432e41f7849607da93ac147234549ce01e8576a2bb45743485271a4da19720dbc1b7085214ca936c40b0bde0d341df47758dd219c4339866d12ee25ec67e84cf09ea1b8436e82ef06360c7418a86170c4a186c5fb80991a0649c43558775087e32f426584c924d91dd631c8635097212dc08b83a705921dd42ef5271899e19cc32f92710c0a323c21481b30a6549c631c86330c6a1ab440587790fbe0b242ef811724df0e9c25d526d991e28dc214926b835a49628dac2e7236949a63fd87d10ac5499e17386c2a4cb1a0436e52638ce21a2a811c3a320460e92930c6430529497e1ac925d8a7a158a92dc6370c72485a92cc4db0a653c7e341830b1e3d495e0bc91c6a4ab19bc34551a9898646a2929c6bf0d7a05740ad803900e5466e2a39101233617da928c3b707d148fe2a2923ea49f14fc2ef524d8c1607741368240a497125c8c9510780be01748834ee38cca3b8a924c67d248f1bbc34c52458fde417414852438dde127434d524189461a6a91fc5c30ae148f617786dea47708c475f523983ba15aa91bc275066d48d602f805b09aa12ea919d1c90a2546568ca91ac8017002c0775231836a0cfa917c1b5067148b63d98456a45713248a24edd8c2e1b2a74fcee51dba04cc74f4ead899e3ab2914c7fb0e0e42d2913c293244b1db4402868ea2d303348b4522389261192910c565243f1f543b4521b85d6016402d921aa43b03340af5037a0ba42ca7b1c5b30b72264a763c22d04523b1a771d03721653aee3fd87072165232675d822b1ec521e646481db03c621e2464c86503ba) (ReplayFast.packedGroup 6 0x13be35b86691ab20fa43c6438f87e602dc1c1804b1b7614741c78d631a9a354c6aa838d82e211cc051824501e50be617c815500ae0e0c048807f071a0f646ae838f08690e360aa8383012201fc217882d092e0e3c41783551ab10be60aa805300ae01441c1809100fe351c6c88da3095a489421a82d38a521b0a0aac05300a20154047801b02aa36446cc82d3043d05560298057001a0e548cb83d91bcd0006199800102aa014402984ef072a37a41c28de482ab0ccc290895d02aa09141c5871302161c7c0518163006e02dc020873f01b60be41c5871302161c7c4ae833302aa028c0b183ed1282148c0cc42f9808239cc1a080350df206ec7458e1281b71c943cb871680030ccc290895d02aa09141c5871302161c7c051838d0d2a058c01b80b70706010406d84ef0a320be41c2894103321cfc02a80011c6e1c3486792ca85f31484122810b0e3e028c0b180b7011a006428f91210e561c9c3bf874305f20654161812f026204b46f4451f9ce600d41a0810b0e3e148473482bb02c602dc020882b0e7e06640ca85030f36205c71e8dfd0e2d14664ae833302aa0e2c389810b0e3e024404783230a460fec1f683f907e63a446af8e691d1a3a1436d88170a3e146431785e90d85148e4ae833302aa0e2c389810b0e3e036c27780a302c600dc03f800d0e422504291804121f11c86085871f0646148412280a3071a1a540b180b7070601047398e69068200d4418873f0e2e37f471e879b032e140c390479b803204bc09891d71bd11c8605b879b0e424b1a06dc3330a4225740aa824507161c4c085871f0146058c01b80b70082014401681370e7e065c0ca850312820c8c7398e69102e1e6c033872106aa036a40bc091011a0fec1fc8e911ffa3a3239fc7430e7e1c9c3cd879786c603c2290c04b0a423882291cda5032d0e2e1c592a906650e2e01b80cd0092043c199838b066600dc1c1809100fe10d405b85030a463a4c0b883f908e613b46db471386661c4c3cb4067805a02dc0b1881700cd1c4e3898383012201fc86e8037019a373e02481109b6f05c48534db385de0aba032c23100c91c660b887189b5b054436149418a0625021f3c4d307cd356e33984750f7a45ba389c037019a0124086439580fe00340a58070871f149c6d94333809a00dc1c1808f00fe356c72c838f072a39f43898df91b5a373c73d85271b6e02740518da11c92423419982709b6f140c6db4dcf8a0601340248dcf02c602dc07887270e8601fc00680a51bc6065a6d6c04d0092373c01b8e59071e1c4c6fc8163016e03c4393874307064a2473d80a5128236b40cb49418a162502033c13700cd37f602a81c10df1019e04e80668e2701341ca810b1cf90e56026839508a639ba1cac0cd08fa464c4a3438f809a0e5473d8713071e39f2398c0db0e461cc2389c04d1cb2042c01b804d1bf201fc00687131bc704bc09b80711b411c4e01b804d072a39ec05280491b9e058c3898503008243ea6dbc04d0092373c0b1804121f601346d6c1371b4201fc0068da5825e01c23ccc1370e810e563898037019a0e543cc84a3009a3a044da85bd10fd1e666d28049021d0e5601b80490e2636940668395021d1c46016809d0e210e562d4804d082a396423e8695072a1e6440086911369369602680491b9e148c2958e7f08de39f2389c383012201fc21a87129aaf15c442fc65708d11c4e0268e7b1cb201246e787131cfa042c6fc885f0a16262242fc94113111c4e237848509123c5c4c740378706024403f8037086a013438987c39cb21e5e72b83851cb51c7e0268df71bfa0e146fc438d809a0e347378e7b07263a021c6c38d1cf20e1474747139b6e4b12290c3851c4d13be6d283851b3d055672383851c9900de42f803702aa445429581091b590dbe2718e8682ab00dc42f804d1cb2395c6f983850a56396a01bd2850a06217c01b8383009a059c2908d571b62396472b83f9070a0d0472d852706de13bc6ce8db302aa3c0a277c713012201fc020801900a20274018871f049e092c2188e551c660f04033812f0266475c6f1436f809a39640248dcb08e60fe4048808f0f2e1f0c1b784ef0af6161c36286311cc5148642f804d0a4204246da4db38a524234361452190be00dc6d985211b794236048807f07be10c274dc18900823a6c38f91d9013a366a74dc245211937661fc81670312140c2718091011e1e5c3e1836f09de15ec2c386c51bb218c474d511582124b126e9c0491b9a0e146e9438d871a4b4a3c6c3830f193a1e35886bd1d0e14ca846c24b1c613766048807f0d621af429984310c2617226dec3830092352c6e683850712374c6ec85270a521a5488a4db39b7a0e240848db29b7b36f4745c00d211936f635f83831d1604246de528590be012c70e81091b5d445e0258d53222b3a1c3614f038032003424b80ea9d171a549654e87812201fc7814e65846201a2396c5450ae113b627687c30e59393e024816702e23702707c7ad08b50cce19991149b6f042442f4dab8eda0a5a3f9c7f31cb1369e339868e9ac31a343b2829290bf00dc026804910be39f42908dd490bf00dc026804910be373c237897690bf11b44bb47f3870e395a290c47312ed146e1c18db6806f4ac40268037065f0cbc73e8e7b071f0e44737432f865e0e2e74583851ce90cbe1c583871ce5))) (q (q (ReplayFast.packedGroup 6 0x1a8c5e24d4d890e45126a5cbb70c062f026a3c65f22a134f63089186848b0fe412241bb8b5606ea03cc09d00f1232676388c898db100c8ef43f582e20fd24c3c24d21ad14863398520930b00bc732496b8d7e466a44dc60324bd213e2699250909b16ac8e547ff84b2474a10ac24d04291e9e32f87fe8f37135c911478d89aa226a392c4d10e4915a630185688eab0b04921473f898646b20bdc17b21d903be02180ee8e0b1bac38245918c1e45fa161c59105850b3e12f82ce8e3f1b9c96c45f18be2416238bc6e720c90f4e12e900e87a317b41ed81c683d3014402a884f10721c5c42641c79056253c039413b91a61994300805700a201543cd860f1152265c0f1823f0ebe04ec0e38d6d0d59071e09d879b0c1e265c469871f00a2015c30080551152078c11f87550ec220b447f83c100a6071c7968f5b0076049c03b41c782761e6c307899711a6014402b860100aa22a40f1823f0eaa1d8441688ff0ebe199410e81e91af61ab209dc79b0c1e265c46980510c02015445481e3047e1d7c33285ed0276359c356413b8f3617b4307899711a61c7c02880570c02015445481e3047e1d743d383d306ae24b41ad895f0eaa1d8441688ff0baa1afc029813b09663c940e381e88277015c02886010e3e0154454823f0eba1e9c1e884150eaa1d8441688ff0e760f0439f878d1062014c028805510a601dc09d803b0a163d724aec3bf00520d2c8b98224929f004c00a894d8442025c1df49418d7a1ac436e86e30ca60b6425c489b824e12ea418c6bf0d7a20be09384b90cb60b8a416c05300aa452a39fc6bd0d621cfa415c083010a088401483be8f3726c43cd88d2902f10443cec26101311e6e33286a30c0222a43fa805100aa056411f81db11011e6632a82dc8f2f09a419d479183c608fa3c6c71f0d7a180402b805100aa261c307889b130a078c11f87590eba41743d383d306b6253c21f84690eff033414b473f892614b2395c1af24b11c9609383948e43170434c829f0b3d1c7e38f861312851c7e4cb860100a201544a18611136222a438bd14703c645643f44713850e0ac2387c49325b51c3618286de8e0b0c2c93c46f98a8e183c2b9462b8cb60ad2314c40b04c217cc31641f7838207da294c6e90dc1149e01e80ea8a47148c69686091955148e302860319451486241843b08f1147e26b84668a3719e433986771a79146634285450b3913be06a91a8885f31c48058c6c872b10fc25c438f8aa200aa1c6c66f21161b221c5c1cb20a10dbe88d831e866718442a983b50bed0be631480970c550b4e0d382eb0dd60ce2161c6510c96195c0e6825703fd0916029804708da05b4382927e83eb18242b141bb8ce214ec934868c833306644a68487128d0666246848312d50556219839e80cb14ec2d5868d0ff61f443f886a70ac500b62c381f4800300b40008333009237541c38dcc806f13840b0402d805a00041998dbb1ba500b60cc851d0a5601240008713066600dc6a58dc11bae393c0dd80db00ca05540168d8e80cb0fe4024800d232e0e546e683c107b236fc1a08dd1017204c41d49097023500b6024800103320ccc295851d1bae393c1fc8dc1006e00b404e81370092012c6e2804112ba372412287170e1e01947458dc283771afc6de4199866600046e941198d9203ce7fd868e80f300b43cc40678dee1a42003d1c90a2d00061c58713006e0ccc4ae8001000e36ec08582f9023202dc281851d01e600d428d816307820f64033807907f21e646d440678332019c6cd419982c602dc02580a30f32365c1c68da881e7058c0258e211c8e39dc12280a308e60fe40794119816e0e0c025800d1bda37c412292890a3a38040b883f908e603cc8ec83d9232d036e29382d2800f0ccc1c5800105f22574389810b006e02dc0258041000e036c1f98343023238846fb8e47048a058c0518700823302dc0258041006a04646f68df11bea09140b791210e021c948ec86f91bfa06ec6f790cf1bd5046601a80b7009601040b181191c8a386c890824f0e4a1c0437c8dfd013a06ec7188d9b219e382208cc163071202dc0668383012201fc0258041014604647168e1f0d2a0c8c123873f033206542818137085e129c6cb83dd231504660518163016e0104122870081b70e0c02580411bf638947258e6702c6028c12283230e7e06642819288800f0ccc1c5800105f22574389810b006e02dc047804b0082006c0038dfb1c4a39c47258163068200d4051824501b61cbc6fe8e3b237a087c6f382c302620462167c2cf207d001e38983330716000417c895d021600dc05b8041001a0fcc1a1836f071e0e548cb83c1000e00d474584ef0e4a03bc3c88dda89df012c020879d0df20eac2ea84ef0a3207040de8e048a33012c70c81bb1c0d13be047801b0441001e1f980b7009638846fb8e471bca058c05182450262001a1c7c6c10d7e0be408580b70706024403f804b07d210bc28e8497071e38847238e77048a11cc6fb8163014603ca1c7c6bf0d820fa4006801b0f1a12dc32b81e50aed0dbe19987130716000417c895d021600dc1c1838f25120be408585270a3a14a424b84a306de058c0b88e0086df13bc3618383011e006c28d83c10c22088428c83890a3e380c1b78e008a3f012c28f91171c59147e1a183f300ce3a6c6d484731bb114666fb80671b3d) (ReplayFast.packedGroup 6 0x1a3c3fd88050e6e1e2c89e8329046a228c0504a45948a279c9878a52a64f07e418882aea64b0afc389532383c607845325321a0ba498298fc0e508d14c76081846aa6371a142a8865ca633078c0f08a6a976b2eec8ea8bb4a62f0e2c16e530d8cae194c986531580de0faa989c2e305be097c1104dd98cbe3762988c65f22894c3e33781e322e54c360fd85a6a29b197c8a64e73832239ca985c4370d1d4b5e268919c9bb347243f78ce98c723762404c68f03ae3a122b4c48919d113ae0ed8abe81a74b5c2b440a1832219bc34787fb1006201439b87cb0f1604e489e85130a2e41cc06983ef09d602844045221a4420a5a511d30b14461314520530b899a131c64e4c95992a13142638a1ca61313344e64c95992a133451d49f5a6122dfc26689f4a613131426389f093ef2e0426689f6a60f134421f9305807a11a2981c26d2035475630c9225212647526c7c667050e19fc32e4b2396522c7c5858b231b1e2c7271ece3d04414c0615d8712a5ff19943e652fd83c6250237bc6f70d194bee14382e4927f180c49f925ca5f3489484992eea5ef182c3e6522da4ba1f5e91687d694bf078c0f08a5ea10313848405039a072497271ec54b1c794bae3b692eaa5eb0d6c8fa52f383123fd2978c67123914bbe30c86750d914bb60ee900ca5d718e414852e98c0a4b52922c48319e5257633292449283076c55648318d7a20c44ae840b12811e661828798a42b485422f4ea381aa132c7518568a5cf078453652e58626471a971c4e70d914b8633f82bd05614b6e1b285b109124b6a96fc129063212e432986e09e4b10ec79252dba5b61a3a96ec7db0ff14b6e40092d98fba16228a9c18922a539e616f868f05de39e43fc4e4f8a7e18647274cc3a1f2330a96bd21f052d4b56350866f239139ee3e587bd0f6619dc73d52d389ce1c2a73dc43b09ce39ea963c2e909a6049c25c86570cb64b168208576a56f0a1c95ac68505693a3e0eb8e8e9c5b139c71651f58cc647d2958c68f0ff61f44383856908aa0a5a911c2e9024e488a954c06d034a0572944c38b0e254a1633d86dca3b319c48ec527f807601da93bc48d239149a60da8530905f1354174882ea4bf10ec22c434b869649da6d5cdab0d5949461738e68a487120c2468ce8a44b14fc30c85de929b181c3028ade877325344a781c707162574174812702ba0ee481d84b902be074432980f9020a0ad2911c4b918fb19343614c1785ce0a1c17f82de929b0094013894c944f123450dc0d51dc1286650d8c17143213145134c17898e133463e4a1b8992130c2658a1a9413305c2668a08902b064440a4ea38fae1f643b687b31d460a527adc48d1dc13ba61ff852c9dc3496c7ad4a398cde19cc51c4ea38c8a11726dfd18f1b7d04ce7708ee902663a8a095c447025612e28efc3ff077d47662d5868ca3af078455751d3862a472e34186e09acf359c22e51c98cca45128dec4e7256a1cfa8d6c4e72465469e1a28407077d204e831881310491e663cc86e0a337180c3e6518b8cee1c2a8c3c6a30a7a180c8c2d0390ac945fe1ff8434a2e73a1434740078d42001a8b8c77322df19bc89c51658cbe19845dc4ced8922122467651598dce367a8a8c0011261451e4dd898909ce25da8a1d2cb0af144de32f866511ad35363398d4ca243097c0bf831ea237045c8a55117819a0a4a88ac427013143ee33386ed0d85432e865868ea1f3121c65b50f58c0644da876c19b0131425e18a9096a1af13843fd88030f5a1f2c8b250a78dd2499277bc6a30a7e19c43f88ef6a12f1a0c372506da0da43f23d4c2f121721ea487e4765a16a1d9485c508d8d02169a845c34d0ae1378e6f1881ea0d3120c2478c5ea0cb12342418ceca0b3120c2478c60a0a31234807c48f18d120261798808a01741bc3654ffd89062e927aec1d70aed3d6e3478d6d8ff61c1c3d68d6c9e4b484c22c4f03816210d2780d2b70d213bfe8a181389b4b0c146d24dd18d42374277bc7fb0d1936e63e687ef0ff641746dc868c9dcb064409f4db79b6e1162763c0d5052d1cb62e0872c9d371a546f94e9194a2035466e4e8fa0ba0a5a746c6191a353a2e30c8cd89d0f18645de4c4f890e12446274e858b4a1fea73dc45708ea0e142884e799ff21b3273bc5b921e939ce19490bf0d1937ee21d8dfa9ce300540f54e6f8c921b0a6d2c6eb1b4939a633391a69ccf452c83690b29ccb20643474e4f86ca16222f3c53f0c32179a726c2f117ed391e27385129c7b07142bb4e37a4aa1a2c719c673175138b636691ab2565389e1ac90429c27169c2cf85c506f137f6047802a9bf703546fac67322e137be3b6829281e703cc3664ba3978a1b345d14de98fc220843654de59dee3c043638efe9bc71ff485c4ddb94ae03546714dd9a0ba0a4a6eac65f0cc62e626e9c175013137463e687fb217137362c1838c9b930aec1574dc385e21dba6e0c6a10f9a36fe3fd92549b7b1fec3454dbb9dfa3b942858efe9b6f484c14b4da98cc2358a09cc191027109760e5825d044d369637186e10d0218a26d1c0d503223b926cfc67b0dc1318e245848d08fe318a6c8ca510c06291a6c7c61920d135ee3018cd09ac71a8c3018d629adb11646b3c6450525358e29e91849abf1a8433791449abb42ec3484d59935e180c4ca4b5f8d4a1a8c5af4d55891a11fc5d34d538d42)) (q (ReplayFast.packedGroup 6 0x1b5617481270daa184c14392c49dff451c78b4ae7851e0afc17481271dfe0a3c143867f24e21ac49c4869b020e2b9a4a7c31519d10a3e4a78bc705d2049c3cc828ea2d313142618b7c851f4e0c98f82e9024e0a3c4a78dd509aa3bfc2718d53250a2e5c8b48d53172e130c2469232a7130ba49029253270f02142805383a63e0a3c4a78bad0d462e3c5bf84c91baa4a149c153658f9a20743645169831245a40ad4dfd860a37f24a7c2e9024e253c9b28799051e4e1a6a1c6a10d46350a9c3d31f19c60ba409384d5050e0b7c98982ef002602a40668d45235234229b2c94f1a494aee20483bea4e30b8c16f825f1c79253e09382e90f32253a82fc355208541262648c9a929f0ba409386d509aa0a3c98f8eff09c6253c942905f05de41249429385100e339282fc2e9024e4814170805d20ea417a4a7d271193613246938b15024e135417486a1100e0bbc17082df0cb609f425e894f20d603340545049891a130c33293651dc2453c066876d02b6062495d90489dff049c26a8eff09754e162628c84a707455c5ce5381838a479237ac6f50f1e0d7a824c69120920a429bfc5450ae92b9e1748ae6a2af19cc8ab537d89c61b82938d31f198d41260eb9270990741243474b85970a18343028b24970b320c3038b1295cf1b5482093130aee004c35e80a8929b25345c28ae68153056c0af80a900e546fe3348545237d314662184c518a145168a7876d052218fc31c9144962b4df4302860716294df664c860d16754c5631f8290a4e733743038b269b4b138430993148dab19642a593128da309b4192428fa67e138430982e9024e36949be86d505be0b8432d8659051e017425e86d100de49cc0af537d85d2049c6d2920509c2184c65f8500a40b021c9a14cbf880631ae1d783e098c7016402f807d0116481200bc05b002e4dba627cc6b18c6313c65f500fa6d60b7265ac01b03aa086404c4c6b996a403c6354cb5996a33242448c5099e3016c010931298d731ac2408cf0997f32fc2428c58a6f7197c3e65379890e2dd29bbc409081644d298fc4df263d4dd62048500a6e34dc453c537394f216f45bc53718b662ef26aec65f1ab92e163068b84a6df0b7c170805d26d54db602d805d05c124ae000892aa6d70a34147802aa6d3016c02c815ea6cf152c0ea4dfd85c20b7c02e86551bf941ae332906aa29f20148a753658c7e18e48e4536387d24d860568434a63f10fc98f51e584aa08826fec6eb060a417c17082610dbd1b4609382e9267e0ecc36886d523ca37f482f535f850e0c54341931705714d7616e85f10cb94d6e37583050dc14d66334828d0a96197234fc49d05821a7a9abd3570c0a181c58d535796a2183465753559a82181c5aa533b89be4cea942d2850c0a181c58c53539a7e181c5a953518b821a729a7c4df01ca4d3624d846aa22f10e43229116a5474a8c365530185fe4c029a5c1db05214d263038b3ca68f168c2cf9345881e0de29a1c093030e417a9a0c613247d4cfe334861320290e3627384870719445e88b8468a67b07240f24ce98cfe0a1c1748ce8a677127499540a185d2028499cc1270f314c9e26a815f02b6071c1d79132a64b017c20391a7258f4aa404c521d8cca1fbc3fa905d02b20a5411f8061243945ee066818902b51e66143831505bd1cb6143831505b902863cc84e101421cb499b8d1f19ba130c17486651a821a84093880b0972340c7fc865b22f61b328dec67d09c2049c41783b3075e12e41c590df0cae384a748c78506511e6626a83b9105d1cb60508eff237a1e6468f872d135e4a145a68e9114a232ac61c806303224c3c09f472d8c261cb466e84c314a2289c69f51bd9dfe028468f91bd0cca33744d79285258d46f668f8eff0142134c309932519ba35049938d3f24a229447488c390322340c23f91bca64f3374355848d1d223b82992cd1f01423bfc66e84c30cca4b1e7488d410d421fbc3d7873f1a054a262a292718b5215d277fc4d5105e0ee46d2c613258d33a616e838b2649294e3098576814310fc26887250972028468f8a53266e1e6408b846908ca03345288ce9093a131c3328d2f169e30ec0f18efe94a7028468f87990e4a134421f84b9022e19ac9449285135e49c46d2933914a549c6373867b1b3e44d416b9270a513134421f87990e4a12e408b86130e5a29446d2cd3f19d3119423e8469019a33a461c412ba36a0bfc94440a1887e134423280a10255291611882968257127469f40a18e4a134421f80a11a3e4cdc23484651b4a11f40668687148a2952050c72509a204ac21f84b9022e02849428d1f135e4ce2942ccab0c1a2d324d7c4c7098a287a050c05f0766347c94286ab09a210fc232847d08d20f046a08a510142184c08489aea50b134421f8a511b4b131c99c49af935e30e48da80e701fa38f4993802a8e5b1cb46d251358dce4a126d2c6e70cf6367c36e831722691e661738da50dd61e6299cc46908ca033423e8dd8a66f34b43058b4ca66b11f49954dd99bb218cc31f9226a66742e4956d00d0ff6190c95653318c724a9a997c0cd08fa4cb67428690a6570394235532996a2182c6984eff9dfe04e23bfc77f23253bfe39c873d20ba1ab431f829499d3131c09c8eff19d21ce2987c6650e721cf482e86ad0c7e0a4a09cc4c70271228e243849118bd0286337819125aa) (ReplayFast.packedGroup 6 0xa3c70980f3850e03ca403c0e50a9f137c23440f381e6153c68f455da66215922a7cb39102603cc301853d0a9e19bc73b8a651672153c337881303c6180c99985b701e615749a78c688a9f03cc69388070ab90e3e2a7838e967303cc59c455d902603cc2ae8b3b03c6182c5a783191a4619bc99985b9158115765ab83190a7a180c5a7881301e60ba409382df05c60bbc107855d172619bc73b8aab09062ad25c9d2451995157626a8b930cde15725c9cb3f186633cc0f186730fa5204e0798bad01e62b945c98b950cde204c53b4b9581e60c645d94b9381e602845d8491ba16e11da409c53d0c0632423f0c66f1cc903ce5ab80f28db31b348b7881e8d97130c5cb455d8d1e14163fd87f90fc63fe487a9063074e138c25d40f38e4a2f143f086d90cde1b14174812709aa4dd416f931305c6194c32b82ef06220c4c00d820f0716141428680f309864b543018b2f1606139c3e9855d048503ce286866f01e62c72286c487091a2c72282c4d5024e19bc174860b03c61b2c261891b090e143428288131839246e3e98c230a7a39dc54547d39fea45ec8b946cb83c6182c26a81270cde1a8433082e918d61fbc3e6870b0c861f4c40e84e309ce159436584bb0b56185c99285a719f9201e26f82e9062a4d7c34180e5263a20823f0c725178a1b1436c82e9024e13549ba82df0ca6195c177831106261f845718ae1090e38b48bd939c8fc30ba409382e30716083c989801b05be0bbc26a860b0fc2130c8b48b95171a4aa4273891b0d9e0ebc30b8619097643545c947e18d8a1a8433087cd0fea201c40e87e109c62e8c93790f4978b1c945e24cff89c648ca36cc1270db22d3a65ac3150d062082392c1270db30ba416f866b087e1c949ba86d90f2932462dc92ec978b2d3c32f8319051e3394261848d19222d449948de9178932465a7831919ca123426182e9024e0b8c10784d50cbe1a8c30187ef1ac61ebc1d384bd0f1a10e42719388969f02841478d33014234945a78b57824e305a5a7c0a10632424c2618b4f0cc2350c1748127196a0b7c64882ef16ae1f3440e86cd166532d618c865b26e9324605083191a8619845a7909309861ab43af812705d20b8c1078c91178630ec6d48ad09923049c17482e32626004c16f82ef01422d3c33083191a86424c26187ef0f5e13546a28cb5077202a427180cd235232441ad870b0c6e117265ac0a106322d3c1748cf1024e0b7c171820f2626006c6a281d307160bbc82084d50cc24aa41898cb5075e44bc3c684e320661034367930d0c32462c67f50df8eae1e125a7c60b0c062d3a849c0a119c53a361478d129c2702846994de983c64512069d2b1089e11440694b398142349218cc2e926710286050828f1a26028418c8d1e90430a1c98b87128f3f01bc01b431989aa049c30180a105d20c649ba88210cae196c67882df05c64c4c82082ef041e0e2c954879f196a0ebc3c684e308221034986894f0d9e349a4a7ce8d1a4d1e7e09382e926ea196c171838b041e0b7c1778cf109aa1e7c22286570ca60284301809503364d0c4a7815d097601841d390f50fd21d7c3c88b3f23aa2ce218cc4d50cce0a3c17486e70d860c6430a479f81422eba37ec1e31bd10ea637e83f70f3e0ea26f4d2e715d91b3e2f090930d9d36a60f1826d047532fe99b86070c062d12635c1e324392ed6072849d08cd2c8e6f485e18a7a17824a7d0df1c2502864a780a11043135409382e926ea194c32d931305c6004c1c580a9077248142808085057e01cc15a80f902b91e568f1931281431354093894f05d24e5c329865b05c60e2c05092050a0232fc15f93a1056a040407e815a81430ba4093894f272e196c989843f09aa4aa416f82ef05c6083c00d84390f2a0a3c25d83a7237a0ebc314925702b605740668061014245b44108bb518d6122c23f8c5c9043135409384bb019a45b481a83a710422c8c2618da8964743d43f4875f27361e445914821819a135409384bb08fa20828b6d3550c0e49cc8d48b30976b1a8c5da866518d6130c8fb4c6b99aa47546664821874e180c87a88210fca130c8b640a181422f02410c3a719ba43d43f0882119ca1b348ea8cb88f2b253c63584d5024e0ba49ba865b19e24c4c17182df0026006c12f84a5077248143ca8501081a0e7a1dcc4d5024e0ee425d537589aa049c1749177097a48149ba53a18ca61ac49cfc2bf0d354b4e66a8cb70cee4b4a88ac4c3164d40e6351903898d70ba409384d5094a0a1c33f82bf19e24c4c17182df0d36006c12f83130d624aa488a8c6b01314e7657691a915c54e6e5cd8b9523aa2e4a9cbc12705d244bc8bb83af240a140218cc6e70cce405427082e9024e4e6418c865b272e44bc8bb82e100be0f6c27184ff062e057478b81a501314a9e0f18eb3a54e3aca9cbc28d05aa4e5a963c6e70e2e10446cf431989c24e641748cf126260b8c16f801b04be0c64963539989fa0ebc25d5115883e44528c3c661230d48b61ad922ca72f1c5c13082208f2b465c3ca815c9ff71a3c7fd86ca8e43151439053958d021b7a9c9c7852189357e32f8d5ea7232ba45b6917584da29e2821c48b22ea410a9c7c47f18c11b5620c8c56851f0a3c4a786d4a71b138c1779158a7170d548fa538988b245ec9195383857e1a62962c54515cf184c2b846d58daa2b9a938d3750979)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1491d86590571263e0cc896308fe263a4c3c16b130d1f4e26a87d29b3f134c9cc4bb589be2ed22f0c6030bc11a7e377869e8e571bc439549858c06497204fc09f1309213e308884e9a031b9c6cf4c0d89aa3402522c6a118191c8633291648e0319fc37682bf24810196330806487cb010c38043e38cfa1c8211bc3e50d7a0f8a11aca450d4e08d411b8e90948b1f343f7878520ba291419452f58cc24bda8d5c511235641c2958c6e9099e4ac26cfc67b0dba099c6cf52ed8d02189c36f5127a24e1b8a973c0d52169417e264905ea5cb125c28f52df875e12da969c25b239d0c3e187830d013149a624b9268a56313d429952558322131c289481990324952855c08321554aa68f18274a4df016402f83e8a233016c02f84bc9cfb39d473e8e94a2170dec88c83e0a087130c821401785d2016c02e80870112442c00b52578cb219441594c5185d606bc8954c4598a2130c2648c44a4771a142d14cff898a2ce23f5c02b02464dba37bc7eb0ded146e28d8cfe901b139c406500b85e2402c8595221842608ea7ecc27f24413f2e072924a83bf077c8594fc983b63f62606c6a50d4630325b2c6a516c93efe11490fc983318343038c189f63016c02e82e29f471ad40b04f9b85e21b4264ecc9d199213146434c9d8986132464e4f599f3248ec7ab4ed39f463ec41158ed29d833efc7e486c71f9523264648f9b1d8208c47ac4f6f9ede332c2648c9ea45b061c16f522b89862aca910c2f1059148762618516a40b01f404482709a03049468051ff8a0212ea8f1c25504b617e28dec1c5044944c601291309b83197c6e0518b8a9215da078c0b701e12d8e5b18aea8ecf1d9c1484dd58cca37528bdc2b122df040c15c510d84c607fa39ac0b9221a1cd44c3506f85e20c9a81dd06f21653f6636891b7216539f61c48e7c9fab135481d4fc19f823f543638fd8a077111c092903b22db4aec25e503b89aa36a425c83bf024a40ea87cc1210971358e1098d62a1eb1a14145865ca1e718341204e6783b6399a746ce8d1c1543c61368238a1db076c10450c183b642ca5e1c08301020c7a5b1cb6304262f0a145c289051542de025808f1a5d3bde32f8ef69d1b3a34721428b851600aa849c26503fd3fee3378ffa823319bc08c5069898a106428b503389c636a2165c2f120e243041654f6f898613146444e8d8402387273cc4e3060539965f890b3173538de32d82b08a5f06a429742c785e20b1a709c4d5024212f26facc7b083232ca6f4c4db21f5030606080c30cb9378e0d290ec82f305e418f4cf799ee390a6d4c4d5096d358e85982f120d923ce17888f309ce23b26a6cebb217134be024808d063e0aba680c447097133fe3388d0099ef081470e4cf38cbe120c9154cf1970e10645bc43039bc64afa180c301060533a68bb878d197711141df4b9384b61b7a58ecba509122de2586c66f0cc224fc2278dd08433078c910419f81a611f414380a105d2049c0cf905b05c64c4c16f842100364b920cfc2e9024e0b8c989819f04322e4a585cb0b091e120c5864b0b963a12245854c55a0d231542448cba99230f5c361419f81420ba4902819f0a5d31ae3378c4d8ce6342a619c1e326651f4e09384bc81a7034c3e980a109b64caa5d1c52d0a6e13e40d64b239eae3ddc2ee8f6e8fa7034c24b80a08f2f16b469c45238b6e16e454e40d381a6141605083b98de206bc17482ff21e503ce177879681a70a1c65f83b90142136c174812701e60b7c98982e30a460bbc0e9820f071601843e98b2301a645ac3fd85050eae2f043c88b4c81a72f245aa8d411a16078c33980d296472e8c96a8bc10cde14145918e370c2e3a1c2d48bc58d0a167a5d1c661179237a45aa47d3984a33945938b9703c619bc3e94b4f8d421a8c67048138b722a52392c35b169d0ee614383b88d9f2d4c0f18bc68a47028426d82e923fd116e3ab823e877303cc22d85230e4a338c6a183b91a0a32b421d84c910250ee6174812705c60e2c107931303a600a416f82ef19c6028426d83b909c613cc1df84bd0872194c6a286cf0c2e186469c8cb10b3e13242d4922c88b72e8c22d411f85d2047c90247e58cee246c364445b9a7e338c05084db05d2049c16f82e3041e097c5c984f7033e45dc3c6815b02ba10e41d383d9019a43d43f287af08b60d6429a8c78975b0774558449f8cfa127a5cac2e9024e2e5416f449f8dda127c2e28696974733a45cac31106262e4e1748cf10142049c989905b003602641d784f30f192d3e1ac8c4c96770d5c2dd9238906306a429b481399be4bd4656472585d2028426d861521f50c5e21290f0851f10a4210809881e7028437482e919e2136c09384f505be4c4c96f878d24460c5c00d883120b64e6404c40a181e63a3407980a1051e204c6978b4f1676130c3928cce969f121c67b4b3b96761c96143872496770a1c40980f3051e333c67b843b063234c40508d2f05d2049c26a82df05de38b48bd8df490270a1c18c8813169e1c9426180f3051e0ba459d8cd5196e049c3378e78969f1c9414780f310262cec18c82e9024e135416f82ef169e181c5908b49165a46a48bd8e2c969f0ba4093931300360b7c189831105de0c649ba843905c6135414780f310262cec32f86a310224b4c3d98459019a056c993818919fe1e3259dd24321f12ce632f8d4c9027) (ReplayFast.packedGroup 6 0x1fec3838001011e023402580491266222415d849b12ce130c513885b253e0c7c48282b90d4a42cc32c8b3903ae078499843678096139c73f8e2a85fb139c339847d009a012c39482fd10da24942d3854d0a8a14e449389230c0639da17ec04d0096126c43789570b4e15342a2853912b2254c6bd8e76850311f414089891b4e1fec3d6800105fa3f3c49942fd9b4e1fe47fc804b00920d9a140c08f009601241e78d2e84d709ac77f897c84d70554048808d0a02002c4c4808f0096012413580cd02120a0478b89c1055e0ad4177865b050e46a418f89630fce118c25c428182aa262417e930a84d70554048808d0a02002c4c48281000209ac78b84a5263909ae08589c1261638041b482bb02c6245c0c9891722a2126c4b1843b098619dc419847d110a0fbc36691ab103a207c41287ad0f761e2c192826b123e11d41f683e487df245c02582ef05e245bc143890286d301246eb428182aa11f44c48049021a062477f930b06d20a044b143cf850e0ad21b4c9c10096012426185130f8a3fe41b3cdb30d990bf6252932682ab05544dd426f824e196c16f415581220234280898912ee139c947404189863d6a005c67f1312002c020848702a90106005857d0ca626241378041259909be2be800b04de40ac341897d13120244046804d00924c2c2808f0d08e23d4a137c00b0ca60106020897c82e74a84837404188fa49f44c7400b8d06002a00ec6550ca6049c8bb82e92281002e17e857d003a05cc1378f17106644dc4c4866d0082270435083cf00160fbc4b184a7098610ec1c184750f721ef43dd87ad0f9a208c3e492af20e21b24289851107960bcc17a83f10547064c20e428189364542005c57d003a09bc17e83cf1e2e454424d82fd04de3c5c00e857d02e60244046850100161a144d383690096012478983cf1382235c419898912c60a0417782f305ea0abc08581091e8e3bbc0c980d107c90a0671691a91f1a062406682a30219002e17e826f1e2e00744e088d7226e26241f789630876130c35088330cda010434289a706ce161c2c286c90fca207441187ad0fe21f2c39f891f0502144c06b800a87df15f400e826f1e2e0bf48a8849b079f024404685011e2e27044c481730ca6013402589311fd23e5c4b1932910461f2c92a927d10ad0bf600e826f1e2e25f2137c67f003a2624341930a82e7262448b8f170cf62464273890a803b15f400e88351312242c27386831231007646888351312007426084d109aa19b434787fb0e0e05cc513894709ce1a0c4b3417389c609bc423401d931220d4468865309c612e408b801d03222624271866d0d1e1fec3b8870702e609be273826e82e7194c1e7933302e5007641a84e313122344336868f100a1e2c2be8327003a131c17e83cf8ca62604178817285fb262441a88d109ce19b434787fb0e0e138c137c683115a216a0b9c84722ee23b200ec66d13121a3c402878b0652200c3e58517014e0104193824702e60fbc32984e30ff61cdc3b888270972045c25b80010122007420e83c1077e09bc8158851227a0f3c6a791c884df1754341865309c619b44c4868f100a1e2c1938329048e05cc1f780a700821fec39b8771104e01ec3be87070ca6138c8bb824702e623cc17e8837216609bc8a54827a27e209a41ec4c50f9920d64c4857d01220234341850112221a0c41e88350d0619b434788030f96495442d87fb0e0e22b644488378ca645dc48290c1115920d6336868f0d0620f440187cb24aa023c03f800d00361f8417888db106a22c441b48db8ca645dc47e48b184da076c13881e51ed120f6336868f10061f2c92a865311b620f43f082f122ee22c221ec0b7087a11da4c0c6831301232e09387c785d20b7a2bed3250f8e15f43f381988afb15f43f387c690531dc499947e7811a012400c82bb1b920bfc09681a701ca04322bec7c7022e0234341882911962624992866d009200642be82bb1b920bbc17f9071025a20740d38771021a4ccc06688ed2352239a394c43b09861fec3fc88030f5a3fe43db87cb1cf61cfc9579063257e11d4288851301aa0d040b283fb0e5115f64c089670afa3722394c0a5032a1ca41b6457d8876197c33682ef0d0a0bfc4d589050d4a09fc99987730ffa1eec3f3868b0afa11d23e3d3251052024404686830a02194c25c84d109aa066400c800d01d6130446589890092372417782bb021a062428987c70f8a1eb47fc90631f1226026e4c04b0092372273fc04d1cfe161c74c48298d06451a413c827105a45dc414491f817a02dc22c41558002247c329809100fe013423e819921060552999c27f05914cc6300857713393f3e24d8f89931201244b3873f019a035408681a710b5373621d847491971a0c4c488c30122023428088db09ce232c02682bb1f9d232e4c488c311b6139c048808d0a024c9424388cb0096012478988c305763e22465cdcd0d0a232a995c617023137362c38dcc9263130c026804b1f2e3fa499488230f9639ec2888931082a0e7a994c66d0d92161c34289a6a64f000498e53258cfe26d298ec91f09ce24ca985c9c109ce25f27c5c4c3091a4c2a7c4c04d00963e242398f8aa62f126c96b52f78096012492ec6590ca20ad2920c6a504fe1bfa88bc7070d4a09fc37f87cd0982445a8fece1d0b0e39628b2d1fd0d153a46026804b0092)) (q (ReplayFast.packedGroup 6 0x18bc15bc5a9057e411210ac05900ba016c10a83430b0638e470882b71b690d0e02c805d00b638647028daf056f08b46c9883a84e33e7c76642159b42160c6cb41bd80b201746cc81bd1b2a08a46cd41bd845608b4704416d80b20174464416980ba016c0b440bb80ba016c0b680bb02d30c5497d40bb82da02ec7ad82711ea615fc2c186c501120164007805d0042016c2d4904503fe07ac7028e191bbe365c71781bd045a05a470f8987056e08520b4c6c505421b6c6e281691c5509c6044800f00ba008402d85a9132626a447c9247121e07fc43d81eb119a07848598ddd1c0e381438382c5040a42a20b6c0bb0112021c2d4827102da26a44d688f9248e0c7c48782f10112003c01081ff10f607ac70f82031c1905b613880bb1eb616a42c183430b5e221c04480870042491c18f81ff111a219c0b68e1e8687022404380211336267c47a9247063e243417881ff1c3d09c605d8f5b0112003c01081ed04e2160c1a1889f10f207fc70243439eb6160c007802103da02ec2d78089004207fc432886103c63812138c00f004201740f691b5011201f44c988cd1142078c0ff887b04e24a6c702416980b6377c0b4805f1c4a0d0c1f9847309e21efc3c9836b0712388205dc3f505de02ec02f805b0b5248442ce85a1097612fc91a86b30ca6195c2d1829f0d32270c4bf899112ca216427788d88b4302ec1fa85a10b3b017c02d85a9099e12f432986570b3a168c14f808b0112017c02e85a922121ac434c89b887eb02ec1fa89b88b43022c043850087eb19f40458089010e017c02e805b0b524bec15f86990d621bb488391090a021c0c71a8e3f1c821b1c1fa416d801e00840f5805d00b60bc448688b502da21aa1fac00f004207ac02e805b133e242444688df02db07846ee82c51c0d02ee05d89b90b52411415e85a91c02022403e800f00ba008402d81eb04f24bec3818e071c6221e41038860817702ec2d49045137102ee7ad89b90b5201740b68de700b637842bd829f054216846e386db01760fd471f4de78b521b9c700829f0b421b6c8e98703915626cc109890082db16a438f8f63053e017402f8e3b00b6379c2bd808900fa013c2d48e250b42092c0e086db1d1205b41fc8703040a43447254f6380be016408591289b33366470382311c613806340854d1c013d6e4dc800f004216a492381eb1c2201646d0805d1c7208b49028861040e39227a9c99b0b5e221a7a3c5b903c23a1485c485f89ba217c5294f218d46181426687cc9bdf261449f87d90c7237ba78bc027088a44bc520c86f096d28b651684c314813c4e3558dd78b72375a786c4c7098628a277fc05d00be4402777c4c70f993ba613385f89d7b102c8524eb582020aca74cca771756077457244eba64613ac59b48ad8c860a421ecc3d9015a22b273fd0bb23b1385e3058e168f1f06bc29847338e661e3a73bc603207139460d985369c9b1a1415c42cd84fe084c1664e3783c2353216dc2db09624d72716c6172479385e0f1855c9b7b463c6de4e018c3616726ebc1e10ab9372630d87049b7f10449694db38c3644d26d6c3b70f1935ee1aa84c90c1216dc6df4181830248b26a7c6810c36167a697ce511c2d000e7c88f931f0e000c75e4c338d7a1afc0ae4bb98cde182c61949c18cd6134436149aba26a43bc38b491b887619dc36684e708fe246a4d3c03b232d1eae957843b0f55259e3db8474920b1044870413192ce2414098499d8c2615e24c0c0bf018612e24b3c1370261258e3298e3692b30be431684110dc1255e130822692a710041bf49338dd60c3c370493189ba11aa493c52d016214c2492c66309961f32491cc2b1c9a342a48cc9191f1e15fc7ca49198b0616047f241319d6a04c47574905826a3c822d5c5ab120a2b5248bcac914f6078c535490b83b607745dc45ab92162b1c2d58acc921716cc2dc8d2a920b34cc2d78d388b7716ec69948f79ec6220a479c083086107260e4910e91db479c10f48db82fe0b6406448b1a3ce414a456c3ff0861222604080950861221624b82bb022921be0c0812c90b715142e0857290af101c1a2838085870b0c8f6857687e30ff41f885108afb183c2be4851876e44ba423c4cf09ea12e241bccd5092e345a41ac4f31dd212da419c4cb2621157641986350ab920ce956868c905303542658ee0904f1c246d3481f898e48ca36cc4870db11f9e33886190d910d3632b84b9097a0d3495d47a38c2239a20d0c1a106120cd23a9c3bd096d1ca63b690b28bab0aec0d3833487ef128429743ad8cbe13346e843ab87b246620bacacf0c0a2a920a9c21b014101a60ba812c800b054c6d640038bba09241fb83c500d208ac00280030756085c3a987a280d30f1411585dd014e0fdc1d680688b0b088c10f81d30bed15f62a385f888c70aec94343ef90521e121cac4d107290f3e24e880e86d312944074367a16a0bf6909873e85030bbc9be426b8ce63c120aac8d1001605541358977050211f44c48da70ff61c1c00083670212042c17e8933111226ac15d849b12ce130c513885b253e0004499808f011a0c7c4828e912166170c0f0899c85fb11f46d387f91ff20004026804b09ce1b3408c82ef0c2e0bf4178916f0cb20a1c2d388f686cf002c0aa826b12ee11f4048808d0a0226241b484e726560d9a1b4c2810216042423e89891b4e) (ReplayFast.packedGroup 6 0x38c68f782dc83ab07ec0ea4e2f8fa214e42b149158de2136c17591b1122938ae26d90609c4b15145294e2189924e2a6e8c65f1ba11e3e26d878e9c3710144604e1989ae49a2708d0bf20dd35ee2478d7a9c1b17049234927924e10c42964e09a3b21fec88b87f884573e9476a822b1f6d381e69c86191a7d3816269861307660fa26f8c405086937b629f86190b1537ae0b381651031379e03184cd200e09026efc1db03ba2eda054c2e909aa049c0544ddd8cc2198c6294dc78c1a3bba516c5fd0bee09843184859945a21647534dc5a262149a6dac21d03a936be17481272625368615982b504c6227a6cdc67b0ea9366633191f6866f0cdc3704d978c2240526cac65f2179364e182833726b52236307888c915b07843fac6650fea1ab43ea876d115934be30581e30fa21c1c456c8ad0ac933de29c86351dba17e2679c8f10cae2142664cebb22d531762619276986723242cf4c27890e369a60ec47f11ed2f0e17886cc95230e6c216419782c6065a110c54711e2184c446884f038a00ec1104a6f8d0213e431286dc8fb719e43db87db25190cde3758339066e36fc36f458d8cf247ac2c64a2d80c2216478782311e292836030822b1eb1270e1a48378937f1bc493349b38576480a4d6c6810dc126a604a91dc8f2f057401c815a82bf00f401d815e8c771fbc31d85628b6f0d241be442f885e1e5c2db85b11a551e5e3cb8d3289ef13dc42249a58c224ae22b3c1e10ace0a5a4cfc48d2299266e6f58df1040237b24ccd1670ae9264e3e8870724c215924c8c66520352636252867f0d3925fe31d900c8acf487c2b3497b807a04424b7c4d70a6d14d60d9853492cb18cc6ae49618d621afc19b4951884a40b24a5c2e7067124ee329865b0565246684985f8922b1bc4175917c921f3a4c74b86c71cd5243620688f4859b09fc30181e3059a084c3c881350529242611c89018eb60a4247dc60f222123e624188f788760d6c264845691eb061c28048f1876e444a110c071010602b4826822091d728b426584c71991239630880a091bf1acc35883e107d223660568070919b01bc1f448c98cb2194415848c184ce474245ac2eb067521363598fa2885f10bc4268c7891670be4318840b0bf922ae1d8861122592286243848d1839227e0e681fe87db0fb41c29028854b0a9408a488d8a8e15da1b6c0b1080a0db23c9c0b30f25221e36e86510bed21ee144930d263521e634186dd212e1acc35a816102591e4e12d90ae8e8f479c113436d87364372016c0af02ed00262c383fb0f261d1c1b68009005921ae7fb8ad490cf182c3048b1a90cb04c474f486195660bc453f485990b208b41148ea890b33a941158f1090ab309c50680d516dd211626a90f8907713841f04815807203aa3e0c40f07011efe2418c5c8e633984101ce1d0406382a381c1a30a61176e67b8e608b030d0c04c40c7818e04b21f9cd2f0b020fcc2c08e088b4329bc52f8a908b0334bc10382031c350fce1028e0485a3183411f426b8cfe4e0a099c2d11785046e15f82ae820b1cc408d401f8c5e1462001c05f00b2007c007805d00b604cc0668105242203ac61984d502ba12f417486570bfa482c937805f00ba17f42d7800304d60fcc2c088eb090623c22c0c27f20d6258424184c912750fce2c088c084d7000c1f988d5000609ac2d08dd90992252a1f9c8eb116623942648ee083db19cc679416d83ae36aa082c133003e003c082921101d504160998105020e000c0d480e504ee3972099c13302da484400183f31dfe23544b089451366132430285db1d5a26fc0f6897a8bb725144d986050d4648444b084c9131a2ce44bd45af8d4a1a8c47d427784ee120c246896e84ef252c243895083db120c96a416d89a649bc02d805f225e196c2698089010e01f4007805d00421ac435f861326d20b8c45581ed120216bc0da8ead122a09dc4df831f05e205b22d7c089010e01f41a181b905760c2c91b459d80c6035409f45818906231a0dec43b09061162099d21100b2016c0ab80030bb616bc0de89610b02016402d81570cbe022c04488d51366215406a86a31d3a167426581328bb7484402c805b02ae000c32f808b01123bfc46a89b310aa25843518e9d0b3a035426585db02671774099862f1d5a26348ca897a8aff184c2bf41bda42216bc2c080030cbe017c02d9107037a1af430886170c3612ec4a289bf09c61a8495f881d0f9a133426488448b5f23dc00145a191ca09ac49d459d80be016402d87c10b3a3c8c09b8eb08b3b017c02c805b0f823b7a2c0c601220e481a2bfc4dd24dd13c626d90f6893f135c249846a87e726649048003800626e21a1c08b010e017c02d91fe8007000c04580230702022c011800306f219f41a1808b010e017c02d85a9094a1c7c34b85010d6612ea1b5c22d04563bb21a1c0030116008c4dc8379093e0e0210ac2e71f6106f602f805d24f502ee263881480070d0c1b580bb13721c042d492470116022477f862d004207fc043807d003e003c00183f309c213740dc81e501d606f410a88a087e7184c9374003804202240ff808b00fa10cc4d2800307e638ba1fac2871f61000e02e83f500be246402c85810afe000a1fac3f50b0215fc7c143f59f4e160c7c243f38b063a0a1b5c08900fa16a413c924713710d0e05d85a90a3226e477f808b0112))) (q (q (ReplayFast.packedGroup 6 0x229c0ed826d21da161c7b24049809a01241818eb908da11bc78c400180020afc4da404b80020afc4da86f7134221fc488804b04da229a025c9110096234443f8f8b0ff61c1c2d482032696229a025c87f001a006c0f2804b25320fca37bc92b0d0a1bdc2e192928def00043848685057e0134025887f136a234437b8d591f2215347ff89ba8e1321fc49582ef1d22170c02580491c9a0a1c00082bf132a26d446888fd0dee38dc6ac8f9113751bde4ca8dd71369080e025804904fa18e437b40a5890e02920ccc6e9272902363048dbc8033120c41384cb1e3500060008911116e006404689470ce606640248203021a033445e81551e0a4a544734203831222f40cc800b04050236495808d00fe012424d8dcf022603940dc41bd8096012425081bd0f0d0066024892b0942044c0d48019009601240dec62b23490006000870911ae06f44c484490f0f24ac250886c837b1c2402484c3091a1e1c0c4810d118603340de47878092012c15782ef091a1c24488915f11851c26495891100921c24066889300160444086847d031222dc101c04b00920abc15a82ef04fa0c9c3b3915d0f0e075c10187fd1b4e21ca45bc0011369224e06684a11b9d1c26224892b00021c244498041131221b6024886c912700044958709089201244be8113003206a44c78e5c90db21b4089470988fa1c2477084c309422622384c97d094226240aa8367252a240a0decda70e1206f2436c1a90031000602580490c564bdc6c790b7101e12944888049009618ac97b8d8f00020abc17788b711c221b47e488929fd7135c2964f91809a012c2a6861b211915064d2865722f110f62a0843c9d7301340248eb89e37120c9574eb99fd611cc78d4e99843a0b8a6e9d30102f9364e173830526da364a476c5f70bfa09844764d5784be1d1a595cbd908322f7a34bc61309ba355a24cc5c709321a5c35886b323411bd633f86f4963f19443298499208d1cce2a581c30ae514362868b2b09062c7a2ddc03709c23e42275c4eb1d31148e02d8dd287db0fb42918c6f0b7a2b1a1f6cc790b762b521afc2291d710d061e68031070a0d041f6873306bd3ac602880571d61425e02d906ea0f3120c672498796aa09b461f477b84da2d4a397c4d708d50b162218468823b05ac4c382c50ef61cbc08e50718dd24bb2837c65d20c3111c222802aa073120c612502b8906123455a472794a2181451040ef8e861c9c0774813986a204c61e40c38186149a7c2c5471f0a28b270dc6e90a5214c470d852ca053149c2bb46e3898a4c221b7c081010613d41b786e298271a843528c12a02b3fdc6928d0908fe338a806cd1319f2139c69a4217982a285c0c88c6883830704125821681e311cc07850078cca132c06a8daa929f253c68f4fe987a607bc1584f699ed228842638c9a902f017440b42d782fe0b5c0634fe58102025421a4fd98aa615547774ebb9d761a2a7eac30505ce0b727e7c1e31dc51bf637e8a7d188f07740f08aec942313342648a10942b311c2668a149f632ea42418b9a86d70dac6c64fa7899e13cc25d4dbf8dbe36fc3704fa5816610d2418c6bd0d6220c2703ce071a891f6e305860916311f163ed87c50a213e8e34184f50a513e7e18d92ec9f2f270c2d34f95a106195c5294931893624c27c9c49b233d39de3308e769f231afc1f54f8f840e0a5a04fc247013e42748514db98cbe36e27c6c61b22593e2e33885b30d193e262e192ce9f0f081c86143ef87de0c9a7c0c027002a03aa00cc00d00323e027c2c61f22593e0e49d82630c553e0607581109ed313142668a3e9ec719646d04e9d84fe078474e4d2199ca130c6934d1d9a3a34849778d288d831b0435f8577111a0d327add1711fb13846708916a9ea73d4c5f6424f849e2f027a9ca0501aa2d82127ca0301aa2faa126c24f049a3e0278bc835124d3c5693684b6852b484c14a47e185e21f82788c5470d7e15c250dca47176e334450d8d329e1f045c8c047478caa193c32d87469483290425e4eff8ce63182777c0df01ce00aa70dc0b11c3537b633a8dec9ddb365c0504e35890238d2773c67725c53b7e1d98f169dbb181c9104e378b7238da442c1b5110920d626788349d070094741419f8aae067a069c55701a53ace265915a9c7f192c71f4ea9816637c270cc6f11c311e3e378878e8a6b10ac29a498d857e2632753c0b321d5241636d89049a9f016487443ab8a9a353a0d0c3ff0755008e15d81a0801f008c007451b8d0e146a0dbc4d9036d29be3748a6e9d4b13448b14b0d8c062c3274fc66322ad1fae17487ea9d3b180c7594e978cca4512749c65f229d3a2633992da80cb19c40324e8380223f5239ac16b0e691e4630392a6802f182c3c8400f801e005a28dc66f0a350c5e26c83169cf70a2498d479d8996289a276c4d5244506de37881b681e313b4078440f8bee17f4207879c9cd700f483c4e4b84ae473a720c2610be64522315c6530c5538fe32886590b6d38ee07480e1071d37f626c8613084a0f826dec4c506b612346de472389ce46aa37ac49d273d150e9bb862c887b14ec2a186f4886f0b9c6fe43378dd60cda06cc8c90aed029621b8da6806b10ec339848d09861a3c7c587fb0ff2200c3d687b70f9606f49578477087a144401a816301b202943918ee69c7317149244e35898639ea4d9c2eb1365) (ReplayFast.packedGroup 6 0x1a8c6014e918d0a167c91d83750c5d39fe07a802a98b70c2404c42958876035414a845898a7139c243811898873c345238cd1144e2eda51dccd11476310c6894a3b9e1a132c51d4c438d0e123450d4a118d7a11924ddc9db099a2c2247cc8f91422310a180c301137508260f882088f7f1efc62945ef8bde316a45ac6f1035e22d2704c20f19ed37a63789230922b06bc90d89150f1d187e30e861f0131249e493912c8e07479c11242db860a0b9c3418f1f0e0a0b6c8da45e189f61c0a166c53b0ce2197c70440bb84261782032c0650176366c05d8de9059a285c2638c69106713d478f476186161c1415d879306690b3605d8b791bd2285c63c8c6f106619840de86ad0eda1d7c40587610d061c1415d8d5917b22c441668c750c3639fc6394e518d060aec19b487392b21b7a38fc6811ab102ee6f480651ca202ec50b84c710e631a205dc0bb1ca21c7c2d481bd18de2de454e8833115939465bc8c7918de0fb4674ce17162112567288098842f33a436e40bb982a01946378ea1106612546f4866108fa06f47488217017631a2750cc6f00ca06f4748849718f2318463484c710662ce2748cde9142d380630d833306f23802735c0832041392e8918338878b1bac1968c648787392c73583c507863b2a735cfc5079a3b3a725ced11fa20f247e34e3b86160cea71bc31b20e1386e33d8ce9226923f61db88fc9bd3019421f880700c9378e80881ef0dc9377630d90109b9f195c32d8f9692af2f140d68099015a44aa40fc4db12ad0b163398d948177207c9c680ba80eb02ac03a400180020b1240bc001102d148e00085229b7f000484b4dbd800241ba6c9c00120c135660008d9299d3000470d4cbb80023f62638c0011cd531960008dbe98bf00047254c5980023bba207c001081d30760008e3a922b000448a433780020cda4ccc00113312f16000926a871f00041c74ba38002426a3c9c0010f25230600088c09427000487a4a0f8002459a2c0c0010b0126ae00089aa93770004807430f80020c3a3f5c0010fd526d60008de286030004180428f80020a3a145c00105152686000936a932b00049b7498f8002471a3ffc0010ffd26260009132835b00040d648e78002415a41ac00121dd026600080988bd70004800402b800200aa221c0010885019662b8ddd00ca17ac41a8c6f142e31a45bc883301aa06f440887b30e7e31822f5c701131101964c486e70cce01946ee81bd0bd63bb46228c6f131e239c6254947915a2a722f5c06505d226246f48c6f0bd6199c3738947132913b627a84ec8bd70c5439685eb0e2d265627a878d26ee33a24c4cc61131231bc4d08833132926862618c68932b26246278c790ce606f48e48b78931f1824625498980ca25f637484f523a525de27a917892af00043748ba2928f365c0cf47298e521f6249ac4f5108e32ec25d493381aa0d9a493d0350b4d23e626584c9141d236e8b0851680cb019462b48358996130c509406580ca2f646378c691622182c26181bd1f9e2de2032c0650cf620d426984a30e11032606484ba906b01946ee81bd18de315c62588db099220d4473cc690fde1ebc60e8c60906b1b9c251883480cb31e46378c5711ce3c7c62b8c6f00ca239e27a8c610ce60fb463484c320a206f48a688338c162c42032ceff07da315c5ec8c6f11f220cc63484c320a206f48a686010c0631d41db91791f1a10e40328c729067239c00087750dd2305449781bd0d06145c29482ef04ce0c7414792b1031245742178a6f08c649ac63a8a170c0620ca41ac4cf09ea20d247cc8f918ad20d638489270ca620d2495d1f50c6e4c4247ccc6f1bba06f46258c7911b613243f787af11f231823ebc0010d0229bc49941f589920d6c04686350c6e1f5c0fa4227844e255c12f86de92230bac27087a29207024c0408275004523f63088f8c91cf120c630406596f219c413f87510ac20192470c54d0c3617fa46dc60918dd235e2fa82e280ef01dc01c846891a301dc01d888c84df0ba413787d29187478c86441bd8d4206f463d4787a30612da2f7c48318c911be2088500837b11bc0de847d0bde1e1c634938f18ad22de1749296837b1e1c62b88b7063206f245ec4d3076e23c446d84ba916f1aa431f863d142e2de406a9216905f17442b9472598b21c946384753800241843a9802a8bdf133c37484f50e12194c8bc8f168bdb133c27a86570ca212dc2f7851689db1e3427685ed105d229e17491888f0f10fc268878708d1224e436865c8f0f1e1c43fc49d25ad21ce33d84d1092a1c22436c0011d411e1e3c38827887e125c8d247878002484406687871fb206f421f866b0d060a1c32e47878d521a8c3538bc118ee319c62f84871bb11c2600084f51d5a386c28b46f783664ac228bc4f52385142e269881a88df1a8c63a44638c364992169c4d3076e18448bc84bb2032111c096427986160b4a101c4f50dd214c20dec6a517b1063e83d851682ab153430d85f90d624992048c1fb1789023e05990e480ff18cc31e9164809b10ec6cc404b8de248ba000c001125501266f98e5f0a16396a00dc18f07c9000600d800108c6055200dc001057606f2006c2e91269002e17786830571000637b892b12220244047807f009a003400d804b0d06002c25082790c62000443f88d1134226ec4bb85b31f1620043a7804903ca)) (q (ReplayFast.packedGroup 6 0x34ec9748bbc99d72b5c8738ffa98cf15642d4801f0abe0a6c569c575144f196432885490e6745ec81145b18d462b4a14dc01f0b62070c0ff80970536157c2d483a1003e42241c045b18ab216a400f80030b6244340098025133116c62ac85a9133a1be42ba85790cb2319a14dc01f23de156420a873305360a7c2d881c3212615f400f8c450576289a622cc830b6633642618d1a944f075c00f8c4503ae007c17282dd022e289a622cc5d188916c600f85590b5216c2633c6bf0c02007c55591ef05ba146c6334733882a007c2ac85a90b6247b40e181ff221a020c04980970e6610ca641cac309862ac262ec5b3180e2ef46648d3a988b29f45f2cff314d11cce2d485590c26007c57387330a92157c0eb8be5204600f42808101066a1a1c379801f0a3616a42ac861315ce195c47d82f90cd2134c25c86c3022e289c35586a9188a16cc5de8cd918ba346a622cad71d82379422a8ab0944f146c34787fb188a49cc9aa8a270b662a3e69b86071695289e54782e9158629e451389d2951f2a3c64184e71575311632f87cd1d2e354a2d8c99d0aea152c0ff8083012e10ca2afc55f153a16cc639455f8b7a16c4566401f99d6007c2af85a909360e9238dd02b1fb1157e00f8ceb0b520e9423e85590b5215142b886bd11f633ac00f93410d0a0e941d08375234e157c2cf871b21c214048bd865b096d29f674b8d5f14f9157e00f8ceb0b520e942ac85450aea075c2b886bf0d7a180447d934103f60e2c0f290ad00763114085829f0536058416e8a19148a157a622c5590b5215142ba81fb0ae21afc001801f19d60e840f2803b03fa0dd41d286b1188a03dc08082ab01320ce413980b4988b007c67585a9074215642a285710aea000c0fd81e511f607f41ba81d70c024d0478d8a19210e3a5c6af907a8abf357c8438e970abd243e3008e96822316a42b88ae70c023a5c8108c44803f38c42d485590a8a1a14844934703f607949838e310b52156484493731be2075c30986010d0e313c253801f268a39f46228e96803f38c42d485591be2183c00f80850d0a15148449347215a1a1c2538c4f03f6079401d9373012e09d48a481d70c26180428c840d02220a7c74b890f1edd044634384a7189e04441558fc11da62d5200fd089003d40862de9021156138c69448558803f1514342934706f207f400f4df19be21562675c5a90ab238c42a28ceb268237c43078433010642ac0588e910a320e5c2ba82a5a15a0a940874e318802101428c4df18a8a370e2d4857099d716a4962842c992f42ac6f84c8198b24b9248cd1ef12312a3e5478a771b862a02555caab1902130c26285b3153d2aae5559021099216cc64b4ab5956a425c2438aaa956b12342418ceb0b662ad2662c6b51c612aae66285b31555425e65c85b31551421e6af8e971735332e15d8309185303dc1574be5800616a439980f5141d2f8e5f1848717c9307e6658487198122864508c290906307a58acb15091a2e1283dcd530abd41a60c890688e67196432882b50e660aca839c4e724a91cce399910c8373021404a81b8a0e31a8c0f644fb8d060c7427d86e09f7f45ac402878b0ff61dc41788cc91f7e430a837c0cd1f21320626184c51901418606a8d988503495414090729f233e44006483d8c1220f282bc4cf0d8541462668c7e98071a94601489f9276227a2c2c5850bf5319e522931092df125c0da896e9147228c633504787164c02810c4c309922a82040c081270d403e0fe8e4ca00319ac21f865c97172e2c2628bb28d7312dc35c865c9fb32aa42438aaa9f9f0c6c04c4fc586220c4c04c4183850e0ac415a831103053e5e2228447077e01a425d4f6589ba119426e8a9b8882316423543e78d0a4d1c22091a480d7134c1f384b700d6364a54cca9b09062a6278dc9b501c604325d4c3a71d491f1e20089c28abf3a7c5d4455b81c60a2a2acc6870f8e0fb478d91b30b722aec707855913a637ec3878ab0892b29bc71b84948ab316e40d48f650b72197c241843b0ab6157c6d386a9019a1fec2ac929f1509383e3ba8c6a8abf1a3c8b992270ff6157c3228e0e8ab31c1c13f90b30ab21fc27c8d153253d156e6d387fb0f5a156a7c7cf1f08221c1278dc68707da3c6c3e385b915863e3c98b8ab09f1f1a1c3ce91b29e371f1c2dc8ac313a63c6c55d403589ce00d27c3c6a525e93c6e3e386871e3646ca13cc2bb04f13c6e24386730d1e1fec3d685b91e363d969a78ab09e37121c261855ba55e156c2af8e969e3306cc460481f8c1a379a3e3c68707da207c3e38cf90e1e291c3438cd10906132c50d449589421ba42f085eb09291c26267870892970bfc4a54dfb899637ea619c68504b2096c6194f17a16646dc861481f8d0e207c2d542178dd2085a40fc0030f8e3c5c71b8687103e0fb278bccf90f8e1a1c1f68915158e34d461a8bb70f8e06a47e58cd10906369c3fd88050e0e1e2c7868c05001a4a7c17780cd1f1e0c92786cf871991245615d84a112293c1627a92b10a520c742f5481f8dd2136c250881f0bc217aa3e3c7c71a25310e0fd923a8f8f2edc5638c4319f21f1c6138c050ff609fc383934b16891f1e14382e9024e1e643e38d3505de1b62777c2ef00193b463138625013139461858e509d970bc47fd4c439a261a1c1f6931718853ae635090869d431a843518d309807) (q (ReplayFast.packedGroup 6 0x5d40eb811105de0c2c18d80b50022157c9b883a50d061c24782847d25e500462ac801f02ea044400880b50a8a0c6c18e800314de081c04c42a59ea60a5a103c6830b5242240f281c309ea14d49a340b59fee00440ba81d70ab2000c2d49131141e02d49b88c45073906ce55885b319b102d60ba801103ca070c00185592262283c844801f02220c540eb86830b520eac9a39341250a081a008c01f02220c7418d830b05de05d40eb8559000616a400a88fb0022157c9b883a5054a408c23e8e971fea130462281890dd217ac1d091050a6500462ac85a902ea23ec00f8111061609cc01d8011062a0c7418d81d7000615142b88ae70c021af41038a6f0132108c23e81b326e617ac05a81ad00d224d2211c6830e1106ce211801f02ea075c08883150ab216a447d854515ce15c4300820714de1afc35e803d00760c6c0018495036623e42de8cea884705d40eb85590b5215141cec90f0ae1081e32f8ff7040e2d7c08787cd0ff6369c5d24111822205d49b8839d0abe007c34180030b5242240f2828b03861cca10bc683042d0e762af81d7003e1a0c2ac85a9002a23ec81182a5073a14a4882851d07410e7623e8c451d2d0a9654785b317c9085e15d82b0840f3fdc0878e968223156408893410a8a05d400f86830cd2000c2d488fb0ae2180435886bd0d7e1b8436f92ed092a452484486170c4a1cb410389b502c20794509828b03f612c415882b901f6056a0b0c03b007a0582103cff702ea075c50c865f1d2e2f045af93110c6a19cc8aa8b5b04262b8a0d9c9b502c104469b985590a8a05d40eb801f0d06000c2d485710d621afc37086df25da3944898908904e618949a381fb005600ec08884fb013206cc05a851d054904462ac8ff7022105d600f85590b521be4718855f26e2267421182ef06160e940ba831d00060c6c2f586830942000c2d485750af20e742a486bd220a085a0bac175156a2aac74b8e930f160c941038ab1159e1a8c9788e9f156d108e718855f0ab2007c2d486f90d0615e435888730dbe099456943e78d0621cc36f826505710e9654a85b3186d05d614e85b302e90a7669b86051951068e07080e91331060e5b08bc91d962db20bdc0030b5215d42bc86570a92152c35e8c5908d1046626d811882ef0a1c6d741198de24152087c10f270a331a087c4c32091024635086a31a81007e2d4801f0122043c2af84930f361104811410f8ab2024400f84970e1e151426b85a925120f9c856846a8123007c2ac80910b66043c66c8d3b0d4204643008613195207b467e41198cde16cc5de855f0ab2000c2d48cfd0906369c4148805149a1e2c48a84db035230dc7868c0705d2049c7c88797019a03745078118821f15646f886010c1e184c0878b97174a354c0f68b86821f15646f886130c1e180404885bd003e197c00185a91c62075c844817b0942043c1d2842b0846477c0bb8c85184a339466e8b270d42358c1368de717da28ac7e2826e82ef16f40bd84a103ae31ac32f81830906323c68584c90d4205da0c1d1731cea115474b417b98ae31840de81ed189505de77187ef200e2fdc82e8a37052e06a4066929e823320242b940918122157c00f85590b52128408c8549204504662ac81770c02184c08c41779b86156208cca8d14f9043e35f86bd0d620aec0da8de9067214c441a8536812338c42ac8abd2112183c35f86bd0d62180454c934103ae151400f8669000616a425083a50746108c4d38361021e0a2c50990cd03ca10e40fd809118ba185c87082bb1c9a0b7407d80ff148a2a2c544853102c2138c08c86890539043e54c801f0ab238c455e85a909420e94211860f0d7a18049a081d7000600f40bb82bb0306043c8df859d0352068c07f817b1f2e17ac188900e8b3b38c42ac8abd003e2a640eb93410c02183c250803d02ee0aec0c1810f237e1a2400985a9074a269c35f86bd0d621514342853102c20a94258859f26262a2c5448617148a0a764e58ab3201629fa087c2bb04fa0a1c14e8a45021e2a2c5448189035221820c1c1771c6200f42ac8abd153216a400f84a107460d8430786bd0d6218049a0859d237e10e40c185590a8a1a1400f85a90a620a94271859f0c2e04622cec29d021e060e5458189035216720bbce31007a156455e8a990b52007c2509341074a183c211842b0c02075c2a28685000625ec08a8177031206a40da81fd0b3e060c4608a45056209f472e8a8b151221864e588610ecd2af654c923f0ab1272e24190071395046608c8d5b15792a662ac8a991be133ae9b98ab118cf20a44e94a8d9562120c55d4a8b9aa629c453981ed14e916762ce8a8b13932a7c26689c8951720a44eac4c9138d16766af8d47154e2acc536859d13a92a265498a89151641c45464a7d94fa29e254cc6130c024dcc53e8a99091e2ac262ec68503f602447488267056129f65528ad71562132496a429b8d7a4d3200fc01f0abe156414d847d156a16a462e8a118aea15e432b8a10853729f400f855f053616a424d8c5da112408a53ec5590b52007c2af829b0aea15e432b86bd144f126c232429b8ab216a447d8c6703ae007c14d85b3177a33644148c5d0142293214dc01f05360bbc675429b8ab216a400f855f0536289c2b88c6703ae31143008a7c98cf15642d4801f133a1be46228c6705de33ac2d98d371952) (ReplayFast.packedGroup 6 0x2a92875c0110d4a1a8c03f8beaa1d33fdc988417194d2183455240f182e203c24b5c3b712d5437604a812ca17b42f45a950d79d5a2dec37b861b1d2143461479030990f34043164725990e1c92864c5fd0bee188c81f4c0b8d4a1a8c60550bfa02207bc36f50bd8c1a32c2422c4ff10893bae1b58eeaa17728646ae4ca788160322433c867194d4166683848319c139f682c8e7ca0f341e46854cf58ce619c467a50b78c6a4122857c411145942a620a904ca14f23641f04ecb99ca3a2c7658bec9b87370c1f050a5984a120c6154d37980a182c57a4bf3841e33ca5f1cbe3090612345f9497797be13245f648bd89ea17b44bb88bd1a6d2fe62618bf8a1472ff42618bec97a72f4c2618bce994f329c3068b48a13b0dec8818ea48a83138c30b8540921f243c6ae40db81b614741eb84b6a04340845a9509b941e15da781c1b91e05425e8bf83e8a10f049c26a907b888a0ef425e50719d16130c4a74e8b99ca3a2c66e4f1b8cb63c6a652cca51a65419604180850c6131fe350936486e331fc304860b16250d161a28371145932963048cb0990f321c6528cd298ff2c843068c7ea0ab18448898cdf0bed32961aa83591949321e1ab8359190d4146376869aa09319848c250338b2a17e264dcc9b091a321210fc21f1c5140ae93884b88fb71f6c5a2860d194540863058d3296fb016402f807d01162df27d2d0e31f49403e7b4914ca01702cc20184309ff7018c8794ff5958610645524ff380da10d219dc30f06753f663088fd09fa740d48e685909fa313741f447f38fe63972714c8b30bf1385681a85930b21341605792a899bf098410f4c779c524aac70a4c5598aa341466f848118ed3f062008fa48683161c1a04fa1855204327cbc0b3223d3dbe7e98fd10bba3e8278dc659069d3c5688191cd22693c3e26789349e1b17049244f05883232c2219c0b108653a6e12d862c9bff3a6c6ff4ef781d24b0a771d2dd0d193b7e4ef84cd16253b4e29f861925de11b42c44eb1835a1e5a5edcbdb099a2802748c4fb0d06133c4be84f50a2e032420583bf126a009c0964b7b8d06145a37bc4fb14de38dc14786f701310e3e8e0838f14252cbe355922525de0e9c8194b1780ca2dea243c673090e4532073c5391eb9037e2bf885f14a6037c0738a0e961f2c5c5928b2f20be2c3a741c9e701aa2c9231dc68d0ff61ff43e8863a8407133c10146418c82117261bc35503792cd621d8c368a5b109426c86e909ea14b2594cb2909062cd267dd2851b292e3666a848319f52dd65ba848f09122e325bacb7509062dca73eccbd0912315a73ac4a1268237f42128dc29c631a1c2e84e2b899232ca6f8c60715d12b964148a208f7f2b842618ae4827349547878138803f007c3df4de78d020b5c32e4dc390ae0e7a6d7c4f5214d35d6351865f2335267630992cb1339358e21f916d0729356e1368b309aaf17447eb4d4781d203845074d378ca614a2698c4c71ab92b6e3518d5c94bf297c2d081dd15b5348e3038b049a2f181457d4ceb93ea1f320bdc60d09920d540bd4cc388763bda650c60513b92b4e7568ad2993319947904c3384ae30ca2f0c6e90bc125fe332924083eb12340fa46558c6625fa16bc65505ad32263788e2a92df1bc44b748a789aa229a58fc5c7163d31d62698ede98d7009c74144fb8dd213ea62ec54915cd31260298eb085ab0b546ab4c4588824b0211ac665046930de26190d6985b1a8c8aa463b8cc218ea4cfc4c3133d07a66c881e892ff1a9c4bf4a0d84d22832610c6a51dc515ce3098572983f194c6e742d78cb60b5c4234bdd9b1635725e2c06f007d17be2f78489091e33025d4cd23098633825c7ccd50986345a5bfca451ab92df621a823696b701b401b4b3f8d462d3c2418d06935f00446ae4835935e20d42668c9896131a9435182071aea280c0318bdc95e7130c55f4abd8d022af2569c4f514de1ba4853862717892af6313859e862f1bc40da8316956f1a043844ab58dd60c144d64aab819a4b0a4f9caab13e613244f84aab899613345be4aa19d3e2e924e7c9cf099a2a8a19dd127067516c635085b0953313345234a8b890e2e92544ca891456131c6634a898986132c51f4a83a0ca337253eccd11487120c67c4a3d975e12345cb4a2f991e1814681439d873a32142668a2a945300f42354a258886289a504cc1f091a49120c0c129141212ec32d8180941304a425e4a078d4a1a8c54149d597ce13245ed49c9985a130c61048c1918227224e5d243198527268288a28938f215c1d049a7938e18144e849999636131459f492ba2d22e3c2648b7e921f243c51784c91449243e26584cd191123e650484cb0992281a371c6e31542131c4e348c18996132450e48618c0e34c2180c2e7060120d64d78a3c9013272426589d48e67290c2668ca082eb133c0ba46898996035490a45bd8d0e313a0bac65102e9167662584cd142d157e2718ba88ab315645848605161d1566303860d18910b5e27a82d70a5114d65fc84c517b514ce35286a318110eae0ed8a9c82f705ec49543a598ea181c588439d89961324510417b8c7a115a00fc489091e32da008c011262e16a42ac80110abe15140bd801f0d0642249a390ad258505ee008817b0ab1081e35286a315e505d632b84f51e2a145a088c6730ce22e8205ac7c1220a1b72008c01f0006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274208aca19162a2e144a685590d2244ac3fd8ca10f5a181c0bd8a1e80eb2234008928500ea146c34687fb073a197c3e68dd1167d01d6446928500220e7403a40f99b823574319863f0d46354c5a780f90d122952089cd5d0c6603e203ac96500e903e634587fb229a2e7461b8b4e80eb45346e086a31aa62d3c8958a54805b025c8424023804640ac0118075269e00b2075c6571a8e153a03ac02d04f2008c48a888d0022028428d8075148a4a145048be30a1a1c6c53b90e880eb02845229285021e4532016c0232056008c98b802d0616146c03a8a19111a0bfc008833114320b0a06cc6571ec500b6011931700ea3fdc011888d057600b406c8f890d7e25848fc8e5081b33e3c38286830dd60aec4ac8e9b01b100b6011902b005a01d450c8075111a004423380eb05760b9c8da825523de332c4b182af0202438c13a83390a0220ac35984b681d70aec19a89610202495c2bb402d80ea28640118011005a170c7c48d8b0c023572016c07514322234008865f01f200b4522851b0d161fec12d87cc805b0aec17383f5236a47bc15780f504aa438c8f2802d002603ac08a40f980ea286444680110cbe03e4522851b0d161fec94287cc81f301d450c888d002246d48f7851b18ee16c407c914c80eb008c3878113111a0c2c03a8011073a0cc61968dd120f10cb65c28483145d044e01181131a0901d6011870f00e90b0e522914d04b72e144a6833d01aa1c9a03ac023111a004403a82ff06162914942839d1b82453431b86712056336c5df9061149d01d603a802302271bc415d81b506721afc7c482c280eb42ec03a40f9970a25344d380d5067901d64468011250a341417f8a450e29008e34380750046313c063c47d25ad008e03a80230616341407c8e7c804701d423e8023018e044c12d85bc82273224805878e818f223419681130046436c19885450d0a374c063433180ea11f4089868707710cb6089802301f3135c378807508fa47e47cb90e31fd614dc62f832d06620abc4b180f90a3d044e73e80748047044c011807508fa096e15d80e5034e0452011c88d00ea044c01188270d0e096c36085450d0a031e21f84d1018e4002360c68708fa0ee62e88a1084b70aec143882f087e46fa089c0750d0e044c8a28c4e82271a1c03a8c4f0d0e01d412d847d057637a40da811302fa1b0212dc2e71bd2313a03ac25b04f201d212dc075263e096a19ecb851ada253212dc075111a4a14008825b0142043c5bf425b867a01d47cb83b90e56138c378801113660bbc40c825b0af338ac6724075867a01d48fc86871ca21afc8a1407580ea22346e99285002229148918579195e0cf22bcc88d00ea374c522928500221c5212dc88d148a4a140088e0f229901d619e888d04b6223419e8075195e00449428f69228e46d48f2838b0052332c8718501077e3a92233ca45250a38c2161c3390d7e15dc2bc82c31191096e375830b0d061c1412d895880eb2234942833d08ce01d400886870ba22c2438ac39d1ab9119e19e888d0d0e46d48f2854b22110cf619e82eb0d0e0aec8a186b10e290de61bc85a6867b355c808914106161c1415d833d066a25849678595055e258c08080f908cd45066ab8011111a374c5229141250a448a8a0c6872282450a808cd570a8a0aec808830b12c215da85dc30b1a0940466ab888d1ba64a140088a45217645049648d5683ab0a240ea4e4d8d0a0e2c11190110e06025c6e74dd38d0a0a1c17f91b5182e0e2c6e98e4c9aaf1a1c6ab86b12285355e6ab900f85d60aec38a41a3a212195c0d1854e9aaf0aec4468d570dd60c2c341870510e603664b0826501b1355e6ab88270a361a1c4469285057600444178a45201d451e5228e318a3645326abc2bb0d0e38c425380111aad20be17382ff10422584328882e9c6345047188578a28b0bac6f451418d7e37a615d8de89a0b06d415d833494ef24ac0ed8d4c83f307e47144a738d0a0a1c17f8c170e2619742ca84b50bed0cde1858683066d05ae682833c820b29dc4cf8a72817313146e84033a45242cc8a590fd006602e40b58104a27b2b0c2628aa4a26f028410392850cbe2cf490c8b18a26718146a0512f95d218345c3512b81aa35b692d8d6d0d1544a631e8d5c994332844f3512781aa36e2891cf691ab940ae2e1937e9b8f197c00886910ff6371c4fa8d5d0d4622345e04dc78d4e2ebc4fd8ae91b8e2e1a657cf9712dd2e7632f87cd1b821a8c65740c7818e40aa5bbcb7709224de25bbcb9d09122dda88fce310df1445e1db89a5145a10141f05115873a3742888c45721ee3704672510f99b232f41b28c569d973b2c61251098ba215d2578caf1099a2762533c66f0d4242e46ca87fb14ce4bd43048a6094cf299c3068aa2a1eb43d457a5107a22a2cf2532ca650986298a3bdc77b15a944163528beca1d743ac6ae50f9941e36f20aac54d0cba055425788e08e8b186c2be4529863a3f3a28ec51d051e07ce18d8528838307cc3a281c0924f153449350df93ba278482f89da8ef71dec61e4e2d8476437c36846238c46188404c4c2da3d238b4616427b807609ea87bcc850c1a2c9a87ac60d17bd43b68768ac6844f479c113430d8dd60c349764de7887e05d46f34e159c2a174a879c5c31c2914b6249852c8da70edc26988510976195c36989a4a1df195c2fb50ed8c12) (ReplayFast.packedGroup 6 0xff64fa8a790fb60fd6574837183ba044a1a6c08d0046092412a8ac700461f6c64a8bb7180a30840ed8b4484ab0b9c1fa8e50849320cc04641998c3606620bbca0117ce2fd4241912a82470d6c5cd40f98576252a05cce331b29023601180b9011a03e443380111c2e375c53641138caa42dc6ca40f99792023605c8023011a03e43ed8011177229a485c87fb03c22aac4c940f981722ba40898b8701f213145d740f9802242e407c87fa822702e40468b8714f22ba400890b90ff61f4459d870f16f1023600890b90ff61a8405c8023011a2ee408990ed0a3d044e0088bb90fb6092207cc6a125e9023604680110a4242e43fd87d10699023607c801121721fec3e8866f15be2b8452e860904aa245404640f980220ff407c8bb9022618241b88f4701aa277207cc1a3002242e43fd86a125ea2b7c57089d70c12249205cc0231a6a004401186a10cde42e43fd870701722d1409187db176e365407c81772182124a07cc02301f2004485c87fb0e0e14c42334123968a1a1400890b90ff61c1c33786a102461f6c6ca89cf13ee4d2c860827d17b640048da854d208d048e29784668173004485c87fb0e0e19bc3508023168a152409187db01f205dc05c90c11b2a124e5ab853481732e0405c8baa8247008c5a28549002242e43fd87070cde1a8432f85590fb6048c6ca8493139e27dc0ed877e8ab3008c5a28549002219bc35086870b9e1f6c6ca89cf13ee1ccc50a81db213a3dec1b28cf88a93004485c87fb0e0e008c233852f0a631f6c6e88b5713aa43045c084c9172114be85c87fb0e0e19bc35088c11b2a0dc43068b81143a076c763408d811a0d6c275856a8a4343b435090b90ff6119c28f8bb914f1147e5308a5d14c6132497f446795462ab42648a6687fb2024533434da4722e5c1ad8b8685930d6c5cb425586b635ec2b581e115b909266eb8dd115c2132456f41a39e2627ca0bbcabf154613145334123992a1f32089cdd71ba2275c2668ade81f30394442407580b6017c25d404385d64a5a011c023018e01d42a2802300221a443fd87070d0a10fc2688827200211a4403827d019a0a4c6e340339fea2a72011c075205639f403a902b00ea223401180f90a8a004433485770d7a1afc01986910ff61dc418c8e4d03aa010c0878c6b0d0a19a40d48e3709f629bc9008ad31f4624d404c8977015a0bbc94081170592038c13e90f88087008c03a80f9111a15142bb801100660c64021928504aa357474b8467040d010e011807501f222342a285770d621afc008803306324a1471b84fb14de480427a8957019a43aa019c11302ee043c34887fb0e0e068c09785030d2220143c587f90f6e25dc01980550246384417890c30fc237ac05187a704920ff484a8043008e256c290897482ef1a143348287014205dc09391bf035207ec9298115810a42ac6e74113a50a044c08a41a399ca13245c38aa717c2430458d41239872084c58241158d221fec3d69129222103e603a902b1cfa004403a888d205615142bb86b101f2435c08a40f9a50a0e7407c4075834601d49a7834d0246223403a80110d221ff40508255250a44dc0878d5d1d2e119e0ed8a06869b048c7fb41a38d0e17441a680752422068a1a6d11f02464a1434380110ba2313c34384a7021e2f7212ac92b129a2d7c6ae412380ea048c44681a904a90cf637486dd224a496212acb7b1f464ac418d9124824701d47e58023024622345229285067a11f403a84db002206a428d8d9504aa138c29785310d6215dc32b854923be36a212ac51b0d1a1fe47fc8254867b2234091802300220cf403a834d1d9629149428d5d099206a425088310856119c929434d80222234091802300ea136c2bb8ecb148a4a146ae84c9069a119e08b8bdf0af22e1c7ad8c1a82470cf444680750046119a065c2e9050e048c06e80f52006032a233c00f05d20a1c006812706260c4417185eb094220c471e433d8046004428d868d10021f7444692851cfa0cf45228ecb1aba13246478cb31956312c7278ca8867b2234343807509b6049c1a6910884ab25dc2bc9063257a40e4491403392ee15e401984c9170e1ea460d40338d221fec3b8870700662e5a03ac46704aa004428f888d00ea156441a829d8a66357203ac29d0d0601d40b48287087e40049ac85490679095612a829c8a6f16bc6ae451f911a4a1214ec29d08cf11f496b8074853b223400886910ff60a7428f928508cd147e03a829d00462234008869110061f2c28f85370ab31a8c8914537978220d45558dd88a3f18148998c39145e1c9c8398d1e88cf3da45ce429d80ea1c3c2338cb308ce01d444680110d221fec3f187f91ff20a746558ca90fce157c912429d88ce223414e8cab0a7e18645178e891895119e44680110d221fec32f84671a823c8452c44678a36223434380110d2220043ee84671abe1334528859d146e393c52644678c02450a1dccced11450cf662c92c28663306468b8b028587033492542818d421a8c683425b8d4a1a8c5f5417b887625fa03ac88d002201d450c928502f618cc31f86a30d1a2f043fd8d610e0e3a0c9a58ab913a637ec557407580ea09564468e9082f736543398671174228d48938cb8822b1a1c2538c4f0022008c08a8a190d061a446ae8e930ff6200c3518d7d0f161eb43e58bc1161e076c5608a930502)) (q (ReplayFast.packedGroup 6 0x246c63d49ff96a6295c40f8cb08e131a0c38449f9a206215c1be89f7868e12da41dc85712a620ea384c7090a3a4ac24e3d341084a271c6fe49f58f6e11e24f9c1d7111924d63098547111a24ae1db90c891d724ac4754295926a0a5234bc6970a962b9a4f8c1fb1b2527be242860d0832203234bcc5d18b21a5a4f6ce3510462f0a4f1c2eb066d277606f802293ab10fc4ea49d78c2e273c83849d58cd64c1c99e49cf8a8e26924e6c5c713192716331866516e5103e203840e9377348c61c49a78a9a0f4c819499389c23ada4bec03f141d25d63318665172d259633186651721256e2d585cb1ed5256613983ed0ba63daa41ec6611079252e69284c319c524d65ab8c12852b1a8431f8d291a1a339c52d847f052924ae7c98a22842f182c10b491583c2461a385c4e70cee1a848d6913b0e151b2e3658bae91b330c42618c24918309b457447bf8aae13ac2618bad14ca07843df47a191821e8453448c183ba078c53c48a3a12e10b244fc60b14d10dae33f8667113e0aba118cd8d06d608c477848938d621afc19f48859a4a131465848678106184445e806d076e434241bc28705fe3ad44a5483585d6069c2a044ef98c22de463d84ef142d2036350880c8e4b10b425387248ad7213c2b58ff3209920c601d88d8905f40d41f4482b8832410a40ccbb11aaa2e62392c725189e1f847f0463b8d0618ea404ca57099a32c23f6c49d20f91f866928f0518f11f5e26e90a71fa11e6e3089179076e189210bc6a1042d16be1db904d109e415400988d8842f078c2d741cd85121a0c0e68216890f2ebc5b0848717491e3e1db90548eff0ec42c245af8cc216ba3a9d22b1589121e35284868e832ecc2618b9a8e67308c2618c2e8e4f155c52f47239d0e2f0238ac4c51dce32ca371c685051645ec15981fb1cfd147627d86830a390de604b826706f11b0662c92c08cab0c74614463b862a1c4a017c02f013b02743a046378c2240c42fb911300da205a092c65710da04944284625a15e17da302c5b908430ba42378657084116e630884e105d216e463e846e8b73049c3694427884e42022d7c7ef264241222b5c611012e0ec41b985848ac713f496f43738c220ec4202883a868b0dcc1a244438886224a2b0c4fd0c4a49922afc333238a0874015454181c61e7a29ac06d109d11be1db87d2884313841db89a51b5a0604237433b89c20edc09084ba836f486c0d786f105d61cac0db87d708420cea27cc0291ce10e6e1cd846487eb079c04643ad93f6132c5cb435b8fda150440c43579b22347c3ce8cdc869b182c574417783c227420bac9a522f2185c73c40b9804602e4651834d004602e40ba8c95176e00442a480cd25860d6a0bac02301722a6401180b90022140c1a68dd1075a0fd43398d950d4a13e42a48dfb019a0d5c34180110172008c4be817502ed0d5e6e88357106e464a27ccbbb12fa2d721fac011173e152406680d5249632da1d6c0111ba228cc52486731b2a1a944be8a0086e30a3429a435b8d0e29f450d417782ee2d721abcdd119aa157c5dd42c989f61a0c31186dd24f213e47e7412386b6117205cc12305920d3405c8dd70dc60fd205cc0b9170d0d3601187da8593209c091c011024627cc70b8558824702e400880230fb6048c1648e170a92035458942c9869a29c2091c5af13e1044e06a82970ac2359a05cc1130172182409184c5099a0dc44fa8dd71399068e3398ba4824702e40118609002218141ab8065262e044e08980b9024625f450c4123824600443048e171bae16e2091c9f30c12004416486048173044c1438609002202e426681230346385c2b181bb0ad606ec00883ad0022295452590b90d0a1fec71790008ad70a1c4f286850a9a40022b1c0111c2e1334262835713c61c3c4dd41a3899a182400889ff13ea42e421f87fb0fa2068c0dd85630ad614e4342900083470d5c3cd89ee8247068c40440b98022023401181230c6e18246e889ff16e218141ab8b17017218cc34684d1087e4b5c96187fb10061e6c23e80cd0e6e1f2c09c8bb28247004409180110c1237446eb860506b62aca31bc60907eb004431d43ad947224fa1b8c68302e90b363d482f11c11044e3048011059a375c1b8868302260eb44fa817582ea0b5c80043ad8c12375c1fa41138c12068c089860503ba0d6c57043718c12375c1b889ff188e133408942cd8c1200440118a791c2e15741d686370cd6195416686c1098a13344f18de721411b06304863a8cab004470b860915e218ee55585488c6f004470b86090ab216e6302835b14c50eb600886091c2e0eb435285b9099a27122dcce171ba2423c6ca43ad93b20eb457b43718c120eb44fd41238c1227cc6e881230c090d362dc8adf069a0dc231ac20f058d181632f863b0c6a18cc76d45b195b227b40318b588b5f385c4ee456b970613344fc455f81aa15222accedf0992132c4ee45499b7218cc31f8d6082ab1a040aa45358aaa36d2298c4d11ac501fe354807e8a3f183c28f41d58aa20752297c4412105126658f84988a43196c6df406b80fa01aa10bc30b042d0b6e16d8c16852b132c14a407580ea1d4a1b7c6e906dd147e04b8f84849319dc391408d811a1bac185801113660922249c62d12b2102c20886531b510ff63398aba869b18245c3424980460d3412487db07fa375c233ce1714d1) (ReplayFast.packedGroup 6 0x206c37583ab0ca619443cd43ab80d60b9c8da821d07430a1c5039300852b012c0088d6482c30eac48b407582c20792025d1b504360a1c10a82ff0576240c1d084ad00960cd40d883bb0131012e5ab91b504360a1c10a83a105fe0b9c10e806b140e0aec4648269182e394402584ad09660a8c15780c502d6445c03a84ef03ae4c1c6ea89ff0d420a545e544ef95aa1cc42bb85ca87430aec17f83a0895b0bfc17391b5043a0a1c0358a07057623244b182151ca205ac21ec625096d0eae1d5890b26322baa035c54d0d0a46d410d8287042a305c094806b077612d404c865d0d5e10f2035d1b504360bfc15d806b07431ac44b0843d04e901ae15182e705fe0aec0258685050e15348008215236a08742568c1702524c045ab84b10c9a44b4539861f0b3623ec0d881e7066a1e4c03580b907421c92256cc1702521a14143854d042a197435b86af225a187c21ec1b101f105ae60b8287095212ac256816b0d0a153435c416b85ce1acc17f86bd236a08741438a07057603e4464816a87e30cbc03243cf8c1e151c7e98a1111f50eae564890b168d08a64308b4883bf267401141cb85d619a43758992837b061c4c740658452072c63c8b79037a2f6403281d721661db44028eff0d1901960de8bd90396077c63d8b7900ca31e41d5802304fe42cc780876d08fa20147ca868d0eea16f21d5cb1107562de20dec1df18f606f418c8a1683bf072c63c8a6d03be30540e58c7921721fec38383cf16f2075c8598bd9037a2d5c50b43cf96f2072c63c90b90ff61c1c1e78bd91622430454e43cf839631e40118613037a285c270866903be30544df83cf0a8e02821e7c1cb18f20f2e529802285eb185c50f41df839631e485c88050f162a7458881bd142e1b447cd82ef001a2f620decb790452072c63c812f03be02e40eb859d0cbe06f417a83a58d5a4bac6ca42f583be29dc62542298396004463c41df839631e400881df18ae132c11441df839631e400892c3019a077a179d06d2169077e0ef81cb18f21524263882718d1077e0ef83a4845339f489541df83be31bc097822083bf072c63c801119d1072e5bc870118d2072c0ef8c6f079e31ec54e81e104520a8c6308bd920761b32114ca9d079e31ec3808c690396305463086cd104a1e2c27741cb85de08a45ec83cf05463054143867f03be31bc49781bd057e1c0438982b318d2318407682f30d361a7435a85a905ba072c17a8c571eca2de46258609098a251a17acc6918f63184273867708fe10ec23b800d0f76285c3e4925485e70f3c63d84e70cee03b40ef8c6f037a11f424e8c57098610ec23b87b925ea2c42151c67f0dde0af441b907c84530bbc1e78c7b05e230545bc86ef0e0231a44d987ed126631820efc2bf0cfe1c0463481df05de31841148c150dde26cc83e87ed16f2285c41b8c5701aa0d9c5ec42298e0231a41e78c7b18c2139c33b81df05de19fc15f892d125206f417882f305ea2f641438713056603b4114847d093a315c331843b098611dc3f287b90f761eb43e687c9255e4acc28883f107960a8a114c69b26a233120efc229079e31ec3808c69125a24a40de8c610cee1b3440e87070f5a21fc60a82ff20fa38343f68b79138a2f6423e8c73153a315c13f81df0876280426192af123e1f343f88249079610f243fc3cf18f61c046348c610d9a20943c58a9d09df1b4458842298e0231a433f82bf079e31ec2778c1504522f6414382b301da318448d887f18ad13be3808c69079e1bbc4d987ed09de315a114c70118d20f3c63d8a930ec61e0c8618b7904fe0a446308bc3103a1dc487e822916212a4e3808c69079e31ec7fc8bc318c1287633e8a1c879f2de41e78bd9153230543808a92953319ec15e8d58952731a41e78bd9050e0c5433d86e70dea0afc62b8319101e0acc50b810101fa368a499cc571266285a1e7cb790dce19fc03282bf143a31cc407847d18c20f3c62b870118d22a741b380d701a22a4c8608b10952719e421d84c30cc624b449481bd0ec61dac3b6897f0f661ab4957843d14ef183458849e3857a278a0b9c173178529b6637806518f62de45368b108227132c0894a7184da1d6a536c0111771299e8dd90088ae715cc011475b83b63b743ad90c086f3098c1bc4a65943630d238cc7a119f102de05b8718840b392474082051c45298e84591de8e4f39b472282051c3d168639385a116d6076c5804a2d986a291c0c88d1292832c844a08b9084470284111454f983a153a31bc0110cde365231acdf7071237e20dbc4f5036d16e62dc89348a3f134c308911689db190c31a8cf688df1ba4276418185d2135430883b708de36b40c0864d0cae407431b441fa202147c81f4373911a151c9a08613145a1644042841f06e608dc01d807094c340d44a983e094bf1bc4524c66914910b4e19d82d294bb19946d549198b2647320fcd1ef03f22462210c221084215aa1eac3d519210d26593826d184902d61a480b494ab2aec527cd5b1855292e1368e2c924f186c493434b8696477a524c613200928e633f905093573aa44d54a3581664202318c4050c6128ce35991f29447104486a4a1f80221e9a50ec5c10d31286e563826d1689286685883a08f57132c3d54a1583224872508c5c310ae0d143e085909413321c89a4a07a3de443416e497d92fa15da500cc6118d2))) (q (q (ReplayFast.packedGroup 6 0x13841f483b307d600fc9378127024212d404c8683036e07cc6f188a30d5e1ad44268c7106361b941328ed10a8200ac145936722f6172c811403f89c249bc0c4803f0c9a194c21f80e7021e023c270926f0c9a1b9c00289b507d212bc680410f909e00140a186d281cf06dc0d6408f811e12b4073403f8d060514270926f108a02640db803f0dce043a0a2c84f02862142087c4ad011e201c0c480e79baa01d4073810f18161dec356878b06522a5c5b78bd7160e1d6c61d410f80ea0044087829c81cf32fc9a98be5137649cc008810f0d221fec3fc88050e0e1e2c19490c5149e230457a8673087625fc07390b2807f023c42284e124de02640db812f046e1aec174814f02a205140f992c3109e0fa41f584e30e060ecc813831b0dbe4bb413288570d8a00fc08ec2bf06d100fe1398189056e0ac4157827d0516040401f83a303ae16a412b8fa91f32047479742b784e6062407f810b0572408c13e828b0b5200fc0eb8257202a3ccc7ce8ef50e6a3ee2087c86b021e22842868a8314e22f8a12bc0750ef6405434887fb10061c1c3e582910a262eba11bc0990e824a5c333864f06361b7c97686230b9616ac6c380ff07cd07ce18d86e0836f13d40f9408f834e1bac04784e12032158c1758e3b09c249bc17586eb1cde28d43758275061e2e4a047c1cb0dd61adc30881b7056e3bb432986570cb642fc0f3834321b6438c8fc82bd0ca60f1412b808f1a9e08dc32043438dd60bac0d38e3a846f08dc2dd42bda50620d46de4237a4ea12d411b42b789c244641758e5085071bac386423b8d7e1ac4725889282b31064032410f947a2062082c6670dce3bb203ac159021e2a242568075020a1d4c5d482b704750416544810f095a428c6418075020a0a0c1d582bc820b320c03a9107056e0e3203acc831a420d0c08285a907e2043c3088075220e1aac46c83cd1f360bc40ee87850f061f443b88ff909da15921f8c10f076e01d488389cf2202185c10788d904da3e6c178878525461dc431c82c68687043c1f88a88820b2a2408784ad2146320c1a182b709de441c13688fb020a348478b86ca89df441c5d4838d85e23f245e042b787561b2a141c0750e6508ee60084c317e105660ac8011056e252a0acc2830d960e34334810f1512252c3738eed214613bc6418547021e01d488386ab03b643043b4815911e2083c11d826d11b113be641861f075701d48838a7111b10e3688386ab071a1b2c1d5859d09de078c39491ae87570f343338a89021e1b9c7768625220d0e36365810f220e2a241c681e3075634e433386e70a4609fc859876902b2142c3c886b88a17142c427806102962fcc00b45239512043c256866c8757043c54483ab07e312b485143aba20e09fc3c8810f11fa187a1c6c10f00ea441c54489c90a6a12b447e85bd0e2229c439242838506320a1a1c07511b10a0e14186ca857b01d41d54283821e0f0403a91071512076c14184ad17a642cc3b6880511421a42141c1db04da06ac346863926961da40d9c74f041906ae13681db0d561fec40287570e0e0a0c120400d85d20a1c093800d05c60bbc1078a4a80eb01d408741058f7e13ac261894080eb01d415e80110e622a2488384ad0d521aac0d586610ea619bc0828e171a9a2bcc4a041ab80ea0af40088731151212b42d990b90ff61c1c1c686ca80eb1d0c0d9873109822a249a08343075e12b43cd85450cd21a1415e868705d6129c81a83f110f6169c0f2807503fa057c0d5852287e3325c1f84343951212b43cd90892682184c334868509820d0c466828b03ca0f8464b87c710f51e6e1db841e8e8738940d947418cd2264a398c279151114d668784c319990b4e3758611076e14d41699017203217dc2fe8e13102d06ce0d98c828b672e3c7898740871b441c3558dd7218216f20d9c1b3057a0f3478986ca83672a2425690a31512072c69082bd220e06cc68d85b321721fec38390c10d9506ce54481cb1a42275c15e84c303660e3465e42bd857a1b2a277ca89193a12b427742bd857a252c544866905d61bbc4c9810e857b0af41e6472595e62ab2388cd110986333a320cd9f11cd0af654484c105d60af4734894a857b252c087910703c62a242568611214609fc30f8213057a0bbc86c42bd8c8209a415e89608d7334642618cd68cdb2fa42618bfa8cc32a042618a7e8c8309fc88381e312023b72314cedd206e1d62312c1e30d5646bc3ec876d2166428a30fccdd0986347a2decbf917cd167666984c31a2913be5f784c317fd12b630280a0879f061488e43cd99a2130c6894283a6960a5c141878b0da243140b28711098601e21d5cb6709862da21d0c48120fd0d066ed8bc6852b1bc44d94231843a067a10dc7b30c810856332920c832b19844b2416b84623baa094ca0f15cd01ae00480a0809706ac04c40098096004417391b5043a0a1c0358a0702d60a8c14a85570cd2151c30786c30dd60e84329866d0d1a0f3c400874f16ae1e6c468808d03ca00f447d85d1070610f40eb8c1702520b9c36186eb137e46d410d8287042a0bfc190862909660eec04c809b057606c419a8269016600246f28ef91b763bf46c683cd193d00267318e5f1b3a00247a28f4d1e960d047a7400982ce04dc0ca87431cb23874106800887430b9c1d0429585ce05ac02581e7011a0a8c03585cb052a) (ReplayFast.packedGroup 6 0xd546b984a100c9002e00d860f006a008c0eb80a5170e235451e80a7225e2ba400591011f1a083c0e28bbd0ce2019c6c987d313f6018c11f91390eb1019e5748035225e006c01181d7170e00f401d8011114e498c4fd87fb00c6116a005c01b006a008c0538ae9225e029451e8b97170e1324005803d0076004445389fb00c635246ae400b877a235400d80350046029c574912f014a28f45d78b97170e132433489a1174a034c10e81c302aa3f5453c937116da09cc1368b391b06361403381030015034e00d803503ca008a053cbaf006a2e945b086a5170e44bc67f4035803600d405d80a7006a0edc00d8373084102ee2dc8220814f006c01a89cf0a8e23c413088d5014e22f438486210359029e01a80bb076e029c00d89cf0c2e060c0c082208177006c01a854709a6184c33489bf023216ba053c01b014a2e5c2478a3d1bfa019201ac0a5172e3ff4052803500de0eb45e086a3002237c46ae406f850e2e5201acbc1014a00d41d68df117821a8c4d74035974a2d845e0801b15d2084c05b80110d221fec3f187710eae1a8c3098669014a2e5c339899f175e04645b6806f074e00d2037c5e50bc6190c30b82c716f62f2201acae909a6184c1f4806122ea08f200dc0a5172e197c46788d3176e2e94241843b0ce6369c3fd87f90fa21eb43f188f7002200d400d8bc11a960484351853d25a20d741a986ff15d2034c0df8b61042602ec14283a90bc9006e0538baf006a006c5b68bb7174a02945cb84831b4e1fec3d688f7170e004446a818116c2033c5e4806f09f6219c16440cf85e20d6a053c035176e2e940528b970906369c3fd87ad11ee2e1c00885030986049430280a6806b006c5b68bb7174a02945cb84831b4e1fec3d688f7170e004440187cb13f600d45d781252152285201acbb7174a02945cb84831b4e1fec3d683ad1c4e019447b8b87084a1284211904d1792352c6a98636803700d45d280a5172e120c6d387fb0f5a05445d7873f00ea200c3e587f90f6e19cc21d88d313f6033c15d81751792139c62986d91c8e373423b825307f605bc00d4175814a054403a8bb700221a0c6ac80a7869a121a01ac0a5172e2e942418bb71b4e1fec3d68151175e1cfc19088f7170e04bc0538605006a0b4c5e44151976e2e940528b970906369c3fd87ad11ee2e1c00886730de220cc5e4815116f2389c1ac86ab075a06ec0908bbd0a9a184480c817482a32e940528b9709062edc6d387fb0f5a23dc18b8b8682730c5c0324125814a2e5c24684c31782352c56d40a58022029409280b913f62e1c4138baf098a44bc574927f00c64c5c5bb8b79085a10646b88d5c824b00440528b87104e2ebc262912f090e209c0528b87175e13148978dd106322f22090cbc1002224fa052c43f100e02940928bb6814b029409c8baf1516004434887f91ff204840a88bc9087e34f20a8c5b9024304e45d78a8b00221a443fd875711aa03ac52981d715d22f0405b80a116c204845e481cb27223b7209ccfcb014b029411080b6824b0d34052c9fb0cd604945e480a516da004441982db090e131c5d74125824a209c5d7412593f6131c5458d5e82433f2c46a80eb14a6075c574866b002242e43fc8ff90ff61f8c3ab8bc101422d846e88213047e018421f93071c0a2cbc5098bbc814f1f440088bc1130a1154574819f1f0e2d82052c0a5175e029c0c484970405029e34180a5175e029c2968b1c814f02945d7877500de1a3c402878b064e0bbc27a86e0814b27ec2638191174a01bc61380a5100a138c3c5832705de472a037c6b30dd21bac5d78b6d00de2a2c00886910ff6200c39b87cb014e27ec21f8aab0271029e98f806f814e1ba451e8b9700ea2ebc35a86b10cbe235400883190d222d843fd86a50f9a02dc1db86d3174a048459a806d00de188c09285f6816f37c45e040a78dd228f45cb80750dd62db45d783c1119e234c4fd8191174a19cc613843b0032029486587fb0ff2200c40284e509d21eb43db87cb0f16116450a8327014e091c03d841d207a0e1405b414f8a8a183c3a2903f0aed02de05b8478828b19c4771858a828747f4731410f85e2287a085c011058903ee53a81dd15c5003607d800d03ce09cc0858a65168a30d45638bb703b6256c4ac8685021e1a4478080671ece200413e82ef22f61d3c104410fa62e29f2085c0fb001a079c13987a1021e050c58281450ba601944ac8f7502163df42448b308217042c7a183f306460a7c7bc414595d2157465f87db0c022c140a287fb100a1c1c2d2878b254a03340a78931167a34dc593879d1f2227a20a7c4252095051634686731661050e00680fb021e1e840a18b6d118205140d1868c828b06cc4004143801a03ec70b413789b2136c05c410f88ce29e207dc011001b2d4c139877b03ce05844ad8959021e000c8d98d7920421c844098ad5026e130407d84950942351478b8c0f001a295c40484cb233e338a09bcad50d5a40249818c210f161d7c3b6820f05de303c8628241052e0a1c09b82dd05d2295a087c1611a662d4c3bd8bc715aa34bc3a6820c81f701d49a788ea811f4d2468f403f807e138493783e90766023c27f84b3013205740ab86b50d063e7c18d86df04ca043c07d80e305160f9a087c55b0561023e270803f24de023c25c815d0ca61ad437086dd04ce0c7404c408f981a)) (q (ReplayFast.packedGroup 6 0x2aec04f89d302e62b5c245888303ae08dc3c287890f5a1f2c82f8e27256648745528ac709c610543098da5181a426a0b9c0cf15862aec0b98203150a12b4552423794f2033c561832705de0ca43338075156219943739159029e138c54292b30d4a1f2c408823314d1027e0c880d5046e1cfc3da878b0e7a1db419483271dca027c14b42378916131c834835520ed083e0e18e008413193460f406f830201ba101c3551055048e264812281b3194406c412b801204aa0f9c5511885054633881508303060430241ef8afe1a5a0eec00b178d070e30e88aa837f193429041b58cea3b4a0d9ce150ba1036632580d8835b154c1a240cf819e274c267870115aa2aec53c8dfb156210fc24b8464819f033c0d684a11f961c0456a8a8d1cb9033e3808ad500ca3f2c558848f003a2b5c00881970ff629e43e887ad1576417c55280cf159e226c0e18ac6835b06fc53c81b5035a3f2c343800d0366070e309801114d22ac40d68a95032e1fe40ee81c31ff219bc3b28fbf059a112c4bf41dd835a2a54534806f151a3efc54240cf835a2a5406781c383022a120dacfcb15622a940b881b5037f0afc56a41b5899200446e881b3803a2b5a0d6c1b314f206b47e58ab083671c0456a81b300ca29e40d68ab1092e2aec24481b50172037c2e983ed03770aec7eb41b58366019455d848914f206d437881d703762b5c66480f9150906ee53c81ad156225bc24b84d7036a220c2f08760836729e40d68ab11c3225bc201849709ae06cc4e98883062e10ac55280b9099a075c5148a25005207141808c21150906b60d6870115a906b62248a8d18ce11245468e0f157606cc0d686f105d6004434587fb03da2a945248ac71a5e29a20dbc35500c906ce0d9889f158d06ce26786010de219a493386c317ca05c42a3896b14a506b6350883315ad068e32f83a4832f004485c417586164b8200dc61b0d020a0c00d416b8c22412c056884e829f0ba445b826f024e229c1e882e082930a5c3b6880507fa1a32077d2d7265e4b0a073c54711e2433c42740db930e2b5a061cefd0d2a3c2201fcd4505e230f200ec03f21ae007201fc03f003a13d437489ad14de1a0475680e701860a647d040c3803a3ab45698ab70a3a030c00e8ad3007e36bc31384f50dd2118c4d68a6f0d023ab4787834b02fe1aec4ab40c3836620cc006801d156e13d40d98ad31b5e189c75686e9135a133c25d817f08c600fc3408a6f01ce4a7c04c81ef051e255c35f80ad013620cc6068793025e0bbc23e8503029e16a42ca80c30206036c0eb80ef0d2220143c5800b0eea3aec5428af50da22f52077cead003a29bc01f86e909ea26b426784bb0d02039c94f811703660bbc5e3876f181d036e0118b5302d6216456a899b01de065a061c5a912fa075c0d1800b0eea390c75d8a8515ea09b45ea403f836600746d7862709ea1ba44d68ab714de20cc75684cf130205d401f8ea5097612dc0bf80990186052408480fd01c6036a0a4c5452052149c08486130172068a01fc01d02ea151433484cf09ea26043748463156e1a040838497256200fc16b902907ae0d2a01fc4f50dd200742318ab7020e4ac425083d902ea19a40d98a6f0d0205241a58613085200fa0a4c01d1b5e20cc55b81072562133c0ba86e91d4e13d475684a1206a04242a28669036626b4340865b108e052437b82a70d86168c2b7802303471dec7214175836620cc00640db93e218aa061c0af01664ac200ec1b316f606b495880c3040613d4250801d01262224316833b02e9007634181ad2562030c0db84f50dd200745bd84cf23a603242f484f50dd2474c41982ed0346415a00ecfa316f613d4756801d035a4ac410184a1018620cc37486d704ce06dc4ab85d11e220032061c4f5099e0ffc20288da803b036c00e81ad1066080c0df843f0946030c0dd41bf81b617b400e82d7037e199c33d865c837f133c5bd80db09ea12dc2f4801d035a20cc2f682031302125c814800c81b706b495880db04063ab428e40db803a06b495880db0a2e10140db40dba562080c27a84cf0ca612dc06d91de836f06dc316851681b7125c7c0401d835a080c958883309ea1ba426781bf0ca6192433d801d096e211c1ff814901b639bc0e184a103ba0dbc21841dd835a4ac426784f50ca612dc1ff86e90dae23cc24941c39066183c00641bf835a4ac426784f51d5a06dc28b81bf096e211c27b81490bd60cf42f484f121f619a421785c91ac906fe32d81ad036e13d41018833067a1c0408480fd056a47840ddc88d001906ce26784f51d5a128c70d41ad9f462dec27a86e923a613ec75684cf0352329c78c41a38cd200320c1c7c300c905d645e862c82df170c47d4161a1124d120aac35518c1054633a86791a19053e5318786824b18343f741219f8a4bea075c6fd15962d240ed8bba81a705847ba40a7899644aa033cc411a52064452d403595ce15fc075401b861a053a00cc0110d19002e00c800b17821a8c01a894d002202945cb8b87099228f46ae401980162f043518035129a00440528b97170e13246e88d950eea2f22005c00b17921a840528b97006a2e1c264912f1541002e00586e909ea118c3ba80a5172e00d45c384c9225e00645b086a526e2365200ccae9006a44bc00d800b014a2e5c5c384c9004611bc4fd927f00c62e9424180191d3e) (ReplayFast.packedGroup 6 0x7e063801f09063374048822f003e120c09f81730c06042a048c22f003e120c09f809102e6333c11a810a803f0634048822f02e600440da8d03046a08dc00f8973173e36540d1813719e908de11b88c716ea36548c38111026f075c09b8494846f39dc48a854908a62aa20dac09102e6004468181b5046a37420dac1b51f6108d63018a7c836b2e3466086031cee114c2a4418d845e0074140413f803a2d3a048c243045e05cc0088e7d1c1e08dc0488425062e37f43099341205a42941d380610d1a002c3fd88010ff21cdc38387ad0fc61f747fc81b5197a28dc6818d0b19fa0354759853f0c32179c6f6858925de04fc6b3824b031a09120dac0110906339466e81b519b1024611b8091048605cc00880b9065a075c11a42438486094c00542439cfa08dc11786690022180408c832d084a0fdc93984e309064d54121806f1245094e73e823702e6004412981730022374482c42538d4636540d1851b03ae40aa11bc01d045d08d60d1800a845f3fdc98b8235019a05cc23e801107722ddc2a48603045e05240eb82970eda2014346867318c21244677423588fa464a119c1db165908be0328491045d0856066829703b905ce12982150466007411a80110d0e3f2c65e86730d1a1fe47fc817318aa3384212831707ee308c27192bd04863bbc5f54173846608d400886ab003a094c7e58215197a19cc34687fb0fc608dc2f7842507ee138c0b98fb11652385c5c64237846608d400882531f96085465e86730d1a1fe47fc88010fba12240da806519b24d0411b8a7c84a7085423e82330982123c2418c61084a094c30993411b85094e5218233090600740088d0308a2113c2248b0d1bde3ec210ac01104a6095c10a84c9090632345868c8a842b08545cb8253042a29f4789812284af094c10a8233003a2e3413784831f623c4c5594253846608d410a801d0022008c0eb825304ae09bc241867323e23992137ccc10992324a12bc2e9024e0a1c82042538046075c11982350352085400890b90ff61c1c00582972166033494f8976842b085411a41739bfa4d041d381731d16493a11ece17001508d611a847d25ae39f211ac47d25ae08d42418233003a339411a8237073a120c66e823d14fa4d0466c423d8022186429f8673032e0c0c400846d25b108de3558a8d1bae002a11ac47d25ae28dc2658cbc8467031c03a422f8ad2019210dd0b517f9085626093348423164c87f913483b3360480d4193a1662ff20c5c485101905ce0088e8b0606336a0b8c6390031056e06a814f83c20a5c2b3821b0ed505267ca8022823b3a3409140cf8c6a380a046c04101822aec5348a79023a274c0678ac3098e023406686651b3612743aa869f15ae194c2d48217158e1264841806513de2a92091c0c100820a8c542808d019a29e40678ac30fda05ca020ca6914f204744e980cf1586131c04680cd15aa010455880110a92385c0b88ac701be075c0a440c182462f9409186a7023a29e454a80cf1586274c0c884c7011a033444180c1197629a40b8889f046a2b1c09f8a531d1e1ce2060c0cf158629e404680cd023a2ac40208ad50cce048c3008171113e134c56388fb0a8e170481491170cf60302091ca95019e2b0c08e89d3011a033453c84c7261e064409f8123159e1a8c11a8a68824729e408e89d3011a03340678ac3152a0644263930f027e29a408e806113a6018c4278aa4823b04740ad8319150904760a78ad7031643b456386a1019e44f4552808d019a29e4332906b102219143d981230239062e56b86a1019e056c542814f227a02340668a790cca05c405087ef20ba27cc14b415b819e053c89e808d019a29e4352827f02e241aa0a7c0cf158629e404680cd029e0394558815b150905ce558815b86ce2aea0a7c0cf095904760728ab0813f217c006408da586033c03a8a79013e2b54558808d152a2b0c3ce89d30e36004434888050f163e4456a80110d221fec53c8a85042a29e456a80110d221fec3838a852166075c006888d17c9035e34289a7124d023653c809f15aa033c5618ab10f3a274c38d807505d6004434887fb0e0e1dc45ab8a85042a42cc0eb81a7011a1384534815b045e446a068c4a520f9027e04f80d1139a2b1a068ca7901a22b5c35080cf013e01d444f87a10fea16a44c640d1823a027e5588a79019e2b0c55d809f152a03444e980d50e7e1ed43b682a325ce2a12068c09f152a1bbc5588abb0876019433380cf00ea29e43328ac301a22b5c3508677040638d4552882312223bb47738acf150a204413f85d70c8d034604f8a951106278a04fcab1157610ec0678ac300ca122c03a8a79013e274c0a781890316064c94f8a850d4a05cc0688aa502e23882068c1d71576033c5618ab100ca27b456b86e70cf629e4190836701ae03443528075013e274c3328a6904e61e840ec8ac70c26216c566883b06ca08444088233057e3eb2108ca6914f209fc55880cf1586122c03a8665110221f43d987bd255e0e841a884e5111a15dc37d8acf17ca14e41088c2c82e72a1455880cf00ca01d453c90b318421dac3d9905f154a15ac5f2414f819e2b0c53c8ab100ea019455d809f13a6122c333817315ae1b9c11b823d05de45640a784e3150a4acc94e90b2847b29e40678ac3031e1d9c7fa827f020a2a1211bcab100ca033c5618a7900ea)))) (q (q (q (ReplayFast.packedGroup 6 0x24240eb81db029221dc2468870809f02d409d8038808300e400280010ff60064339801112e2385c4624039800a00043fd80190ce6226200bc00500021fec0cb804f003100063ab81050072014c0008257002e010444640538072014c44b813d117d014e08281d7111a00e43d2801700ae023444e40398072014c454808d91a6078c4cb405380721d5c0288055000208fc305899680731d5c08280050a8e0f2c0eb8038800300043838005111e05c4148404f8ce6260a01cc0b500a2015445490f1011900064698771105a23fc029870700520004002805301720ba4082804f2586049c84380e901c2268474c802a8003014c38380010053075c55582968003014c0828001076e04147ec803925850006027870700a6060426e81050c2219ac0008029004e11042978333076a154c1a784430fae0f842cc839710750006027805309ba041404f80bf043a000405f804f020a087462c40bf8c8608e40278145005602fc0a342398c8613740278001028b00140088105009e00941b8855503aa157c0f889a30c2e051204fc0b5000a014c38383210d0e0a4c066809e8303196c13e8293019a4b02029c253002e09bc0eb818100a601060eb8757016a0014343805100aa08e4136804083031d5c05a805100aa225c11c826d10e1005e3ab80b500a2265c00b8897249a21c200bc9970eae02d4028805500a6005c926886280a7225444780530ee21cdc0828051105a3acc4488181107109be446810484a720143c580050782094c13782810046265a140c0530ee21c1c3ab8737016a01440eb8257111e20b47598297112241bc41c426f87821d5c00289550046075c44b825780a2015416842538f4a015c0028011117e385c44b4201850e1cb417286b5096226b20e9c5450cd21a0c04b862703fa2af484685c3138504160e987fb0eae094a05ac005040200440828691122602d4004801e820b00140088201122604146e4868d0ce2268a05ac0050402065c05a890684030804489405780ae0144304918c840308043fd87570012094e46989b111520014343805100aa181c11f820383b60102100c8ff0ff61dc4416800b0009074e00281058022007c3484005820a244c454800511a605560ed8122800b234c002813b84da048a002c005136e014c028805504721d7439d913f1d6604ec37a895e800b0014429413b8dda262a002c9b7020a1c0400280a10cce19fc15f828705d2013c029805700a21354465812706260c4479b8eaf05c60eec4c4821d0bea1e5c6de40b580a6015445788dd1cce222a002c00500a6015405a89bd122623fc165867712f102d6002898b137a139c4bc40058cf61b9c00280b5027644d40a385f3217d051e02980551bc104ee05a800500a6015409d82bf1e5504ee373867b0cce42fc2f98717095e22c205ac0050dce19ec33380b5217e17cc89a8717096222c205ac2030dce199c0a5814d028e0552002c6e70cce094c002814b029a1b0c09d933b00e9001612b86e70cf6199c029805700aa3cb485f88b104be00142c2813b087e01d2002c05700a60154796825720a6071479381d303a20f4c79486e70cf642fc12986670db6404c6ee8f3f000a230c7918f3104023cdc05a8f3d0a1221da05ac9a30dce19ec333805300ae02d434a8f3b0b063d0212bc2530dce19ec333805300ae015438b82571e5a3ce41e990bf19be404c2f88f29038a00144618f271e463cc4100832310d1095e8ac82530dce199c0a5814d09621b0c09d8bb500e9094e373867b0cce015c02880551d86312485f825322b21c5c25890130be223b2129c6e70cf6014402b80551d8642fc624866720a622c40e884b11db236cc76780b505423b5c1398eab08e63b2452788748407014402a82bf1d7d072e1c2806482ab1b0c9618075027504f60ed8870820b04144db8137894641f2082c05300a204144db86670dde41f409b813d175e129424e896d124201d4663813b24a2010c269884b127a3acc833905e827b04dc83e86ef0cce055409e92510086134c0e5885d108212944248203107d04f609e813683971354268884282ab0b9c83e86ef098e04ec92889c109a6072c332815512d224dc2528949123a27bc44b4155898e41f423e805300a2035475987390f5e117c39f84a502aa24e20e5d07d11ba22fc45d84a5118a080c45c413d8276234c26384c5128623940e5413791fe234c416827f0ee64174454934b110104164c589b711a6041409e8853098e04da0f4c595212504de429867b00a601443aa8a99026e20b413f87730eee417439d8eb3269621c209bc67b0eaa014c02888e901aa3acc83381368397184c30881e8827b199c37582eb252e04ec6cd8074820b04f409d84c5098e20e40e587e90ef220b444a81051121072e35f86bd112a072c3d1889d2322229209ec6670dd6010c4298d9b098e014c0288257027a094c39c425781aa257a129c7af20ba41f423e82930c8a116444b41378cf641f416084a51ab2238c474813711dd092e2ab82458d0e0032121c0970efd08f6008823c846f0c1c62d421b84362eba0f5d30503d508d61488bae84671e845a2422f9aba18fc117419383262eba117c291001506d604190d2831b076c0f08b4482e715bc2e640fb82e603ec5cf417383c208ca09fc48100c904de240925e82170efc52040c78ffe3192048c5ad00c9) (ReplayFast.packedGroup 6 0xc2c382887304ca0abc0808f8f1d360cd2021c01d022a01d4375817b0b52060400f80430b860c2c34887fb10061c1c3e582bb0d063e3c78f870510e63a6c2718265066a23241588189079609f428981d70469010e0c0817b0dd619a40b6804302c20c1493386830dc212a421b407180e2280c30389d880e309fc038934b0c0e2742038c01f00e227844ef8cc313c9058634381610ba101fe35286a304b6093c03f41ab8c0e29420c0c1811119068e34380030ba1060600e81150dd619a40b6804302f6075c7fb85a90302002c34887fb0e0e19a485982db140906060bd85a9003a04540eb80bb1fee01d400580a721ee04f20bdc01d022a1a1c80a8011037505b600e811500ea1804309860f0046004400f856f17b90106268843f211244c402090dd0a6104564ee9307087e19a4341933c822319e40bd40e98e0e1a948598cea81cf037c25340e1802204f205ac1e3016902be83586451b3102a631c8291022101c64f380a71649000e00c87fb0e0e002c0b68181033202bc001802303ae0a5c066807105d2049c05484d502bd01c600c87fb0e0e008c0eb82910c7e1ff4008865f073a049451080a71909000e342816d0cd21514143865d0c2603a430985450aee000c0b692c501c2184c33485450d0a0a1c32e920f01ce134c03780711b7a00ec41783e9075e12d408a838b1c82169a08ac68502424bec14f8114833305b42a28685050e40040cc40718d0a004c0fd81c5022a01c41f583e907fe12d409041998332002c0b68181002201bc59380a713d10666001800b0d0a05b40958181003220143c587fb0f5a1c1c008802303ae066414b80cd03463a5c87b80a71f22437a0d1cf910ab1066657d8afd15fe417c57c4197a50a04f2074c31503a608042bb80e72291038634380e101d104ae15d812a830311f42a28003001600643fd870703020f2c0eb829700ca033424484910e5e33ba0c0c0031cf905b60b686130a8a002c00c87fb0e0e06047ae90b283032bd40c0800b0d0e080a0c0c00b02c205b4057818117da00643fd870700ea05141758a5e8303002c001816d0d0e26740738011027a05c657a8607181105b600580190ff61c1c0b6802303ae42cc5ef416d801600643fd87070046075c85980af00061eb45f68bf720be01920b0c0af001600643fd870702c2008c0eb814882c3184c2a28f5d015e002c00c87fb0e0e052685982a4815f002c2a2868500321fec38380ae8007002c2a2868500321fec3838003015f0f2c0eb829104fa4002001c0af0a8a0f2c0eb80030b864d0400580190ff61c1c0a482870576058447d9041024e0a4431f88f900321fec32f83310f99058635f923e829300643fd870703ae0aec8598aef179e2f345e882910c1a18fc0f640af82de0524005801f064215141e585c3268202bc00c87fb0e0e075c14b8011250a09cc09e807509423fbc7dd8fe308aa0f1c1a48a9e829300643fd87070a8a0f2c0eb800b052e033414d923e8033006400886910292058400f86710ce61dd467e8cf919de05bc2488c6082c30064339823d1661052600890b9189a00620a3c1251965051626490b3150a0a4431c801921662f5485981ab15e904f60d186330c7e1d4209dcff70c1a077409d80c10c0e004499686910ff61c1c1488639027a03541a48cc71ce6309209ec00d0176294209dd0f719362b92000c0012129042e00083e480f7000403d410596562ff2057d1a70a32102c84483be800715142ab857b0706170c0828003002240ac2b888fb0d621afc50e810b237a02bc19b813b1c3a1dec1398f9903ee1d2c3c085db0b7d04ee2a285c30ae21afc0828003015e0cdc81588fb0d622874008934103f642243bd827303ca3eac01d8ec502763ebc2b083be82770f2465840afa05615142e188fb021646f42b886b1143a04140088003268204ec0fd81fd028a0dd48d3859b213204f405782ab0612026485681b1021902be35f86b112c20ce486d80af21c905160fe85c311f6286428c413d8ef609cc7d58f991f5e3edc76283c90bba32b209dc5c30a8a041447d810b0ae21ac450e902b03ae004434292910b3e0dd4870862f186625842ed877b15a229ec5358629150d042e2a285c30ae21afc47d8685196a208408582ab2522167c1ba90e0821715142e1857120561a14095810511f61afc65a827310420bbc1439041237e1ac450e801126820ad40fd810b007a06fa085c77b1a864a1477981e512f6126c25081dd00ea02844c88854820b170c73040e98d0a0a1c15882ef00221514095827301d2170c7da859f05ea036a074c5450d0a03a42b9929102c2167a074c1df0d0a04ac139828705620bbc95a91bf0a8a03a47ff80db1c8503a62b782870cd200444e181b30f8e40d400f8e5d01fa040494f81d713aa007c34887fb0e0e129c7d384ab07c24a141ce822e81c3038403280e90ba6077c07040e98b2e07c42d481d70fe611f434888010e9e082c09140e18d0a04ac3bd82731c8502fe2e580d10b9902d630587f4813f1c0403a408d9eb228341168f6080af360c0ec4055870e0192029ca530b950146792821a809f0cbc1cf806480834224898810a80730bf414b40178cca05b2002cb8913fa018c5754001800a1a1c0ee8017000a00043fd80b5003219c44d1810500721e14027832505de066402080110d2211f431c805100aa)) (q (ReplayFast.packedGroup 6 0x16c34380010172267400080a300b639d405c400180b600040d193170146016c00081a31cea004407c40018146016c2818043002203c4844801f00060be41be807f1b8a011c3918e8b014e000407cd285222903c6387866f0d4200444e3839d19f503be5a690c11811028e051812f0001028e005801100b6008c0eb8d4d21721ff4350865f00fe057c5ef8977024a2bd2000c05b1cea016c343899d00b6184c267850300fe004485c87f90f6e20043a7804302461a1c0eb801f000627e42e882f9000237140238e8b0e4603bc05186c702da282c136820c8147028c50540ef85763982051c011217220143c586d113d1011e1818ff11fbe3fb478583f9020603c478e40018086016c00182f903ae140c03f801102be04640d4827301de0c0c3d38fbd1fda3d540b383f9048e028c023800081df016c001801121721fec383866f0d42010c7458723028a35340b88d9480ff01fc052c28100b501fe02d802303ae06c202dc23d050a291c03f828500860044091823d03ce016c07c80a5169203bc5dd40a5898e1aac1ca84e30172137421f84bd07660e9c00881bb014a03be0ed80ee8377484421f823d16862cdc97c8253168103e6021801101f200643fe823d1d42197c11487ee81f332fc6e8405b850a079c05c807f00b600542978c4518ea0ecc46f810701f2091202dc07f087e0a3400f80110d0e0a3c02d8c81092e078c2e781bb00190a3e021823d1d42344c00f8011197e34c2146d31700ff0a1400f823d00fd0a160918245051a004485c87fb0e0e08f42828285176e43045a2428d808608f469a4285847a30120d8c0110d0e06c2021c0430d0e0034141c68300ba0a0c4ea802285070a0402e415f89aa049c0af40358d0e4c5c01a405380a615ca140d3170d0e000c13bc5d103dd057e174815f213d09be2a781d884972aac2d2423985d6138411c423d847a092c00c87fb0e0e1f4400887a125a22d340048af52166002a12dc65f0f9a37445b24139890204e212bc6651015094e0f18c80849f2ba406a8b26806b000c01a40ff81fe0f52113c0ff044d08fe07f85b6847303fc40d423581fe0e3a08cc0ff023108be07f88ec845b03fc156422181fe31c2105c0ff1b2d080e07f8eec840303fc6d041fb81fe270a0fbc0ff137d07d607f887a839303fc0e441ed81fe22c20f2c0ff0f29078e07f8e7a83bf03fc36141d981fe19720e6cb5516622cf427387e6837f20bc2009360836743cc7e941b181de07720cbd2730f99063681f8e2882f73af421e41778b9a491a0b5cfc9024505a60ed826d0cca299c80d413b86b2019206fc0df017104863418d5882270e4403240ff8cd2199c0f38d5101c307740c68122818b34b430c8d34818333c45d740358ba200d2054c53f022101c60f093151159017600e807501c2004400c87fb0e0e1eb402e8071015203045e080d502261522060c01d00ba00643fd80751ae902a600e817b00ba038403a80a90d4606fc0bb8bc0815300740bd805d0aae038400c81b30ff501c600e817b00ba155c07080190ff601d40d986a3037e475c5e0405d81c2004402e8071015204ec00540a9803220143c5801d008630940388cc703220ca41a480c080e305ec0058a2b003a05ec07080190ff61c1c00881cd00ea197c00f8ee1019a02a40d880710f9902a634180e1003e19a400881cd062a0a1c0b480c523a61b7c054887307ce020c1328261024218ec25881030cba05ac2b68e94818b038414383150d06007400880750d621acc35a87990e5a32d41c5917b0572031407b80ff02d6075c8a490cf032e09841f484b310f105ae02180e104e6007c63b81228277007c05340e182d605ec00e8075111a075c00580e10276088487b413b80321fec383888d03ae002c021817b052e035400e80750d0e038409d89e883a717442b841cd800605aa0e2c7cd037f1a9c35180e1178106ce03a86870cbe1f34301835703b906c6352863f0d462d7c127829280bb0074008817b00b905ae00e817b147608f40b5800a80bb272c02e4199851a3a620bdc319033206c449a817a836306cc00c87fb0e0e00740d881d70326123403a816103ae3a5c00541b18366007401181bf0fb61a940d841bf80462ff45ef801103ea30120d9c01d198e441400c87fb0e0e1a1c0ee8bed2166075c0118c85107a33420d8c0190ff601d49bd41998cbe007403a80190ff602840cc81b1197e1f320d8c207047a300a0ccc01d014214cc00e80a10cbe1a1c03a80190ff607743e6927302e206c40cc8b4d00321fe4547853f02222cc20d8c0190ff61c1c343801d014207740b88181a182048a09ec0190ff61c1c008802303ae04f20bdc043048905b658580a713ca27841d089da82d72c9c5988dfb13d104f60b0813c822b1fec00c40e9a48e1654382408d9eb202341af8ec481a7079c069408f811e123493940bb88c24b5a054c6e108221b7a03fc01100bb291c00580a719a1010e13c825500860fd463a8f1f09fe0074008870500ba01fc335843f039a1b0203fc01d0022017403a807f02d6188a03fc01f197e01fc6ae405d80b60174908827719e601d465f85368087095405d804308fa045400e82bb04f200643fd87070006004401181d700ea197c93f80a902c24c4409e80e90b6235aa0b0d12f216643d205dc115003a1a1c02184a70dd64d0405d82bb0d06) (ReplayFast.packedGroup 6 0x77c08f878d097a149432d815d05be0b8c0de80ab120a046400681190632083406f80f11ca5047e0a9819d02320ba426a81df063207d425c811f0a4a05743cb81c705c6061c4d08083076601ca0e3c2e9038e416c1d9898f132907d60a9819d05d2196c22282e320824c4c1df82310aee00020cec2e909aa0c6427984b90f1a196c1d383bb080e102c16f807f006a4c4c17781f5028e4754030415385d213540ef83190142054c0ce83bb0f1a12f420890ee82a70ba40a982e305c21964774419d89aa028483d82e9033206743cb87eb134200ac1718c0d010206f20cec6f300970674025418785d20b8c17081872371083617481270cb60b8c16f825f014241041c5801d09e618bc815820883f3308402e40af815e18f46db41f7812a0214045840e827f16ac0a3800103e6040c29d81f6809b04fc02641f7803e08640ee41f3858607cc09b815e83e70334628829505d606bc26d86f103e60cac80741f3867e077c055823a836306c409141d9876e134c82a84bd096e009443741d389ce067c92a41cd89a60edc25d41c58c420eec27e888680cb0d8c03241c3883601920ddc41700c906c62da806483570e4c03241a9871201920d1c36500c9067e2428064832f171410841938c22090a0bdc44902f5062e36290e682f7033c08c8074800b19940028d6e819f062c0bd8193019e484421f81e3092e3d920c9c18b02f605c4067801d02f64c5c03281470982065c4fc80df05f2064c1b280b8832f05ec90892c31976147a0c9c5c9085e3fb20c5c0a3099a023a0bdc0430996023a0b8d31704ed033e04784c700dd016e0678064808f011c109805a82db062c0324001800234ca069c00101a500160008004807f000401f416180022212033c00100cd057e0008340828f000469c414580022d8a09ec0010d9d04a60008dda824b00043f04115800242f2087c0011949040e000902081f3000460940f180021dea077c0011a39037e0008e0681b700046a140c5800226e205cc0011a11029e0008ba6814b000461e40a3800232c2047c00114ad01fe0008d3e80df000469240618002351202ec001181d016e0008a8680a700045994047800229aa021c00119c50106000819f267e34ca01ac00126a5007e0008b528033184c8c5401185b24482005c0c51a55000e14381d880030064000888d0086014c3cd80530002010c44681d70006004400f804300a625dc0058d4d0af1000e0208ef700060066023800a8007010426f804300a6000c000860f0a8e0f2c20f90cd087e0eec2be817b0c2e407c2ea80410002183c34380430a8e0f2c0298003006a00643fd870703ae07e43fc8ff90246007c9a78fcb0ba2064c39387151245014e0008053111a057c020405380020024122404180160104023c0190ff61c1c0008123047a1a1c0068b450012430460240418002151c00182830a3e010409181db00321fec383829705060a4431f87fd0022197c023839d028e374409290f701aa2882023c0410246076c00c824b0ff5010600085470006048c3438041111a2d2c4f4803503ae3e2c1278e848083010405c81d70006048c5a589e9167a3e2c3ce87fb04962c9a020c0b903ae00042a3860f0006048c3438b4b13d23e2c3fd8707052e0334127849f03a500d698b85d115cd008e26c81f68007008c1448287000215343c780030069008e0018023006b1a1c1fa800c8047008c01a8425209a000201ac00300464c5c02e823d00321fe47fc80010a9a269430b8d35201a4afa011c00103861a140fd854d00061a1c00685d3001207cc3c7401f80321fec383802303ae0584008813d04b5000603f805b000600040208035236a47bc17f805b05762324157801f008e4e0419a81011cb9011e343805301710006000801f008d000600c87fb000201d40218a450cbe065a023c12300321fec020800b0022029c3838a05218227a2020c0350086000402d812300062d5c52280190ff23fe43fd870700ea197c00580ef0f9a181c0e68a8e806b1a1c0008123006a01040ee89bb008e023c939882900c205c405081ab13d1018600c88050f1600447cd810f0f5217645a64047808202949424041802200d40008dd100824b0c03a404180b6004401a8dd10082008c0eb80190ff61c1c3438214808300040528074806b000400c87fb0e0e010c02d81230cbe4d5406d803501e21f341408074806b4d5400c87fb0cbe008c0eb81c50046075c4cc8b8b014632ca000c05b0082184c01a895100c213649378047084e109482780010086048c34380190ff61d5c0ee806f04d2036c45a872b081208da037d35516aa076c12040358082016c0238035008600049aa86130d0e197c037899d023229140eb80190ff61c1c3e68e65028a2f22023c04100b61a1c02380df262e4b0c2bf8003007a44c42e88128808f010c00093550246197c02380190ff61c1c3e680f18c7e1a8c5a8934b1aa5011e08a86a926aa29644928ce480830004021805b0046075c3438cb3008e010406d81dd014700643fd87571ff620143c5870721660a5c0668c3f14b23e4460840478086016c0008cb300321fec383802303ae2d445768c99216627ac0af8af680831a1c0ee80190ff61c1c02d802303ae0004021812321664d2c31f801f0082057c60840418002010c9ab805b004600444879307008243348da40018146))) (q (q (ReplayFast.packedGroup 6 0x2e5a00ec041172e014c00e800120fa0b0478a847d174a27ec5de867903463c7c271805d83321eaa00ec041003a000438082c1208a16a45d78f1f09c6017430b870480bb000483e847d174a2ef40d187c480a700040208ba5026e01d45d78bbd179200040d18679008e41f423e86a109ce37343dc87bb13f62edc49287c90c2602dc28884152095011e00080d100020b040238137008201d483e847d174a2e5c21d813b08ae1ec43ea812324722ba2023c0010b5202449248bbc800f001c07540418fda000201fc159167900d64d5800080534d8c216401fa04a440c0c1401b86fa060a00bc17d00d20432007c501096d003617c81ad0f81002609181e1180900163808001802e006c00081dd003e023c0aa81268003005c007843f09a2000451381248003005c08a800f09a210fc00d8077019e018c0068001028e00240b7842d000900260ee801700c6036c0008147022a006c067800f001a1994356876d00c200a48154001802e045400d80cf00c60004007857b02a20774332800900fe036c06f853f04ae3fe43ef85df074e3a9427180ef0d92019c28a4009802e00240ee4017801e10fc40380cf001a184c00780cb006a01fc351843f258203348418497001e4c5c00680e7002e077200dd31f001d00360068001801e00fc020806309ba006c02380010e3e10dc55a84b108ca042496140478d0205a471292c3011215fc05d8220800300fc020868100361bac00790bf00fe4c5c0f380e107da174c7af8047003601fc020800f01c2000498b83ed007e1a0437590bf03ce174c7af81451d3a017200dc04100c6003c98b803f041e006c2e94041801e209c0204005800a014a030c115019e014e03080b902da01ba020c03f0d0a04ac091804100a6184c0b080f90c02077433286ad0eda0174860801e80a7010435e800f007e014c0f181eb262e0aec0ae4053887e003a020c00f008210fc029404389362a6a020c041008613040ee810f01c207e2029c04100a60494513800e80a7003c01f80410576014c21f81e309a2010c0f580e11ee1014e21f84d10d0a10b463689a9073611a4752839500be0ffc8d1814108ca476c60e8335072e09bc153923a808700fc91f9143008200fc91f85450ae20aec092842d007e060c81a90f30b2601fc7b780a3219e0f0a020c00f09ba4c5c6318041001e00fc712868502d2022421f82212585010600793170ba60fb415d80d2807f00fc98b800e807f010401f81470ba206c402186f905f2037c7bf80531c7e15d2029c147036217440918fed0346029c0ed80528087051c0d885d1007e42241be8043010e048c03581f3001e3c1c8568caf0409021e0a381b10ba210b40928fe700d7068c05c404383de003a020c03f001e05c4031403f827e051c2d585cb000214ec07081e7020607746bf856520921f64067876d014242cc02e4023812641d2007c0c5007e0104173800f1ca20182007c06b0082003c011806f00ea010c33180f10d4220443d980b902be1cfa020c0f10086198c02e802300ea1a940ee86ad0eda02a2011c06b008200fc0ee80430c26008c02e817b017207cc85a876b0f6610ec09c8458808301ac0ee803f00860004020808f010e01740118611027a01fc75183170275021e02080cf017200040ee843b03e642d43b587b3062e04ec22e40418002077437881f305d601040d78239003e04f402e807f042618a407982f280d7048c0ee80430146132433180f100c6018435086ad0eda00fc00f81db21820a5c02e815f03e601aa01fc0f1007e010c04781dd010e01fc351801f02aa401a043c00d007e04a40478043019e03c44f99007015e046480a403f807e0184031800f010e0172007c0ab001d021e01f806103ba00740788c2103ba055400f403f83ba0294362804301e2021c02e803f00ba05ac00f40878d42007c00782e9050e02ac05184c9010d007600e807481e3045408180350c02032e1db85910a8e17f413084d30aee412c1f4903f001e20c2020c20b008102a60c0801e80c7032c28180630d4a045405181dd02c2199413f895d0fde202c0eb87af01e2010c05c901511ee4abc00081b7111a40ac03f80a9028d03c6065850303ba018c0b081150d4a09fc555906a81970074037406380ba028c12a8063003a0282031c0cb04e6007c0ee8123011e19940ed881f00c649fc6bc40cb84aa03c2050c0cb0141012e042808300fa0bac0258b5a83530afc73082bf0352396c0d58e56835309ac35986b10e020afc0d48e59037b06fc21641a9857e06a472b419d9cae06660e58e58830f3fa40e8822482d344c4712415d81c20fb42e98f7482a7111425b41278cca007c05184cd022a046452e881f03e603c208cc6a1003a0182031c06304e603c408c4009822a028c332801f02c20024006812304e603c430781db18420174007808f11a2018c08ccd69103d00260b08115003e048c0ed800903f1032e065860f001d032e006806b001a046405580090195046608c800c8197185400740ab8d6218440204089a1120062043c1690245003e093831909aa02ac03e80870112022c00781190b0102ae17484d503be054c0ce80ab033241ec065865b088e0b7c171802b04be3ac2065c2e909aa41ec0cc84b90a4a1e5c065802a823f195c32c88d7097902ae17480ab0cae196432881e48157054c0ce82e909aa) (ReplayFast.packedGroup 6 0x1a74000404b8d360002024c0071861011e349800080870afc0004009801228aa020c007185500e63d08a1a805300040d4859703050076000847d1bfe016a00dc49d0001005e0218a268013048c00080090e02331a004c009000e000415f8cbd033e30940c880170cfe2e5c00e8ce50dce411400d84e30dc21b7468091d305de2fb40c7827f07de1b543b38117190a07840e684d319a212ec2e085428037001c65e819f184a064400d9254803b001c612819103a6006e3e7878b218a2c9a004c0070692001c0008c250322140c00b82bf139a334400d8009164d006e0038d770fee360a00bc09f0001002697a9392800f00041608123000200a401c80d10012005c00e907d08fa010415192470b52011c024801b038606ec003804b052e42d414981d717da301c6088b2b0c7200640d184e706fa0172025c00101a2002400b907d08fa01043b487630ed61f747fc87b70f661cfc66c910f19ca2fb433c84e71dce1b3423a858d08f6094417b80bd0215001e00080d1007200a402382a3000e010409b807520fa11f4028876b0f6632f402584588037000406882a3000e491c014907d08fa006c0614051800200a400e82a3216a2fda025c00101a2002400e907d08fa191434481b700363bf40e58c8f1df6184c015c4d314c1006e00080d1001200ac0208f810035012600082a3008204dc03a907d08fa331c025821a808f00041518041026e01d4015907d08fa011c66380511461011e00082a3005628dc020802b003a28141b38a2a805300e4024800101a2010409b80090056007483e847d0546018406a8029008e28fc52681490cee10ec0d184e712ce1d8a030c001008204dc66380d100ea0024015801d00523d4c0a4910f18421d8c93990f70f6e151c0238001001200ac83e847d005e139c23a843903b1012600e804103b6093c01589e88073002405f804880130004015801d008238e478692490b52048c004813700ea331c51f8d130276056a004c00100c249242d48f0d1c72019c020850300ea048c00e800919f204ec0a74009800200741b3803905460022033c0010082140c03a8061249216a47868017003a33946688217164d018600092490b523c3402081f300ea00ac00e80470d42018466880b5164d0186350804103e601d400e80d5148e02d44f44047802e00ac00e804119ca035452c40298082007451b80d51979001e000907d005214ac058802b000e10d421683ff0c26011c41884d307d1011e000907d0a5610b430981011e1a03642bb40078002010483e80290a5601d40588189082a005c00e866508fa079c0239249086a10b41b68193197e382c00384ea808f05dc0004029800204dc7d2800100523c340208075082a005c83e847d066a079c1778e0b01d613ac12487188053011c2008fc106f628cc4498028808f000433f800100c2011c7f2842d002e00ac37786990b9a184c451808301664194033818700d215dc32b80d902fa447425c4069866a00ac0208dc5226242446d8812d1c3a04c4029c05313d1019e2a3818d11190186269842c80a709c411585871499011e7f2842d00560f740d080ad204a032200bc001008e01048228701005641f400b80531f02041c0cb818315223f945be876080a7000400b8f0d03ce011c0298061208a41f423e80690186019c7b840698002011c3808fa50002005c78681e7024603a474640178002011c029806100820484015801d02463c5403480cd01aa093c88781db1f9a3db48988831002e3b3409a8f3480d300040238f150e0241f46d8810700d23e940c1406986160cd2033c01d0082035497e824e80a7000420a80531e2a060a029c00100821054029815900ce01a400e812117da1a9459390450b521c0403a8f0d016a3342034c001003a018482285a900821c0403a812120fa11f406a925b00d2190c322827d04fe116438281750f62185c0f880e90fba162c60340698002007403080d500a641f423e8689052604ec3b587b30e7e134c67c8f0d0112184c885818280cf00740308041190a03540908bdf00a60d9c64740638c02035c65f4061800241142d48041024200ac00e8061140a28ac13f804700c6291c7868f15149a048c0d189e903b64d2c7b6876302e615b40888fc30a7e06dc528892b1441018e000804114561c0403a801d20fa11f409d92af0f621f5494589e880c300ac51b4053800200ac0298701147d014e000801d0e0201040908bfd198e01d483e847d01aa4b9c025c76b0f66116421d8cee80630714014402f8cea19dc67e402b834e00ac0238031085a00ba018c137000100be00082eb0dde0cfc015802f04f6011c19c812f20fa012401880fd250101269238000806300040c190350dde2464018910321fe0f8c27c4031878637cc72b8d9d1b9601240188163013900be13c8001008e00ac17586ef067e3e5c87183390e9204bc09b88f5030640d41e18e5f1c1637cc0248d9d02ce00ba015c00101a2000437782eb06720cfc12c8911026e088c41a84e121c609d486d91f9009603743a081e7248e0cdc2e6850103aa00ac1d98152803b0004068801d00c2014c0db8b8680c300041608137003a10b45d78cf11f8d0076000801d12220bac83e847d00821bbc160813700ea2ebc13c8bc9016e2e944ba870a803b0074023c0d100010076023801d176e383400040538082)) (q (ReplayFast.packedGroup 6 0x2c07e8013010e0004033806f030640d42cb890d0c56072400c817f097d006600992b7015e047200bc42d036a3f941018068801b002c007800701fa004c0438001014e165c00e81831caa3f947d2911d0019003e009800b010e0004080819b034a003c053893b0b2e07f40c19027085a2e8c27084b6801f003c00581010026021c0008067008e080c0f3805d004a0a9c08e400f8026002c043800100ce01bc2168e5b030600cc2cb858f006209641bc84f91d19001e005808700de043400782a9002e10b40c181fb253e001a00bc10d001e0aac00582a923f603d407b8013010e000403380470406079c0348007178a099c1048234801f043400781570016021c00b842d03420f3c27084ba802f002c04380010026060c81a859712c6035a007c10d01ee004c0058087000201bc00b814d001e10b40c190350b2e163c4b184b7004602045118580801f002c04380130002005c0a680470296077c08691fb01ee1e7c1ef83db0dc6060c1bb8445001d005e009801900ba005a00cc00b021a47ec043800100ce138401b81e70d7e2f141f483b30dc5005e00580870002019c2168e5b030600cc2cb81e71d190056037825d056a0b54157400380de497431582af000607b2009c013002a013c091800b010e06d4000842d005a3e9474681ff0a9615da00ac00b010e0004009806f007e0dfc1be823f0b9a0a1c00a8085012e002c00d8087111a0064871874700e6005a012c06f056a0acc13180b28027013c0eb800b0036021c037847d000215b40b9801306c206cc1bf8919047e440c4a98097012a0a1c72d803b00d203b407e802b004a03040698105005e37947608b85145e42cc22689f50ec5004e0058087000205cc027856d008e060c2168fe5036a3e948f08031007603f4009933f013a111441880508027002c04381831fca06d48f0806f085a2df4009806922f60a2c1d98f1a807701bc02580bb000601a2018c06f0062002a009c00b010e01bc00a837d007e06d48f080130063040406a4013809e002c043801506fa00fc0da91e11c3a18c47f2911d00022a441e081730ada011c0ce803d1b62017401d8013003601d400e8051043e01a40188e5502ca015402981431a75014e02980a480ab01e44a78ed480a705b42738fdd151d014670e800b010e06d4318837d00de4cfc38984d303be228c05582cf10ca014a027c00b010e1734000404b9f06478431540498516080201fc00b010e060a018c2f90cc63a2c6c440259a4e10b46fa8e5a804310b4269807f0c220edc0184017885a396c01f808d16310046041800a801b372c72f8e431cb20c8c2398040801702fc02a80a300163974012805b0732079c091800d00223db4238846d1b960f3c7b940119bbe08ca005c00b00d6023c03080770095002e0058054801b079c02e80fb01a23d82005ce5b014601bc05f804b00a2397435886b300b6079c008800d1b861f6c00b840d001611942358657016e07dc024802080171034037804b0d62028c006885703ce01442d486b3017e397406c802f096e195c0fb800b0a0e0086275894f1eed005e42b806f00961acc01080e0802301bc028805b0b5202fc02e8e5b0022005c01080c91f65008605f80a30046037200bc1e71cba017428384eb1eda03947b04011817e017400883a7075e013a008c06f00a2016c0088cbf017e028c17c85a900961acc06c802f0826138c8ce800b8d42065403a8c7f0fde062c005872320ba01c2008c08b00de014402d81e700961acc35880bf00ba036401780e9050e039c008861701b60ac41b882ef002e065403a83e10fb63ae2008c287012e01bc02586b50d661ac4051802103fe0ac42fb80df0022047a073c0bf01cd03a604b806f00961ac405f805d01d216140c983a7009d03a6051800700de012c358805101b6102c4b188c9045d039e1d383b1009d03864fb838080ab02fc02a40d789aa12f2024c50f0a0e3d4201fc159007e035c024812304da3eaa06cc0d9014602fc72e8d271a1611fc98b8ce481b3397405f80a31a4e067c0518d0a80ef01dc02a404f814603640278c6d1cbd03267ed805b03ce03243d08f7281bb23d406e850081b3396472e846d01c23ebc06c8e5b07fe10cc7a4850919dd038672c80e51cb903662838cee80ab03640708e5d12a6015206cce5d00d6012c35886b301b2396c0de805481cb11b406840e181b2396a06fc5fb0bfe1ac4328804a81bb061405d400d801a473206dc0a323de07a4132806f039e22cc358804a81b339740898e5681af06dc0ac8cc6816f039405b40559cb2015472b40d5856a0abc14380b281a701d4069402580de0142010c0250042004c436821d0bf1034e0608c21020900b630985cc800306a40004007800e00b2068c00714a900460038010819f065c00040cb800e3c0a064c00714c903160038a2c8187282400040bf9472000205eca1d000102ee1b5800081733c5400040b7800e06e205ac0071cd502ce0038178815f001c86340ab800e04ca054c0070b41029e08d8000814b001c49140a3901e0002050d2c70001027e89a8000813b363c0004093a08a0002048c7170001023e81780008113001c1764087894a0002041c4a3000101fe373800080ef1bb4000406f8cfe0002035c67d000101a6003831e80cf170400040618b8a000202ec00704e5016e2e3800080a3) (q (ReplayFast.packedGroup 4 0xc6c00380b9019e163c2cb8377017a009c1a3822d0a5213e40068003019a003c063810c801f000404980070172165c067807f017a13e408e400d8016006c00280ad0e3a26247468e5b021a00cc03688148007000403f80070172024c0678009017a13e42cb8e1d068e163c1168919206a0174001808d11c200347468f5716460702003c183000e02b40588085001e0004002842d00120c54049802109a6030c008802d07d10046000807f00de002c07f83b3095e12cc044815701c603f40244007801e060c0048001000a14a400f8006801f00040048005030600d4000807f017a001418a82ef0016006c03a8093001e382c03180a90072015a007c00100fe02f40f3400d8016006c000807f017a065418a82ef000a01d40498015011a018c0548207203603440268b26801300040498091123200240c18001000a01fc03781b5004221ca004c00b0002024c04889190142001403f86c500de3e7c2ca861b1c3a258c32a863b055e089c02280990202026c0c1801d1caa00d412681650012010417d877d1cb2019403d40098016000404980911232395400e83231c85001e202809e80030044009800b010e001c00080cb016a00a401840019be6004c00580870002019c00d80071cae002409d80c4800f002c0438001008e003c003800d002e) (ReplayFast.packedGroup 1 0x10c0058087000a000402c805f00fa022c5be843507862512000c001012601fc0378009063a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30492 : (runProg 6 (evenMask 217) (s30492,get4 s30492 0) p30492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,Z4973,Z971,Z971⟩,⟨(R u71 Z2010 71),Z5571,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2772,(R (R Z6790 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1244 57),(R Z5108 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,Z5712,Z2244,Z2244⟩,⟨(R u121 Z3055 121),(R (R Z6867 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4412 u56 56) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1581,(R Z5241 u86 86),Z1581,Z1581⟩,⟨(R Z2452 u107 107),(R Z5810 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3324,(R Z7136 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z746 71),(R Z4618 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R Z5367 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2620,(R Z6493 u28 28),Z2620,Z2620⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),(R (R Z5009 u56 56) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2058,Z5611,Z2058,Z2058⟩,⟨Z2865,(R (R (R Z6810 u4 4) u68 68) u98 98),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z338 7),(R Z4236 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1373 91),(R Z5141 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u76 Z2286 76),Z5738,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6895,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u109 Z629 109),Z4487,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1606,(R Z5271 u86 86),Z1606,Z1606⟩,⟨Z2488,Z5848,Z2488,Z2488⟩,⟨Z3412,(R Z7297 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4698 u56 56) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z5385 u90 90) u107 107),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2662,(R (R Z6724 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3666,(R Z7647 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,⟨(R Z1102 u30 30),Z5040,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z5652,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R (R Z6828 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4276 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),(R Z5174 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,(R Z5760 u107 107),Z2348,Z2348⟩,⟨(R u126 Z3209 126),Z6973,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z679,(R (R Z4542 u56 56) u120 120),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5298 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),(R (R Z5870 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3470,Z7386,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z823 1),Z4730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1924,Z1924⟩,⟨Z2694,(R (R Z6749 u4 4) u68 68),Z2694,Z2694⟩,⟨Z3756,(R Z7737 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4124 u84 84) u86 86),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5062 u84 84) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2166,Z2166⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z473,Z4374,Z473,Z473⟩,⟨(R Z1497 u125 125),(R (R Z5198 u86 86) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2394 126),Z5785,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3260 u125 125),Z7067,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z704,(R (R Z4580 u56 56) u120 120),Z704,Z704⟩,⟨Z1765,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨Z2579,(R (R Z6014 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3546,(R Z7512 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z879,(R (R Z4928 u86 86) u107 107),Z879,Z879⟩,⟨(R Z1971 u98 98),Z5541,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2741,(R (R Z6767 u4 4) u68 68),Z2741,Z2741⟩,⟨Z3801,(R Z7808 u98 98),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z992 u28 28),Z4981,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2018 71),(R (R Z5581 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2789 62),(R (R Z6795 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4186 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5116 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2250,Z5716,Z2250,Z2250⟩,⟨Z3079,(R (R Z6871 u4 4) u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z588 76),Z4420,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1585 91),(R Z5247 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2461,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2461,Z2461⟩,⟨Z3337,Z7163,Z3337,Z3337⟩⟩,⟨⟨Z758,(R (R Z4662 u56 56) u120 120),Z758,Z758⟩,⟨Z1821,(R Z5371 u90 90),Z1821,Z1821⟩,⟨Z2634,(R Z6565 u28 28),Z2634,Z2634⟩,⟨Z3618,(R Z7590 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3919,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨Z2071,(R Z5618 u107 107),Z2071,Z2071⟩,⟨(R Z2872 u120 120),(R (R Z6814 u4 4) u68 68),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4243 u56 56) u86 86) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1379 91),(R (R Z5148 u84 84) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u109 Z2325 109),(R (R Z5744 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 Z3182 62),Z6906,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4501 u56 56) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5276 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z5852,Z2497,Z2497⟩,⟨Z3427,Z7326,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z797 76),Z4704,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1893 u45 45),(R (R Z5389 u90 90) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2666,(R (R Z6728 u4 4) u68 68),Z2666,Z2666⟩,⟨Z3689,(R Z7688 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z5046,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5659,Z2136,Z2136⟩,⟨(R u121 Z2949 121),(R (R Z6832 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4292 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R Z5181 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2365 62),Z5772,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3232 u64 64),Z6986,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z684,(R Z4555 u107 107),Z684,Z684⟩,⟨(R u65 Z1701 65),(R Z5302 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R (R Z5955 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7434 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R Z4911 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1931,Z1931⟩,⟨(R Z2713 u120 120),(R (R Z6753 u4 4) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3760,(R (R Z7745 u28 28) u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z270,(R Z4139 u84 84),Z270,Z270⟩,⟨Z1182,(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),Z1182,Z1182⟩,⟨(R Z2187 u98 98),(R (R Z5690 u56 56) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6851 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4383,Z484,Z484⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2408,(R Z5796 u107 107),Z2408,Z2408⟩,⟨(R u126 Z3293 126),Z7081,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4587,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R Z5345 u90 90),Z1782,Z1782⟩,⟨Z2585,Z6059,Z2585,Z2585⟩,⟨Z3568,Z7519,Z3568,Z3568⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4934 u56 56) u86 86) u120 120),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1975 u98 98),Z5546,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2748,(R (R Z6774 u4 4) u68 68),Z2748,Z2748⟩,⟨Z3809,Z7827,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z4992,Z1025,Z1025⟩,⟨(R u71 Z2023 71),(R (R Z5585 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2806 126),(R (R Z6799 u4 4) u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4199 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5121 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,(R Z5723 u107 107),Z2259,Z2259⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6877 u4 4) u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4458 u56 56) u120 120),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u91 Z1590 91),(R (R (R Z5255 u56 56) u86 86) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2475 u64 64),Z5839,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩,⟨⟨Z774,Z4668,Z774,Z774⟩,⟨Z1829,(R Z5376 u90 90),Z1829,Z1829⟩,⟨Z2643,(R (R Z6715 u4 4) u68 68),Z2643,Z2643⟩,⟨Z3642,Z7613,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3963 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z5022 u107 107),Z1088,Z1088⟩,⟨(R Z2079 u120 120),(R (R Z5635 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2876 u120 120),(R (R Z6818 u4 4) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4258 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1389 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2334 109),(R (R Z5750 u56 56) u120 120),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u126 Z3201 126),Z6926,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,Z4506,Z653,Z653⟩,⟨Z1649,(R (R (R (R Z5282 u56 56) u86 86) u107 107) u120 120),Z1649,Z1649⟩,⟨Z2503,Z5859,Z2503,Z2503⟩,⟨Z3445,Z7347,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4711 u56 56) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1900,(R Z5401 u90 90),Z1900,Z1900⟩,⟨Z2674,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2674,Z2674⟩,⟨Z3712,(R Z7693 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4110 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5051 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2149,Z5665,Z2149,Z2149⟩,⟨(R u121 Z2955 121),(R (R Z6837 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z450,(R (R (R Z4302 u56 56) u90 90) u120 120),Z450,Z450⟩,⟨Z1476,(R Z5188 u84 84),Z1476,Z1476⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5776 u56 56) u120 120),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3243,(R Z6996 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z692,Z4564,Z692,Z692⟩,⟨Z1714,(R Z5309 u86 86),Z1714,Z1714⟩,⟨(R u121 Z2548 121),(R (R Z5974 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z7450 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z4917 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1948,(R Z5512 u107 107),Z1948,Z1948⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6758 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3776,(R Z7754 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z4151 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5077 u84 84) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2198,Z5696,Z2198,Z2198⟩,⟨(R u57 Z3020 57),(R (R (R Z6857 u4 4) u68 68) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4388 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1557,(R Z5224 u86 86),Z1557,Z1557⟩,⟨(R Z2427 u45 45),(R Z5800 u107 107),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R u126 Z3306 126),Z7107,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4599 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1792,(R Z5351 u90 90),Z1792,Z1792⟩,⟨(R Z2607 u98 98),Z6083,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3591,(R Z7526 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z917,(R Z4941 u90 90),Z917,Z917⟩,⟨(R u7 Z1987 7),Z5550,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,(R (R Z6782 u4 4) u68 68),Z2758,Z2758⟩,⟨Z3835,Z7851,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1060,Z5002,Z1060,Z1060⟩,⟨Z2041,Z5604,Z2041,Z2041⟩,⟨Z2836,(R (R Z6806 u4 4) u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4219 u86 86) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1368 91),(R Z5128 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2282,Z5734,Z2282,Z2282⟩,⟨Z3119,(R (R Z6882 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨Z620,Z4466,Z620,Z620⟩,⟨Z1595,(R (R (R Z5265 u56 56) u86 86) u120 120),Z1595,Z1595⟩,⟨Z2481,Z5843,Z2481,Z2481⟩,⟨Z3385,Z7277,Z3385,Z3385⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4684 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1850,(R Z5380 u90 90),Z1850,Z1850⟩,⟨Z2656,(R (R Z6719 u4 4) u68 68),Z2656,Z2656⟩,⟨Z3656,(R Z7633 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4055 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z5028 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,(R (R Z5647 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u57 Z2941 57),(R (R Z6822 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4267 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1393 91),(R (R Z5161 u84 84) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5756 u107 107),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u126 Z3205 126),(R Z6949 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4519 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1655,(R Z5293 u86 86),Z1655,Z1655⟩,⟨Z2507,(R (R Z5866 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3454,Z7364,Z3454,Z3454⟩⟩,⟨⟨Z808,(R (R Z4724 u56 56) u120 120),Z808,Z808⟩,⟨(R u109 Z1908 109),(R Z5406 u90 90),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2681,(R (R Z6744 u4 4) u68 68),Z2681,Z2681⟩,⟨Z3718,Z7701,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5055 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z5670,Z2159,Z2159⟩,⟨(R u121 Z2962 121),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4308 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1487,(R (R Z5194 u86 86) u90 90),Z1487,Z1487⟩,⟨(R u126 Z2388 126),(R (R Z5780 u56 56) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3256,Z7024,Z3256,Z3256⟩⟩,⟨⟨Z700,Z4574,Z700,Z700⟩,⟨Z1726,(R Z5329 u90 90),Z1726,Z1726⟩,⟨Z2564,(R (R (R Z5998 u4 4) u68 68) u98 98),Z2564,Z2564⟩,⟨Z3530,Z7503,Z3530,Z3530⟩⟩,⟨⟨Z869,(R Z4923 u86 86),Z869,Z869⟩,⟨Z1954,(R (R Z5529 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2723,(R (R Z6762 u4 4) u68 68),Z2723,Z2723⟩,⟨Z3783,(R Z7765 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4168 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2213,(R (R Z5705 u56 56) u120 120),Z2213,Z2213⟩,⟨(R u57 Z3032 57),(R (R (R Z6861 u4 4) u68 68) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4404,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1574 u27 27),(R Z5235 u86 86),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2435,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2435,Z2435⟩,⟨Z3319,(R (R Z7129 u28 28) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2612 u98 98),Z6359,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3596,Z7537,Z3596,Z3596⟩⟩,⟨⟨(R u91 Z954 91),(R Z4947 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1995 7),Z5566,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2767 u125 125),(R (R Z6786 u4 4) u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,Z4975,Z974,Z974⟩,⟨(R u71 Z2012 71),Z5573,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2777 62),(R (R Z6791 u4 4) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),(R Z5111 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,Z5713,Z2245,Z2245⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z6868 u4 4) u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4414,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1582,(R Z5243 u86 86),Z1582,Z1582⟩,⟨Z2454,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2454,Z2454⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R Z4619 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R Z5368 u90 90),Z1818,Z1818⟩,⟨Z2623,(R Z6495 u28 28),Z2623,Z2623⟩,⟨Z3614,Z7571,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1073 u86 86),Z5010,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z2061,Z5613,Z2061,Z2061⟩,⟨Z2866,(R (R Z6811 u4 4) u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z342 7),(R Z4237 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),(R Z5142 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u76 Z2287 76),(R (R Z5740 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6900,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z631,Z4490,Z631,Z631⟩,⟨Z1614,(R Z5272 u86 86),Z1614,Z1614⟩,⟨Z2489,Z5849,Z2489,Z2489⟩,⟨Z3415,Z7301,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4699 u56 56) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5386 u90 90) u107 107),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2663,(R (R Z6725 u4 4) u68 68),Z2663,Z2663⟩,⟨Z3668,(R Z7648 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z5042,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5653,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4278 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z5768,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6976,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z680,(R (R Z4543 u56 56) u120 120),Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5299 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z5871,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3471,Z7409,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),Z4732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z5413 u90 90),Z1925,Z1925⟩,⟨Z2695,(R (R Z6750 u4 4) u68 68),Z2695,Z2695⟩,⟨Z3757,(R (R Z7741 u28 28) u98 98),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4127 u84 84) u90 90),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z5063 u84 84) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,(R Z5678 u107 107),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4375,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1498 u125 125),(R (R (R Z5199 u86 86) u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,(R (R Z5786 u56 56) u120 120),Z2401,Z2401⟩,⟨(R Z3261 u125 125),Z7070,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4582,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,(R Z5338 u90 90),Z1770,Z1770⟩,⟨Z2581,(R (R Z6018 u4 4) u68 68),Z2581,Z2581⟩,⟨Z3563,Z7513,Z3563,Z3563⟩⟩,⟨⟨Z882,(R Z4930 u86 86),Z882,Z882⟩,⟨(R Z1972 u98 98),(R Z5542 u107 107),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2743,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2743,Z2743⟩,⟨Z3803,(R Z7813 u98 98),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4988 u56 56) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u71 Z2019 71),Z5582,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2790 62),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4187 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5117 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2253,(R Z5719 u107 107),Z2253,Z2253⟩,⟨(R Z3092 u64 64),(R (R Z6874 u4 4) u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4434 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u91 Z1586 91),(R Z5248 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2463,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2463,Z2463⟩,⟨Z3341,Z7172,Z3341,Z3341⟩⟩,⟨⟨Z768,(R (R Z4663 u56 56) u120 120),Z768,Z768⟩,⟨Z1823,(R Z5372 u90 90),Z1823,Z1823⟩,⟨Z2635,Z6695,Z2635,Z2635⟩,⟨Z3619,(R Z7594 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3923,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5018 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2074,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2074,Z2074⟩,⟨(R Z2873 u120 120),(R (R Z6815 u4 4) u68 68),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4244 u56 56) u86 86) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1384 91),(R Z5150 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u109 Z2328 109),(R (R Z5747 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 Z3191 62),Z6911,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4502 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1637,(R (R Z5278 u86 86) u107 107),Z1637,Z1637⟩,⟨Z2498,(R (R Z5854 u56 56) u120 120),Z2498,Z2498⟩,⟨Z3428,(R Z7333 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z798,Z4706,Z798,Z798⟩,⟨Z1894,(R Z5397 u90 90),Z1894,Z1894⟩,⟨Z2668,(R (R Z6731 u4 4) u68 68),Z2668,Z2668⟩,⟨Z3707,(R (R Z7689 u28 28) u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4095,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z5047,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,(R (R Z5660 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u121 Z2951 121),(R (R Z6833 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4294 u90 90),Z436,Z436⟩,⟨(R Z1471 u30 30),(R Z5182 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2367 62),Z5773,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3233 u64 64),(R (R Z6993 u28 28) u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z686,(R Z4556 u107 107),Z686,Z686⟩,⟨(R u65 Z1703 65),(R (R (R Z5304 u56 56) u86 86) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R (R Z5962 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,(R (R Z7445 u28 28) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4912 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1936,(R Z5417 u90 90),Z1936,Z1936⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z6754 u4 4) u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3762,(R (R Z7747 u28 28) u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z286,(R Z4140 u84 84),Z286,Z286⟩,⟨Z1187,(R (R Z5071 u84 84) u86 86),Z1187,Z1187⟩,⟨(R Z2188 u98 98),Z5691,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6852 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4384,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1542 126),(R (R Z5206 u86 86) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2411,(R Z5797 u107 107),Z2411,Z2411⟩,⟨(R u126 Z3294 126),Z7083,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4594 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5346 u90 90),Z1787,Z1787⟩,⟨Z2586,(R Z6063 u28 28),Z2586,Z2586⟩,⟨Z3569,Z7520,Z3569,Z3569⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4936 u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1976 u98 98),Z5547,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2749,(R (R Z6779 u4 4) u68 68),Z2749,Z2749⟩,⟨Z3823,Z7829,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z4995,Z1032,Z1032⟩,⟨Z2024,Z5586,Z2024,Z2024⟩,⟨(R u126 Z2815 126),(R (R Z6801 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4206 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5123 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2279,(R Z5724 u107 107),Z2279,Z2279⟩,⟨Z3114,(R (R Z6878 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4459 u56 56) u120 120),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u91 Z1591 91),(R Z5258 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2477 u64 64),(R (R Z5840 u56 56) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3380,Z7224,Z3380,Z3380⟩⟩,⟨⟨Z778,Z4676,Z778,Z778⟩,⟨Z1830,(R Z5377 u90 90),Z1830,Z1830⟩,⟨Z2645,(R (R Z6716 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3645,Z7617,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1089,(R Z5023 u107 107),Z1089,Z1089⟩,⟨(R Z2080 u120 120),Z5637,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2938 57),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4260 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1390 91),(R Z5156 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2336 109),(R (R Z5751 u56 56) u120 120),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 Z3202 126),Z6934,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,Z4510,Z654,Z654⟩,⟨Z1650,(R (R Z5283 u86 86) u107 107),Z1650,Z1650⟩,⟨Z2504,(R (R Z5860 u56 56) u120 120),Z2504,Z2504⟩,⟨Z3446,Z7349,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4712 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u109 Z1902 109),(R Z5402 u90 90),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2675,(R (R (R Z6740 u4 4) u68 68) u98 98),Z2675,Z2675⟩,⟨Z3713,(R Z7694 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4111 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5052,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z5666,Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R (R Z6838 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z457,(R (R (R Z4303 u56 56) u90 90) u120 120),Z457,Z457⟩,⟨Z1481,(R Z5189 u84 84),Z1481,Z1481⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5777,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3245,(R Z6997 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z693,Z4566,Z693,Z693⟩,⟨Z1720,(R (R (R Z5310 u56 56) u86 86) u120 120),Z1720,Z1720⟩,⟨(R u121 Z2550 121),(R (R Z5978 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,Z7471,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1949,Z5514,Z1949,Z1949⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6759 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3778,(R Z7762 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R Z4154 u84 84) u107 107),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5078 u84 84) u90 90),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2207,(R (R Z5699 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R (R (R Z6858 u4 4) u68 68) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4394,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1562,(R Z5231 u86 86),Z1562,Z1562⟩,⟨(R u109 Z2429 109),(R Z5801 u107 107),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R Z3315 u120 120),(R Z7118 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4600 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R Z5353 u90 90),Z1794,Z1794⟩,⟨Z2608,Z6087,Z2608,Z2608⟩,⟨Z3593,(R Z7528 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z938 u27 27),(R Z4942 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1990 7),(R Z5552 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2761,Z2761⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,Z5005,Z1064,Z1064⟩,⟨Z2048,(R (R Z5605 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2862,(R (R Z6807 u4 4) u68 68),Z2862,Z2862⟩⟩,⟨⟨Z334,(R Z4227 u86 86),Z334,Z334⟩,⟨(R u91 Z1369 91),(R (R Z5129 u84 84) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u76 Z2283 76),(R (R Z5735 u56 56) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3120,(R (R Z6883 u4 4) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R Z621 u45 45),Z4470,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u91 Z1597 91),(R Z5267 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2482,(R (R Z5844 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3386,Z7289,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z785 76),Z4688,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1861,(R Z5381 u90 90),Z1861,Z1861⟩,⟨Z2658,(R (R Z6720 u4 4) u68 68),Z2658,Z2658⟩,⟨Z3661,Z7634,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4056 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),Z5036,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),Z5648,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2942 57),(R (R Z6823 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5757 u107 107),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u126 Z3206 126),Z6950,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4520 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1656,(R Z5294 u86 86),Z1656,Z1656⟩,⟨(R u57 Z2509 57),(R (R Z5867 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,Z7377,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4726 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u109 Z1911 109),(R Z5407 u90 90),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2682,(R (R Z6745 u4 4) u68 68),Z2682,Z2682⟩,⟨Z3719,Z7728,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4118,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5056,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,Z5671,Z2160,Z2160⟩,⟨(R u121 Z2963 121),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4310 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1490,(R (R Z5195 u86 86) u90 90),Z1490,Z1490⟩,⟨(R u126 Z2390 126),Z5782,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3257,Z7056,Z3257,Z3257⟩⟩,⟨⟨Z701,(R (R Z4577 u56 56) u120 120),Z701,Z701⟩,⟨Z1729,(R (R Z5331 u90 90) u107 107),Z1729,Z1729⟩,⟨Z2572,(R (R Z6002 u4 4) u68 68),Z2572,Z2572⟩,⟨Z3531,Z7506,Z3531,Z3531⟩⟩,⟨⟨Z875,(R Z4925 u86 86),Z875,Z875⟩,⟨Z1960,Z5536,Z1960,Z1960⟩,⟨Z2729,(R (R Z6764 u4 4) u68 68),Z2729,Z2729⟩,⟨Z3784,(R Z7766 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4172 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5086 u84 84) u90 90),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2214,(R (R Z5706 u56 56) u120 120),Z2214,Z2214⟩,⟨(R u121 Z3045 121),(R (R Z6864 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4408,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1578 u27 27),(R Z5236 u86 86),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2437,(R Z5806 u107 107),Z2437,Z2437⟩,⟨Z3320,(R Z7130 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,(R Z5362 u90 90),Z1814,Z1814⟩,⟨Z2613,Z6379,Z2613,Z2613⟩,⟨Z3608,Z7550,Z3608,Z3608⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1996 7),Z5567,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2769 u125 125),(R (R Z6787 u4 4) u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R (R Z4976 u56 56) u120 120),Z977,Z977⟩,⟨(R u71 Z2013 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2780 62),(R (R Z6793 u4 4) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2247,(R (R Z5714 u56 56) u120 120),Z2247,Z2247⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6869 u4 4) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4418,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1583,(R (R (R Z5244 u56 56) u86 86) u120 120),Z1583,Z1583⟩,⟨Z2455,(R Z5812 u107 107),Z2455,Z2455⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),Z4651,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R Z5369 u90 90),Z1819,Z1819⟩,⟨Z2629,Z6519,Z2629,Z2629⟩,⟨Z3615,Z7577,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u86 86),Z5011,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2067,(R (R Z5614 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2868,(R (R Z6812 u4 4) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),(R Z4239 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u76 Z2288 76),Z5741,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6903,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u109 Z632 109),Z4494,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5273 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R (R Z5850 u56 56) u120 120),Z2490,Z2490⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4700 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2664,(R (R Z6726 u4 4) u68 68),Z2664,Z2664⟩,⟨Z3672,(R Z7651 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5043,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5656,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2947 57),(R (R Z6830 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4279 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5177 u84 84),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z5769,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3211,(R Z6982 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z681,(R (R Z4544 u56 56) u120 120),Z681,Z681⟩,⟨(R u65 Z1698 65),(R (R (R Z5300 u56 56) u86 86) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R (R Z5872 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4904 u84 84) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R Z5414 u90 90),Z1928,Z1928⟩,⟨Z2700,(R (R Z6751 u4 4) u68 68),Z2700,Z2700⟩,⟨Z3758,(R (R Z7742 u28 28) u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4128 u84 84) u90 90),Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R Z5066 u84 84) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u98 98),(R Z5679 u107 107),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6849 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4380,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1499 u125 125),(R (R Z5201 u86 86) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,(R (R Z5787 u56 56) u120 120),Z2406,Z2406⟩,⟨(R Z3263 u125 125),(R Z7072 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),Z4584,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R Z5339 u90 90),Z1773,Z1773⟩,⟨Z2582,(R (R Z6022 u4 4) u68 68),Z2582,Z2582⟩,⟨Z3564,Z7515,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4932 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1973 u98 98),Z5544,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2744,(R (R (R Z6771 u4 4) u68 68) u98 98),Z2744,Z2744⟩,⟨Z3805,Z7822,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4989,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u71 Z2021 71),Z5583,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2792 62),(R (R Z6797 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4188 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R (R Z5118 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z5721 u107 107),Z2254,Z2254⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6875 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4448,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1588,(R (R Z5249 u86 86) u107 107),Z1588,Z1588⟩,⟨Z2467,(R Z5816 u107 107),Z2467,Z2467⟩,⟨Z3372,Z7199,Z3372,Z3372⟩⟩,⟨⟨Z772,(R (R Z4664 u56 56) u120 120),Z772,Z772⟩,⟨Z1824,(R (R Z5373 u90 90) u107 107),Z1824,Z1824⟩,⟨Z2637,(R (R Z6713 u4 4) u68 68),Z2637,Z2637⟩,⟨Z3620,Z7602,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3931,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R Z2077 u120 120),Z5632,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2874 u120 120),(R (R Z6816 u4 4) u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4250 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1386 91),(R Z5151 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u109 Z2330 109),Z5748,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6920,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z646,(R (R Z4503 u56 56) u120 120),Z646,Z646⟩,⟨Z1640,(R (R Z5279 u86 86) u107 107),Z1640,Z1640⟩,⟨Z2501,(R (R Z5857 u56 56) u120 120),Z2501,Z2501⟩,⟨Z3430,Z7337,Z3430,Z3430⟩⟩,⟨⟨Z799,Z4708,Z799,Z799⟩,⟨(R Z1895 u45 45),(R Z5399 u90 90),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2669,(R (R Z6733 u4 4) u68 68),Z2669,Z2669⟩,⟨Z3708,(R Z7690 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z5661,Z2145,Z2145⟩,⟨(R u121 Z2952 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4296 u90 90),Z440,Z440⟩,⟨(R Z1472 u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2368 62),Z5774,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3234 u64 64),(R Z6994 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z687,Z4562,Z687,Z687⟩,⟨(R u65 Z1704 65),(R (R (R Z5307 u56 56) u86 86) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R (R Z5970 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3509,(R Z7446 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R Z4914 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z5510,Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z6756 u4 4) u68 68) u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z288,(R Z4142 u84 84),Z288,Z288⟩,⟨Z1193,(R (R Z5072 u84 84) u86 86),Z1193,Z1193⟩,⟨Z2194,Z5693,Z2194,Z2194⟩,⟨Z3018,(R (R Z6854 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z493,(R Z4386 u107 107),Z493,Z493⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5207 u86 86) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2423 u45 45),(R Z5798 u107 107),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u126 Z3302 126),Z7084,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4595 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1788,Z1788⟩,⟨Z2590,Z6079,Z2590,Z2590⟩,⟨Z3570,(R Z7524 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4938 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2755,(R (R Z6780 u4 4) u68 68),Z2755,Z2755⟩,⟨Z3830,Z7832,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z4996,Z1044,Z1044⟩,⟨Z2030,(R (R Z5595 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R Z2821 u86 86) u120 120),(R (R Z6802 u4 4) u68 68),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4211 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2280,Z5732,Z2280,Z2280⟩,⟨Z3117,(R (R Z6879 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4460 u56 56) u120 120),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u91 Z1592 91),(R Z5261 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2478 u64 64),Z5841,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4682 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1843 u4 4),(R Z5378 u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2646,(R (R Z6717 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3647,Z7622,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4050 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1092,(R Z5024 u107 107),Z1092,Z1092⟩,⟨(R Z2081 u120 120),(R (R Z5640 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2939 57),(R (R Z6820 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4264 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1391 91),(R (R Z5158 u84 84) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2339 109),(R Z5754 u107 107),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 Z3203 126),(R Z6936 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z657,Z4514,Z657,Z657⟩,⟨Z1653,(R (R Z5284 u86 86) u107 107),Z1653,Z1653⟩,⟨Z2505,(R (R Z5861 u56 56) u120 120),Z2505,Z2505⟩,⟨Z3447,(R Z7355 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4722 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1903,(R Z5403 u90 90),Z1903,Z1903⟩,⟨Z2676,(R (R Z6741 u4 4) u68 68),Z2676,Z2676⟩,⟨Z3715,(R Z7695 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4112 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5053,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,Z5668,Z2154,Z2154⟩,⟨(R u121 Z2957 121),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,(R (R (R Z4304 u56 56) u90 90) u120 120),Z459,Z459⟩,⟨Z1484,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1484,Z1484⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5778,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3247,(R Z7000 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z695,Z4567,Z695,Z695⟩,⟨Z1723,(R (R (R Z5311 u56 56) u86 86) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2551 121),(R (R Z5986 u4 4) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,Z7488,Z3527,Z3527⟩⟩,⟨⟨Z859,(R Z4920 u84 84),Z859,Z859⟩,⟨Z1952,(R (R Z5518 u56 56) u120 120),Z1952,Z1952⟩,⟨Z2719,(R (R Z6760 u4 4) u68 68),Z2719,Z2719⟩,⟨Z3780,(R Z7763 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z297 u86 86),(R (R Z4155 u84 84) u107 107),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2210,(R (R Z5702 u56 56) u120 120),Z2210,Z2210⟩,⟨(R u57 Z3029 57),(R (R (R Z6859 u4 4) u68 68) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4400,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1563,(R (R (R Z5232 u56 56) u86 86) u120 120),Z1563,Z1563⟩,⟨(R u109 Z2430 109),(R Z5802 u107 107),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3317,Z7124,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4609 u56 56) u107 107) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1797,(R (R Z5354 u90 90) u107 107),Z1797,Z1797⟩,⟨(R Z2610 u98 98),Z6095,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3594,(R Z7529 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z940,(R Z4945 u90 90),Z940,Z940⟩,⟨(R u7 Z1992 7),(R Z5553 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,(R (R Z6784 u4 4) u68 68),Z2764,Z2764⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,Z5006,Z1067,Z1067⟩,⟨(R Z2053 u56 56),(R Z5608 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2863,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),(R Z4231 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1370 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u76 Z2284 76),Z5736,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3121,Z6889,Z3121,Z3121⟩⟩,⟨⟨(R Z623 u45 45),Z4475,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u91 Z1598 91),(R (R Z5268 u86 86) u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2485,Z5845,Z2485,Z2485⟩,⟨Z3388,Z7292,Z3388,Z3388⟩⟩,⟨⟨Z787,Z4690,Z787,Z787⟩,⟨(R Z1865 u98 98),(R (R Z5383 u90 90) u107 107),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2660,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2660,Z2660⟩,⟨Z3663,Z7639,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4058 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),Z5038,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2099 57),(R (R Z5650 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2943 57),(R (R Z6824 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4274 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1427 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u126 Z3207 126),Z6964,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z677 u30 30),Z4527,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1657,(R (R (R Z5295 u56 56) u86 86) u120 120),Z1657,Z1657⟩,⟨(R u57 Z2512 57),Z5868,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,Z7384,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4727 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1914 109),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2686,(R (R Z6746 u4 4) u68 68),Z2686,Z2686⟩,⟨Z3722,Z7732,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4119,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z5674 u107 107),Z2161,Z2161⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4311 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1495 u125 125),(R (R Z5196 u86 86) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2391 126),(R (R Z5783 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3258 u125 125),(R Z7058 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z702,(R (R Z4578 u56 56) u120 120),Z702,Z702⟩,⟨Z1732,(R Z5334 u90 90),Z1732,Z1732⟩,⟨Z2573,(R (R Z6006 u4 4) u68 68),Z2573,Z2573⟩,⟨Z3533,Z7509,Z3533,Z3533⟩⟩,⟨⟨Z877,(R Z4926 u86 86),Z877,Z877⟩,⟨Z1965,Z5538,Z1965,Z1965⟩,⟨Z2735,(R (R Z6765 u4 4) u68 68),Z2735,Z2735⟩,⟨Z3789,(R Z7767 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5087 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2242,Z5710,Z2242,Z2242⟩,⟨(R u121 Z3046 121),(R (R Z6865 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4410 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1579 u27 27),(R Z5237 u86 86),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u109 Z2441 109),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3321,(R Z7132 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R Z4614 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),(R Z5363 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2616,Z6387,Z2616,Z2616⟩,⟨Z3610,Z7562,Z3610,Z3610⟩⟩,⟨⟨(R u91 Z961 91),(R Z4950 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1997 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2770 u125 125),(R (R Z6788 u4 4) u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,Z4980,Z983,Z983⟩,⟨(R u71 Z2016 71),(R (R Z5578 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),(R (R Z6794 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4184 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5113 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2248,Z5715,Z2248,Z2248⟩,⟨Z3071,(R (R Z6870 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z585 76),Z4419,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1584 91),(R Z5245 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2459,(R Z5813 u107 107),Z2459,Z2459⟩,⟨Z3333,Z7156,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),Z4659,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1820,Z1820⟩,⟨Z2632,(R Z6562 u28 28),Z2632,Z2632⟩,⟨Z3616,Z7581,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z5014,Z1075,Z1075⟩,⟨Z2069,Z5615,Z2069,Z2069⟩,⟨Z2869,(R (R Z6813 u4 4) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4242 u56 56) u86 86) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1378 91),(R Z5147 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2289 u107 107),Z5742,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u62 Z3181 62),Z6905,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u109 Z635 109),Z4498,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5274 u56 56) u86 86) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R (R Z5851 u56 56) u120 120),Z2491,Z2491⟩,⟨Z3425,Z7314,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z796 76),Z4702,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,(R (R Z5388 u90 90) u107 107),Z1871,Z1871⟩,⟨Z2665,(R (R Z6727 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3677,Z7672,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5657,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2948 57),(R (R (R Z6831 u4 4) u68 68) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4280 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2364 62),(R (R Z5771 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3231,Z6983,Z3231,Z3231⟩⟩,⟨⟨Z683,(R Z4554 u107 107),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5301 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R (R Z5954 u4 4) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,Z7420,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z4910 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1929,Z1929⟩,⟨Z2706,(R (R Z6752 u4 4) u68 68),Z2706,Z2706⟩,⟨Z3759,(R (R Z7743 u28 28) u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z269,(R Z4136 u84 84),Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z5067 u84 84) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z5689,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6850 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4382,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1530 126),(R (R Z5204 u86 86) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,Z5788,Z2407,Z2407⟩,⟨(R u126 Z3291 126),Z7076,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4586,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R Z5342 u90 90),Z1779,Z1779⟩,⟨Z2584,Z6055,Z2584,Z2584⟩,⟨Z3566,Z7518,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4933 u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1974,Z5545,Z1974,Z1974⟩,⟨Z2745,(R (R Z6773 u4 4) u68 68),Z2745,Z2745⟩,⟨Z3806,Z7825,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z5584 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2803 126),(R (R (R Z6798 u4 4) u68 68) u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4191 u86 86) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z5120 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6876 u4 4) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4452,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1589,(R Z5254 u86 86),Z1589,Z1589⟩,⟨Z2472,Z5838,Z2472,Z2472⟩,⟨Z3373,Z7203,Z3373,Z3373⟩⟩,⟨⟨Z773,Z4666,Z773,Z773⟩,⟨Z1826,(R Z5375 u90 90),Z1826,Z1826⟩,⟨Z2642,(R (R Z6714 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3632,Z7612,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,Z5020,Z1083,Z1083⟩,⟨Z2078,Z5634,Z2078,Z2078⟩,⟨(R Z2875 u120 120),(R (R Z6817 u4 4) u68 68),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4251 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1388 91),(R Z5153 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2332 109),Z5749,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u126 Z3200 126),(R Z6922 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z652,(R (R Z4504 u56 56) u120 120),Z652,Z652⟩,⟨Z1643,(R (R Z5281 u86 86) u107 107),Z1643,Z1643⟩,⟨Z2502,Z5858,Z2502,Z2502⟩,⟨Z3443,(R Z7343 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z800,(R (R Z4710 u56 56) u120 120),Z800,Z800⟩,⟨(R u109 Z1899 109),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2670,(R (R Z6735 u4 4) u68 68),Z2670,Z2670⟩,⟨Z3710,(R Z7691 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,⟨(R u7 Z1146 7),Z5050,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,(R Z5663 u107 107),Z2147,Z2147⟩,⟨(R u121 Z2953 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z447,(R (R (R Z4301 u56 56) u90 90) u120 120),Z447,Z447⟩,⟨Z1475,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1475,Z1475⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5775,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R Z3235 u64 64),(R Z6995 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z690,Z4563,Z690,Z690⟩,⟨(R Z1706 u98 98),(R Z5308 u86 86),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2547 121),(R (R Z5971 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3512,(R Z7448 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R Z4915 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1940,Z5511,Z1940,Z1940⟩,⟨(R Z2716 u84 84),(R (R Z6757 u4 4) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3764,(R Z7751 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z291,(R Z4150 u84 84),Z291,Z291⟩,⟨(R Z1205 u56 56),(R (R Z5075 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2196,(R (R Z5695 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u57 Z3019 57),(R (R (R Z6856 u4 4) u68 68) u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4387 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1553,(R Z5222 u86 86),Z1553,Z1553⟩,⟨Z2426,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2426,Z2426⟩,⟨(R u126 Z3303 126),Z7104,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4596 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R Z5350 u90 90),Z1791,Z1791⟩,⟨Z2599,Z6081,Z2599,Z2599⟩,⟨Z3589,(R Z7525 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4940 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1986 7),Z5549,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,(R (R Z6781 u4 4) u68 68),Z2757,Z2757⟩,⟨Z3833,Z7838,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,(R (R Z4999 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2035,Z5598,Z2035,Z2035⟩,⟨Z2825,(R (R Z6804 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4215 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5125 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2281 76),Z5733,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3118,(R (R Z6880 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨Z599,Z4462,Z599,Z599⟩,⟨Z1594,(R Z5264 u86 86),Z1594,Z1594⟩,⟨(R Z2480 u64 64),Z5842,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3384,(R Z7254 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4683 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1849,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1849,Z1849⟩,⟨Z2649,(R (R Z6718 u4 4) u68 68),Z2649,Z2649⟩,⟨Z3651,Z7627,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4054 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1095,Z1095⟩,⟨(R Z2082 u120 120),(R (R Z5644 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2940 57),(R (R (R Z6821 u4 4) u68 68) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4266 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1392 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5755 u107 107),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u126 Z3204 126),Z6940,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,Z4515,Z663,Z663⟩,⟨Z1654,(R Z5292 u86 86),Z1654,Z1654⟩,⟨Z2506,(R (R Z5863 u56 56) u120 120),Z2506,Z2506⟩,⟨Z3452,(R Z7356 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z804,(R (R Z4723 u56 56) u120 120),Z804,Z804⟩,⟨(R u109 Z1905 109),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2680,(R (R Z6743 u4 4) u68 68),Z2680,Z2680⟩,⟨Z3716,(R Z7696 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,(R (R Z5669 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R (R (R (R Z6840 u4 4) u28 28) u68 68) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z460,(R Z4306 u90 90),Z460,Z460⟩,⟨Z1485,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z5779,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3255,Z7016,Z3255,Z3255⟩⟩,⟨⟨Z699,Z4570,Z699,Z699⟩,⟨Z1724,(R Z5312 u86 86),Z1724,Z1724⟩,⟨Z2560,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2560,Z2560⟩,⟨Z3528,(R Z7502 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z864,(R (R Z4921 u86 86) u90 90),Z864,Z864⟩,⟨Z1953,Z5519,Z1953,Z1953⟩,⟨Z2720,(R (R Z6761 u4 4) u68 68),Z2720,Z2720⟩,⟨Z3782,(R Z7764 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z298 u86 86),(R Z4163 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5081 u84 84) u90 90),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2212,Z5703,Z2212,Z2212⟩,⟨(R u57 Z3030 57),(R (R (R Z6860 u4 4) u68 68) u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4402,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1569,(R Z5234 u86 86),Z1569,Z1569⟩,⟨(R u109 Z2431 109),(R Z5803 u107 107),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3318,(R Z7128 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1803,(R Z5356 u90 90),Z1803,Z1803⟩,⟨(R Z2611 u98 98),(R Z6311 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3595,(R Z7530 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z943 u27 27),(R Z4946 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2766 u125 125),(R (R (R Z6785 u4 4) u68 68) u98 98),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),Z5008,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2057,Z5610,Z2057,Z2057⟩,⟨Z2864,(R (R Z6809 u4 4) u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),(R Z4232 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),(R Z5138 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2285,Z5737,Z2285,Z2285⟩,⟨Z3123,(R Z6891 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z628,(R Z4478 u107 107),Z628,Z628⟩,⟨Z1603,(R Z5270 u86 86),Z1603,Z1603⟩,⟨Z2486,(R (R Z5847 u56 56) u120 120),Z2486,Z2486⟩,⟨Z3390,Z7295,Z3390,Z3390⟩⟩,⟨⟨Z788,Z4692,Z788,Z788⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z5384 u90 90) u107 107),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2661,(R (R (R Z6723 u4 4) u68 68) u98 98),Z2661,Z2661⟩,⟨Z3665,(R Z7645 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4075,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1101 u30 30),(R (R Z5039 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5651 u56 56) u120 120),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2944 57),(R (R Z6826 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4275 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5172 u84 84),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5759 u107 107),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u126 Z3208 126),(R Z6972 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z678 u30 30),Z4530,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1658,(R Z5297 u86 86),Z1658,Z1658⟩,⟨(R u57 Z2518 57),(R (R Z5869 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z7385,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4728 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1920,(R Z5411 u90 90),Z1920,Z1920⟩,⟨Z2690,(R (R Z6748 u4 4) u68 68),Z2690,Z2690⟩,⟨Z3753,(R (R Z7733 u28 28) u98 98),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4122 u84 84) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5060 u84 84) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,(R Z5676 u107 107),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4312 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1496 u125 125),(R (R Z5197 u86 86) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2393 126),Z5784,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3259 u125 125),Z7062,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z703,(R (R Z4579 u56 56) u120 120),Z703,Z703⟩,⟨Z1735,(R Z5336 u90 90),Z1735,Z1735⟩,⟨Z2576,(R (R Z6010 u4 4) u68 68),Z2576,Z2576⟩,⟨Z3534,Z7510,Z3534,Z3534⟩⟩,⟨⟨Z878,(R Z4927 u86 86),Z878,Z878⟩,⟨Z1966,(R (R Z5539 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2740,(R (R Z6766 u4 4) u68 68),Z2740,Z2740⟩,⟨Z3800,(R Z7768 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R Z5105 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z5711,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6866 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4411 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1580 91),(R (R Z5238 u86 86) u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u109 Z2443 109),(R Z5809 u107 107),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3323,(R Z7134 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),(R Z4616 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),(R Z5366 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2619,Z6395,Z2619,Z2619⟩,⟨Z3611,Z7566,Z3611,Z3611⟩⟩,⟨⟨(R Z966 u84 84),(R Z4951 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),Z5570,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2771 u125 125),(R (R Z6789 u4 4) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30492 ok30492)
