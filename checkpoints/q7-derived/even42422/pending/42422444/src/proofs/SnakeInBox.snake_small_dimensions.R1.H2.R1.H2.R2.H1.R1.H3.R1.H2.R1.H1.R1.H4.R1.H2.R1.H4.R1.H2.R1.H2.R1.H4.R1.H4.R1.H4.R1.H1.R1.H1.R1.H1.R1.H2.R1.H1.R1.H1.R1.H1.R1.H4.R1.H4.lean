import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 15101075613) (lf 7379535384781250838556) (lf 15101075613) (lf 15101075613)) (node (lf 11953868503918762827780) (lf 1008918475173527628) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 131407277777123) (lf 101166076330020) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 79791760605864921497911300) (lf 9060024331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267570048622602) (lf 954868679756480552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044949476249731208) (lf 7674512142180183867400) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 104465953390654) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1117002667811340360) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 128654404042796) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 936823495189987336) (lf 1712209) (lf 1712209)) (lf 69826438225983)) (node (node (lf 10268893321) (lf 7527109335172172431384) (lf 10268893321) (lf 10268893321)) (node (lf 12685107357) (lf 7822338323837052616762) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 7674593213570546450452) (lf 6241755165) (lf 6241755165)) (lf 3309861))) (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 7527172387765978988572) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1053958869493825620) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 882806693175001126) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 954848891969896476) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 112158642372648) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 7674584199774221926408) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 114361558040656) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 918839882200645686) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 7674512144379207122956) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3350935)) (node (node (lf 12550643867) (lf 109961363914776) (lf 12550643867) (lf 12550643867)) (node (lf 96111964126363120197550110) (lf 12483280954) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517712) (lf 7674737328758622568468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 15704506474) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 936839987864404006) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7526974222789667537028) (lf 1138728) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 11543167020) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 765686709349597192) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 8560226106682844512324) (lf 8523817079) (lf 8523817079))) (node (node (lf 86321931657363) (lf 702645108377616408) (lf 86321931657363) (lf 86321931657363)) (node (lf 20669825044) (lf 13690830902) (lf 20669825044) (lf 20669825044)) (node (lf 14966907031) (lf 828753600296828940) (lf 14966907031) (lf 14966907031)) (lf 3211535)) (node (node (lf 103914386186389) (lf 1008889887871205400) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 954868682575216704) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859779) (lf 101165136805910) (lf 1859779) (lf 1859779)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 5460866824533992112136) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071986469458690250) (lf 7305766433879904206896) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433745) (lf 954865381221548043) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1071957875511640072) (lf 5302214727) (lf 5302214727)) (lf 141303956185273)) (node (node (lf 84022336846697872777953286) (lf 8264916047727113371672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 16643981366) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769369) (lf 7453376395475658784780) (lf 66526963769369) (lf 66526963769369)) (lf 3490073)) (node (node (lf 10671579287) (lf 85770363011100) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 9150539933640156676168) (lf 1597507) (lf 1597507)) (node (lf 129757943185604) (lf 7674755346455666966554) (lf 129757943185604) (lf 129757943185604)) (lf 3195205)))) (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 864778000343957648) (lf 8486340029205837201436) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 13758931139) (lf 136353133035596) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 7674737337554715590692) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 110511187435657) (lf 83571943850008) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431523) (lf 105561572507688) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094859710474) (lf 6493929528659879837704) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 69826438291535) (lf 909834889216999492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187981) (lf 13690830859) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 11543756844) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 8781695088973470040072) (lf 53331750363153) (lf 53331750363153)) (lf 14093884496544365527102)) (node (node (lf 12416393365) (lf 102264782405656) (lf 12416393365) (lf 12416393365)) (node (lf 864795044787617948) (lf 8265096210403906191418) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1576312652513787934) (lf 792714904183635988) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3260711))) (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 900805695837372444) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 126458870415456) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266164902) (lf 101166210547750) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 116556688949288) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 6494001586253917896712) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 130854232637528) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 15435874315) (lf 10403111059) (lf 10403111059)) (node (lf 105564995944592) (lf 12885426230) (lf 105564995944592) (lf 105564995944592)) (node (lf 51132995624981) (lf 8781316788803793485836) (lf 51132995624981) (lf 51132995624981)) (lf 3383707)) (node (node (lf 1286173) (lf 8265060162915189489688) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 109964048269376) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401323098192) (lf 936830092259754004) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 126454307012636) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 666609718919331852) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084331) (lf 828759099868315690) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 253969) (lf 94566456066059) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 8633913990591875072044) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 7305703361494888349704) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800631) (lf 8560199086184591867974) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525703317) (lf 8633778871607937433624) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512780695877238806) (lf 1053958868151468086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14899789974) (lf 7453250294686092181516) (lf 14899789974) (lf 14899789974)) (lf 3326223)) (node (node (lf 846763051944411276) (lf 136349643374616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744825) (lf 126456722931776) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 891795195497594902) (lf 15504007331) (lf 15504007331)) (lf 3244351))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 116553870131240) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 7305541231908302716936) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071985919098699946) (lf 882802289893998640) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695883) (lf 102263642112058) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 112161729380396) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8560145008904202862600) (lf 7449731143) (lf 7449731143)) (lf 140754200363192)) (node (node (lf 10256632915856606773254) (lf 774702707247513624) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399583387) (lf 7527136375461634375738) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987383320) (lf 8560181039900245147660) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277083)) (node (node (lf 14966579351) (lf 8633850931400998748188) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9150593976835685220424) (lf 13356277955) (lf 13356277955)) (node (lf 129757942939812) (lf 747687704002871332) (lf 129757942939812) (lf 129757942939812)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3539285) (lf 548875) (lf 548875)) (node (lf 1008911880251703440) (lf 7379562406379015110684) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 112713432342661) (lf 8634085149367948017748) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608413863) (lf 8781695104366632828964) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 900803497552822404) (lf 1035911486239457304) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204361715875) (lf 1053952271081603112) (lf 129204361715875) (lf 129204361715875)) (node (lf 13758980291) (lf 7674521149379438624776) (lf 13758980291) (lf 13758980291)) (node (lf 13503584176538181550126) (lf 1071964475802632260) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 14228185172) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 918836583665713206) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502259728) (lf 6124985642184786214924) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 141303889002688)) (node (node (lf 1269787) (lf 8265006119719660945432) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 123157785346106) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321423) (lf 936849887495585812) (lf 15101321423) (lf 15101321423)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 136354475212896) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 7674701309857208188966) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017453136196747268) (lf 109960223064104) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 15435874344) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7305658325498614562824) (lf 59928551661581) (lf 59928551661581)) (node (lf 811059) (lf 891817185730150462) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 954873077803057206) (lf 417811) (lf 417811)) (node (lf 12544200349672429731860) (lf 6272586616372495335436) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3260681)) (node (node (lf 1279072873654468628) (lf 8265096191712208519192) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 864796144299262110) (lf 8265060184905422045248) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17248821457) (lf 7305649325995941199894) (lf 17248821457) (lf 17248821457)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 136349911810076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729796874309) (lf 101166076616740) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 855785096081817648) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385031) (lf 109960223064118) (lf 385031) (lf 385031)) (node (lf 103915460010125) (lf 7822284272944942678060) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 8781442887394336833544) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023655) (lf 999907975236354118) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 837753097467265048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136352328261784) (lf 1035951066443415606) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 855785093665898508) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 6375596059) (lf 864776894657396764) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171377) (lf 12885934144) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638225093) (lf 7305649328194964455450) (lf 15638225093) (lf 15638225093)) (lf 3375425))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 8456159272) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 6051198663690790535176) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 936845485422542896) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 954868679756480523) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8634031084182186917932) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 882780299661443080) (lf 14966989007) (lf 14966989007)) (lf 1007725)) (node (node (lf 13745439023113) (lf 918817891968008216) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 105565599039546) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899822746) (lf 6125057704176870785044) (lf 14899822746) (lf 14899822746)) (lf 3391773)) (node (node (lf 15100797085) (lf 900805692213346332) (lf 15100797085) (lf 15100797085)) (node (lf 15235342531) (lf 136352864600136) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 7305676355290286866468) (lf 61029942616103) (lf 61029942616103)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 8634112170965712289876) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 7305703377987562766374) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 83571944439832) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 954875276826345512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772278987) (lf 6125057697579801018376) (lf 15772278987) (lf 15772278987)) (node (lf 131407344877774) (lf 1044943977549987910) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14027202705) (lf 116557293273172) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 12482723894) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8265082710607389065360) (lf 7010429357724455305228) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3252619)) (node (node (lf 10404224882845061103626) (lf 7527172385566955733016) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148511) (lf 1035930177333149754) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 855765298966937620) (lf 1843297) (lf 1843297)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766533) (lf 8634031075386093895708) (lf 2751766533) (lf 2751766533)) (node (lf 8486430125394151096454) (lf 1053968765098475622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757367775272) (lf 882796792335859750) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112710479093893) (lf 126453166161960) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 837764092583657516) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 8781397851398063046664) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 891820484265033796) (lf 2023603) (lf 2023603))) (node (node (lf 46731190542357) (lf 1032203) (lf 46731190542357) (lf 46731190542357)) (node (lf 102266595197074) (lf 1117002666804314166) (lf 102266595197074) (lf 102266595197074)) (node (lf 1745044) (lf 8559982881516640485388) (lf 1745044) (lf 1745044)) (lf 3195149)) (node (node (lf 10537361557) (lf 9150539907251877609496) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 8486457142587358347328) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 7305703369191469744150) (lf 6913024067) (lf 6913024067)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 126455045701766) (lf 900814488306286632) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729259970569) (lf 114361558327376) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900334283) (lf 936849889374634032) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 81605370723245044590002182) (lf 136348502523958) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 9150449846254446313516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 909828288926007304) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 1044949469739286608) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 954848893111279748) (lf 10200875032) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1531963) (lf 123153758814262) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 101164465717260) (lf 48933972287513) (lf 48933972287513)) (lf 3227927)) (node (node (lf 1302683) (lf 1008892084880736284) (lf 1302683) (lf 1302683)) (node (lf 141300197695665) (lf 112163608428616) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709701) (lf 1044936278955327514) (lf 15906709701) (lf 15906709701)) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 1053944574500093992) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 7010429355525432049672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 8781695110963702595632) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 12886040640) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 891787498916200456) (lf 16040714443) (lf 16040714443)) (lf 2105581)) (node (node (lf 1261056275853246472) (lf 10200989720) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 846779546229620890) (lf 8265042167208377647162) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321741) (lf 6494001592850987663380) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 12953297049) (lf 10469425180) (lf 12953297049) (lf 12953297049)) (node (lf 97926090784102505085681668) (lf 8634031101774372962380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 8560081973902582349860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244363))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 12953264273) (lf 7527109337371195686940) (lf 12953264273) (lf 12953264273)) (node (lf 112713432342723) (lf 126457528238156) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643271) (lf 1044936279626416164) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 79791760605869319544422404) (lf 9060139019) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267569981440010) (lf 1008911876090232872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 666607517547266056) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1044939579503476798) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 109960223506504) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412365) (lf 8560226073697495678984) (lf 53331750412365) (lf 53331750412365)) (lf 14093884496544902529118)) (node (node (lf 12416393367) (lf 7822257240352062128152) (lf 12416393367) (lf 12416393367)) (node (lf 12953559213) (lf 8265060181606887161914) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 747678907909849108) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 7822320292945868685340) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 136353669906516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266394278) (lf 891813892429758502) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1400971) (lf 10469212167) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1008922871206674472) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 738665111585325064) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 1044949475108126800) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 123154363039840) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 954868679756480566) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933443) (lf 666609716570521612) (lf 5704933443) (lf 5704933443)) (lf 3449251)) (node (node (lf 12550660251) (lf 9150485864056349065240) (lf 12550660251) (lf 12550660251)) (node (lf 96114251527134608856825886) (lf 1116994970625966138) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457348696) (lf 891794095985967124) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1117021358905032810) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712016073) (lf 8560226090190170095654) (lf 16712016073) (lf 16712016073))) (node (node (lf 7527046280383705464964) (lf 136348502523944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 94566456148012) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871693) (lf 828759097586614280) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 999906875724726340) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235091) (lf 7379400274593406222360) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 112158642372662) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 7305658327697637818380) (lf 16577716375) (lf 16577716375)) (lf 3244303)) (node (node (lf 10537312397) (lf 126454038577176) (lf 10537312397) (lf 10537312397)) (node (lf 12953575613) (lf 123158187999296) (lf 12953575613) (lf 12953575613)) (node (lf 1859747) (lf 1044936278686892054) (lf 1859747) (lf 1859747)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 94566456066088) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 6124949611188743929864) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458690218) (lf 8560145030894435418160) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695889) (lf 12482723847) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 9150485875051465343020) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (lf 140754200477928)) (node (node (lf 10256524826167014998022) (lf 8486276976612030644248) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 1032246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426767385) (lf 7674737324360576057356) (lf 66526426767385) (lf 66526426767385)) (lf 3162395)) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 954873080621727816) (lf 4765294659) (lf 4765294659)) (node (lf 129757943185572) (lf 6494001601647080685604) (lf 129757943185572) (lf 129757943185572)) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 1008893188419813520) (lf 102265050841116) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14295802051) (lf 13691240524) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 891802892078989348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 684626317392527492) (lf 864774700399067160) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204227498147) (lf 918844280247222312) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328513094792527882) (lf 828744803935240200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503584176538450182190) (lf 936856486981271620) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11879456909) (lf 112158642372619) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1116987274044571692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 5534689831825006821388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018081)) (node (node (lf 101715094446217) (lf 9150422813661565763608) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 8560081965106489327636) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309863))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 7822338307344378200092) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1035951068054077536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 999900283486847014) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 85770967695388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1053965465221333032) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 828753600028393480) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 1044957171689521246) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1116998268757737526) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 7010438364923710062604) (lf 51133264076821) (lf 51133264076821)) (lf 3178761)) (node (node (lf 15944730714125) (lf 8486421091800106762264) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 9150485886046581620800) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 999880487445659668) (lf 141302345490641) (lf 141302345490641)) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 1035913684658733084) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 101164466003980) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 7305703380186586021930) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 102263641554998) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 7674638242969750470664) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 936857580050448454) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 85772107743256) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184537) (lf 14227767350) (lf 136902151184537) (lf 136902151184537)) (node (lf 16510599318) (lf 828759097855049740) (lf 16510599318) (lf 16510599318)) (lf 3178773)) (node (node (lf 1302559) (lf 10201579544) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 1035933475868033088) (lf 12953575601) (lf 12953575601)) (node (lf 15772442819) (lf 8560181045397803286550) (lf 15772442819) (lf 15772442819)) (lf 3277119))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 123151745204264) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 630578720528236552) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 7674737344151785357360) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 102263037575179) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 9150503889449974857772) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 8781505937789120135176) (lf 7449862223) (lf 7449862223)) (lf 1040507)) (node (node (lf 10268893331) (lf 837753097467379736) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 6493929535256949604372) (lf 14966939803) (lf 14966939803)) (lf 3293467)) (node (node (lf 14966841503) (lf 94568469331996) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1008916276150272072) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8560036937906308562980) (lf 1892455) (lf 1892455)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3178841) (lf 286739) (lf 286739)) (node (lf 1008911880117485712) (lf 7527136358968959959068) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 14295834821) (lf 123159530176596) (lf 14295834821) (lf 14295834821)) (node (lf 131407143526599) (lf 828755801064947750) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900803498022609030) (lf 10201653272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167055019) (lf 13422362664) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 675614716802023432) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 936857586492899398) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 14227767307) (lf 14026940553) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 954865381221548086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556937) (lf 6272559594774731063308) (lf 123709085556937) (lf 123709085556937)) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 8633941001194523066392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 9150593969139103825978) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 101165002588180) (lf 15101321375) (lf 15101321375)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 2751766563) (lf 918820094346887196) (lf 2751766563) (lf 2751766563)) (node (lf 15503794375) (lf 15033417824) (lf 15503794375) (lf 15503794375)) (node (lf 57731273269289) (lf 8560145025396877279270) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293082253) (lf 116557292929064) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 15704342568) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114947140) (lf 7674593206973476683784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 8560181067388035842110) (lf 679987) (lf 679987))) (node (node (lf 1946329107) (lf 16643981323) (lf 1946329107) (lf 1946329107)) (node (lf 3959873587) (lf 1008916274136809526) (lf 3959873587) (lf 3959873587)) (node (lf 12544200348022960848916) (lf 7010456379322219577356) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3293449)) (node (node (lf 1279072873654468620) (lf 8486457120597125791768) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105565935485086) (lf 112163071557696) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668560) (lf 828753600967917590) (lf 140752589668560) (lf 140752589668560)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 10470015004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 101166210834470) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176132714901618730) (lf 882806693846089776) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 385055) (lf 116557292929078) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 8265006130714777223212) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 855785093397463048) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 1044943972181147718) (lf 2039929) (lf 2039929))) (node (node (lf 954848893111279762) (lf 954846689523728408) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16644513944) (lf 1053965465221333046) (lf 16644513944) (lf 16644513944)) (node (lf 66526963769429) (lf 882806691430170636) (lf 66526963769429) (lf 66526963769429)) (lf 3326229)) (node (node (lf 4228112407) (lf 900805692213231644) (lf 4228112407) (lf 4228112407)) (node (lf 12953559225) (lf 1116998269160849472) (lf 12953559225) (lf 12953559225)) (node (lf 15638225061) (lf 828753601236353050) (lf 15638225061) (lf 15638225061)) (lf 3408193))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331929636) (lf 864793387331960872) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128106595131529) (lf 6124985639985762959368) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639370194860736556) (lf 8560226095687728234544) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1695903) (lf 1008911876090232843) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 8560172030501967134728) (lf 16040730831) (lf 16040730831)) (lf 1007709)) (node (node (lf 48929945346069) (lf 954846689523843096) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295844221098) (lf 9150449853951027707962) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1654938) (lf 6493992585651732906004) (lf 1654938) (lf 1654938)) (lf 3440925)) (node (node (lf 12953313433) (lf 918820090991263772) (lf 12953313433) (lf 12953313433)) (node (lf 15235375299) (lf 13422805064) (lf 15235375299) (lf 15235375299)) (node (lf 65427989127239) (lf 828759099465662500) (lf 65427989127239) (lf 65427989127239)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 105563585773596) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 126458065109076) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941351) (lf 792724799788285990) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 85770967105564) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 1008918473160097832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246211) (lf 6493992579054663139336) (lf 15772246211) (lf 15772246211)) (node (lf 131407344877742) (lf 1071965575314260038) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 116556688949259) (lf 1204243) (lf 1204243)) (node (lf 11215908654132547092496) (lf 1116994970222805046) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 941365585509941392) (lf 7231790286609372577804) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260675)) (node (node (lf 10671595675) (lf 7822320290746845429784) (lf 10671595675) (lf 10671595675)) (node (lf 69823216705591) (lf 128655343566906) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051161) (lf 7305793440084505690132) (lf 53332690051161) (lf 53332690051161)) (lf 3326251))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 116558702215196) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 136354877866086) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 7674737338654227218470) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112711552835717) (lf 128652189450280) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 864785690750533676) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 6494019600652427411464) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 8191246189211708604484) (lf 1859763) (lf 1859763))) (node (node (lf 5704458261) (lf 1138814) (lf 5704458261) (lf 5704458261)) (node (lf 20669939748) (lf 109959619084342) (lf 20669939748) (lf 20669939748)) (node (lf 14295793812) (lf 8781343810401557757964) (lf 14295793812) (lf 14295793812)) (lf 3244301)) (node (node (lf 10537361549) (lf 954846692342661144) (lf 10537361549) (lf 10537361549)) (node (lf 21475369022) (lf 8634031095177303195712) (lf 21475369022) (lf 21475369022)) (node (lf 6913024035) (lf 792716003695263766) (lf 6913024035) (lf 6913024035)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 126455515504774) (lf 954857684640038952) (lf 126455515504774) (lf 126455515504774)) (node (lf 57730333810761) (lf 12349038680) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962027) (lf 101166881636400) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187979) (lf 9060728886) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 864785694911365164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 936849886690279432) (lf 5436465223) (lf 5436465223)) (node (lf 206716307046488) (lf 1071971067906162768) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1237015) (lf 7084324427007554584600) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 15435874358) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 1044936278015803404) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 1302679) (lf 1053928081825529884) (lf 1302679) (lf 1302679)) (node (lf 17248559289) (lf 8265096218100487585864) (lf 17248559289) (lf 17248559289)) (node (lf 15906709669) (lf 7674701303260138422298) (lf 15906709669) (lf 15906709669)) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 12482723880) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 7231790284410349322248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941709) (lf 882809992917844030) (lf 1941709) (lf 1941709))) (node (node (lf 1140957193) (lf 1116998269764829248) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (lf 2105533)) (node (node (lf 10268893333) (lf 83571339870232) (lf 10268893333) (lf 10268893333)) (node (lf 855786745484361882) (lf 109963645616186) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321693) (lf 828753600833699860) (lf 6510321693) (lf 6510321693)) (lf 3195173)) (node (node (lf 15100780697) (lf 1116978477548355612) (lf 15100780697) (lf 15100780697)) (node (lf 11953832472922519257092) (lf 116561923440716) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 8781442902787499622436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 15100747921) (lf 7822257242551085383708) (lf 15100747921) (lf 15100747921)) (node (lf 13490495683) (lf 128656551526476) (lf 13490495683) (lf 13490495683)) (node (lf 128108608643239) (lf 7305766427282834440228) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 79791760605869320014209030) (lf 702645113813434392) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816082665643) (lf 1053947873035026472) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 8191020976244990836744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61030076833839) (lf 1071961177267748926) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 954875280248963148) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 1053936879261270060) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 8781587002582412951560) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544902529086)) (node (node (lf 101715094462601) (lf 8264979098121896673304) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 112162668904506) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701903) (lf 8560036929110215540756) (lf 69825498701903) (lf 69825498701903)) (lf 3211559))) (node (node (node (lf 1138823) (lf 3342687) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 14228111444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 909828290939273254) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1663115) (lf 10470088732) (lf 1663115) (lf 1663115)) (node (lf 59926672416811) (lf 1053958868151468072) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 8560027915313891016712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 1071971072872398928) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 123153758814219) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1008911876090232886) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 8191020978444014092300) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 12550627475) (lf 900803496814116888) (lf 12550627475) (lf 12550627475)) (node (lf 96114251522628260181950494) (lf 7822320312737077985344) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457348688) (lf 8191246162823429537812) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3260783) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 9150593952646429409308) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729796874311) (lf 16644030584) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 1044926379995103270) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046286980976582794) (lf 8456044555) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 7084387488397454164012) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 7010555456314998652936) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 1044942872669519940) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 7822122132363240767512) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 1008922871206674486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577519767) (lf 8560036924712169029644) (lf 16577519767) (lf 16577519767)) (lf 3260687)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (node (lf 106115691389105) (lf 9150593972437638709312) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 855766398478565398) (lf 15772475619) (lf 15772475619)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 102258474139688) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 6493884492663606050824) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071986469458493610) (lf 7305793455477668479024) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302667) (lf 12482723851) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 7822338316140471222316) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7674701293364533772296) (lf 7449731147) (lf 7449731147)) (lf 140754200477880)) (node (node (lf 10256632912558071889926) (lf 94568200896536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559979) (lf 136347898544182) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792317210304249880) (lf 891789697939456012) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195163)) (node (node (lf 14966579355) (lf 7379472334386467536924) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 8634085142770878251080) (lf 5033730115) (lf 5033730115)) (node (lf 127558517031076) (lf 828753601907441700) (lf 127558517031076) (lf 127558517031076)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 1008911880251736216) (lf 9150422815860589019164) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 117111747322053) (lf 1117004866230616140) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288199) (lf 936838888352776228) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7379382255801213173892) (lf 900803497418096664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 954873077803057192) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 7010438362724686807048) (lf 13893214411) (lf 13893214411)) (node (lf 13503516619794991923246) (lf 107764488273988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 1008922873824018516) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 864793387331960886) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 5682263784414951669772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249018049)) (node (node (lf 12416393353) (lf 837753102030815256) (lf 12416393353) (lf 12416393353)) (node (lf 35738356244535) (lf 9150539925943575281722) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576329145188204574) (lf 882806691967041556) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3326247))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 8265060165114212745244) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 128657893703776) (lf 13490512067) (lf 13490512067)) (node (lf 1908841) (lf 1044936279760633894) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 85770362912779) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 15033172008) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132727140365) (lf 7010510420318724866056) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007667) (lf 1071984267011932264) (lf 1007667) (lf 1007667))) (node (node (lf 12013756563) (lf 15704580202) (lf 12013756563) (lf 12013756563)) (node (lf 450611) (lf 105561572507702) (lf 450611) (lf 450611)) (node (lf 48933972254741) (lf 7305586270103599759372) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 51129237069845) (lf 112160387203096) (lf 51129237069845) (lf 51129237069845)) (node (lf 105565935583406) (lf 900825487046672448) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101321425) (lf 1044916484390453268) (lf 15101321425) (lf 15101321425)) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 128653330300956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 1044912087619141644) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609034) (lf 855785095679164458) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647185) (lf 102258474139659) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 9150422824656682041388) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697860) (lf 792708307113869320) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130791) (lf 8191291226307494019142) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 9150287705672744402968) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417560) (lf 1117009263874179126) (lf 12886417560) (lf 12886417560)) (node (lf 16510402710) (lf 7305703363693911605260) (lf 16510402710) (lf 16510402710)) (lf 3195157)) (node (node (lf 2080595991) (lf 85765531172892) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 128655746220096) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442787) (lf 936831191771381782) (lf 15772442787) (lf 15772442787)) (lf 3309887))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 126450682740776) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 8559919828922833928200) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742797) (lf 891809489148756016) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433735) (lf 918839882200645643) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 918828890439909420) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 7305793433487435923464) (lf 14027448523) (lf 14027448523)) (lf 1007723)) (node (node (lf 711652314142883974) (lf 864774695634255896) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276699) (lf 8265006138411358617658) (lf 105015911276699) (lf 105015911276699)) (node (lf 1818826) (lf 828744804740546580) (lf 1818826) (lf 1818826)) (lf 3326235)) (node (node (lf 10671595673) (lf 837755296490635292) (lf 10671595673) (lf 10671595673)) (node (lf 15235326147) (lf 126457259802696) (lf 15235326147) (lf 15235326147)) (node (lf 57731273482311) (lf 8781397866791225835556) (lf 57731273482311) (lf 57731273482311)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3227993) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 7822284264148849655836) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 9150593983432754987092) (lf 13490495621) (lf 13490495621)) (node (lf 131407143526567) (lf 828759099599880230) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 10200743947) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 1117002666804314152) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772262603) (lf 7305604282303086018568) (lf 15772262603) (lf 15772262603)) (node (lf 131407411994831) (lf 108863999901766) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1450129) (lf 14228217940) (lf 1450129) (lf 1450129)) (node (lf 11215841098488869093392) (lf 1008908577555300406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085524113) (lf 6493920523659648335884) (lf 123709085524113) (lf 123709085524113)) (lf 3195139)) (node (node (lf 10404098780955983101962) (lf 105563317338136) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956063) (lf 1008908579568877626) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 1044936278552674324) (lf 1827023) (lf 1827023)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 3020202019) (lf 8265096193911231774748) (lf 3020202019) (lf 3020202019)) (node (lf 15503777987) (lf 1117015861346893920) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 7305793449980110340134) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 123154362794024) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532859376786292772) (lf 16643981352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947084) (lf 747672310840082440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13651140118577370775602) (lf 936853182003937342) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5704425491) (lf 16644137080) (lf 5704425491) (lf 5704425491)) (node (lf 12550824099) (lf 1053952271081603126) (lf 12550824099) (lf 12550824099)) (node (lf 12544200349672429617172) (lf 7305604284502109274124) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3326217)) (node (node (lf 10478164980977407000588) (lf 8634031073187070640152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015844126878) (lf 918839885556187200) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 7305658333195195957270) (lf 1859683) (lf 1859683)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 95668720124038) (lf 1116978477951549468) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333745221) (lf 101166881923120) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407546245347) (lf 891813893100847152) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647199) (lf 1105974) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 8633941012189639344172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 882806691161735176) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1693419988264484952) (lf 8560289158177139441734) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 954846693886673028) (lf 1008889885857480728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136352328261784) (lf 15033172022) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332377) (lf 909828289194442764) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 6375596055) (lf 918820090991149084) (lf 6375596055) (lf 6375596055)) (node (lf 12953559217) (lf 7822338331533634011208) (lf 12953559217) (lf 12953559217)) (node (lf 15906660549) (lf 7674611231267590848538) (lf 15906660549) (lf 15906660549)) (lf 3440961))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 10920940888539839889416) (lf 954865381221548072) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128107132035209) (lf 6493920521460625080328) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941739) (lf 1044931877553242160) (lf 1941739) (lf 1941739))) (node (node (lf 1695919) (lf 12886007872) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 9150539918246993887276) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 7453376393276635529224) (lf 13893198023) (lf 13893198023)) (lf 893021)) (node (node (lf 48929945346057) (lf 1008889885857595416) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295844221082) (lf 864793391492759610) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14899822746) (lf 828752501322055700) (lf 14899822746) (lf 14899822746)) (lf 3473693)) (node (node (lf 15100797081) (lf 954848888547098652) (lf 15100797081) (lf 15100797081)) (node (lf 1613893) (lf 1117002667207360584) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7305703376888051138596) (lf 57731273252903) (lf 57731273252903)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 1035944470984310868) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 8560081975002093977638) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 864776894657298443) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 13690830888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 828752500516749320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 936859785516154954) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 102263037575222) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 7305577262904345001996) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3318163)) (node (node (lf 102814874558611) (lf 8265042148516679974936) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 1053944575842664506) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 7453367392674450538516) (lf 53332690018385) (lf 53332690018385)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 9150539909450900865052) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 15436071014) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 891803991590617126) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552966797) (lf 1105960) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 900814488306368556) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 828755799051681800) (lf 114912724082829) (lf 114912724082829)) (node (lf 16510632114) (lf 8560181070686570725444) (lf 16510632114) (lf 16510632114))) (node (node (lf 5704491029) (lf 136348502573176) (lf 5704491029) (lf 5704491029)) (node (lf 20669939732) (lf 954875276826345526) (lf 20669939732) (lf 20669939732)) (node (lf 14295793812) (lf 828752500785184780) (lf 14295793812) (lf 14295793812)) (lf 3326221)) (node (node (lf 12684861595) (lf 123155503644696) (lf 12684861595) (lf 12684861595)) (node (lf 21475369008) (lf 116561118134336) (lf 21475369008) (lf 21475369008)) (node (lf 1892579) (lf 855785094336987158) (lf 1892579) (lf 1892579)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1053936877918584872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 127555697860712) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 1044936280431722544) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 864793387331960843) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 7822320301741961707564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 101164197281800) (lf 6376005711) (lf 6376005711)) (lf 141303956300009)) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909034) (lf 126452293746742) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769417) (lf 7453340366678639755276) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 1564831) (lf 10469310492) (lf 1564831) (lf 1564831)) (node (lf 17248559281) (lf 8634031099575349706824) (lf 17248559281) (lf 17248559281)) (node (lf 15637979301) (lf 855768597501820954) (lf 15637979301) (lf 15637979301)) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 1116994970222805032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 7305577260705321746440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941677) (lf 891817192172601406) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 13422878792) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1008900882987483180) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 8560181037701221892104) (lf 16040714439) (lf 16040714439)) (lf 1941693)) (node (node (lf 84122774184073) (lf 7084387477402337886232) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559227) (lf 9150485882748046737466) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 7231871355800711905300) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 12953297041) (lf 85770363125788) (lf 12953297041) (lf 12953297041)) (node (lf 11953868501719538221060) (lf 8634085144969901506636) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214755541699262988326) (lf 855785095276511268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 15101075609) (lf 8264979100320919928860) (lf 15101075609) (lf 15101075609)) (node (lf 117111747289283) (lf 9150639015030982262860) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 8560145024297365651492) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 110511187370117) (lf 83571943735320) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361732267) (lf 12885426216) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 8559955857719852957704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 891820490707484740) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 13691314252) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1044909887320686600) (lf 53331750395977) (lf 53331750395977)) (lf 14093884496544902398014)) (node (node (lf 10268876937) (lf 8486340027006813945880) (lf 10268876937) (lf 10268876937)) (node (lf 12684992669) (lf 918836587021303866) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 8781397857995132813332) (lf 69825498701855) (lf 69825498701855)) (lf 3227943))) (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 109961632350236) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 1117009264277127252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076843046387410583718) (lf 936849888703545382) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 10469212171) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 14227767336) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140421) (lf 8781388844198808289288) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 127555697705048) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 1035933474257109046) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972369429) (lf 8559955859918876213260) (lf 48933972369429) (lf 48933972369429)) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 7822338305145354944536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 8265042170506912530496) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315920) (lf 7674755343157132083220) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 1008892086894460956) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 101164197568520) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 8781695105466144456742) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 11543085067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 7527109346167288709164) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 7231916385199915925512) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800679) (lf 909835982286176326) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321931657349) (lf 8486204919017992585240) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578646) (lf 1035944469373550646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510599366) (lf 828755799320117260) (lf 16510599366) (lf 16510599366)) (lf 3293455)) (node (node (lf 12684861581) (lf 1053925884144992280) (lf 12684861581) (lf 12684861581)) (node (lf 12953575609) (lf 1008911878103760960) (lf 12953575609) (lf 12953575609)) (node (lf 15504007363) (lf 7674737329858134196246) (lf 15504007363) (lf 15504007363)) (lf 3162431))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 105557411676200) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 7010393326728413020168) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062978719843958954) (lf 7674728336952530599984) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433739) (lf 1116994971229945914) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 8265060173910305767468) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 855758701897170952) (lf 6375989319) (lf 6375989319)) (lf 136905708339384)) (node (node (lf 10256632915856673923078) (lf 9150359763266782461976) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105016045559963) (lf 7379562422871689527354) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601361141784) (lf 8191246158425383026700) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3244315)) (node (node (lf 12819095703) (lf 7527046286976412385308) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 123158724870216) (lf 5033746499) (lf 5033746499)) (node (lf 129757540286628) (lf 7305658340891777351716) (lf 129757540286628) (lf 129757540286628)) (lf 3342661)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 1008911880251736208) (lf 837755301054070812) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13758963909) (lf 8486511196778003169364) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288167) (lf 1044925280483475492) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 900799099506311300) (lf 954846692946640920) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649251) (lf 1008916274136809512) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 7305586267904576503816) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503584176538449985582) (lf 1044942878038360132) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187977) (lf 1035944471588290644) (lf 1187977) (lf 1187977)) (node (lf 26941189365801) (lf 900822184887795766) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502292496) (lf 6051198665889813790732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17248821441)) (node (node (lf 828746454143238280) (lf 7822284261949826400280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956091) (lf 954865384040333370) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 891813891221798932) (lf 1843423) (lf 1843423)) (lf 3457321))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 8633995046589074866204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 1053965466563592288) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 1071957877524906022) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 3624206347) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 123153758814248) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 7231871349203642138632) (lf 59928820162573) (lf 59928820162573)) (node (lf 811091) (lf 7674737351848366751806) (lf 811091) (lf 811091))) (node (node (lf 801725406134829203) (lf 15704342539) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 483379) (lf 918844280247222326) (lf 483379) (lf 483379)) (node (lf 12544200349672429731908) (lf 6125012663782550487052) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3227913)) (node (node (lf 1279038238836817932) (lf 9150503878454858579992) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935583390) (lf 7822338327135587500096) (lf 105565935583390) (lf 105565935583390)) (node (lf 17248821471) (lf 7010456384819777716246) (lf 17248821471) (lf 17248821471)) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1053928083168247836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 101165002874900) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609002) (lf 101166478983210) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385035) (lf 105557411676171) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 837764097147093036) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 8560081958509419560968) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040055) (lf 8560226107782356140102) (lf 2040055) (lf 2040055))) (node (node (lf 702645114753925252) (lf 702645113209454616) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16644571321) (lf 116556688949302) (lf 16644571321) (lf 16644571321)) (node (lf 135254830006422) (lf 8560081960708442816524) (lf 135254830006422) (lf 135254830006422)) (lf 3227925)) (node (node (lf 4228112411) (lf 837755296490520604) (lf 4228112411) (lf 4228112411)) (node (lf 17248559295) (lf 136352327729216) (lf 17248559295) (lf 17248559295)) (node (lf 15906709731) (lf 999881586957287446) (lf 15906709731) (lf 15906709731)) (lf 3350935))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 442408) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 5534689829625983565832) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 8560181059691454447664) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695879) (lf 954868683179196480) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 7674728314962298044424) (lf 14027448519) (lf 14027448519)) (lf 1007675)) (node (node (lf 1253401) (lf 900803493190090776) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 8486367067296275890234) (lf 105015911211163) (lf 105015911211163)) (node (lf 1818778) (lf 7010438369321756573716) (lf 1818778) (lf 1818778)) (lf 3375389)) (node (node (lf 12953313437) (lf 864776894657511452) (lf 12953313437) (lf 12953313437)) (node (lf 13624729795) (lf 128656283091016) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 828755800930730020) (lf 61029942616135) (lf 61029942616135)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 1008922873220038740) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 7010555472807673069606) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 1116976279532273688) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 109959619084328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 693629115311538184) (lf 13893198019) (lf 13893198019)) (node (lf 131407411994799) (lf 999907981276201030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1712273) (lf 1117009264881107028) (lf 1712273) (lf 1712273)) (node (lf 11215908654132681342992) (lf 1035930175722176566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322191048) (lf 828743704692031500) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227907)) (node (node (lf 10404224881745549475850) (lf 864774699795087384) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638576148527) (lf 126456320278586) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 1071957876316946452) (lf 1826975) (lf 1826975)) (lf 3260715))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 8486457122796149047324) (lf 3020234789) (lf 3020234789)) (node (lf 15503843527) (lf 128658296356966) (lf 15503843527) (lf 15503843527)) (node (lf 1621353597059530792) (lf 7674728331454972461094) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 95118293049477) (lf 126452897726504) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 1032232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 8560036922513145774088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023651) (lf 7674737355146901635140) (lf 2023651) (lf 2023651))) (node (node (lf 1946361877) (lf 1106046) (lf 1946361877) (lf 1946361877)) (node (lf 12550824083) (lf 13422362678) (lf 12550824083) (lf 12550824083)) (node (lf 1745092) (lf 7453178237092054122508) (lf 1745092) (lf 1745092)) (lf 3178765)) (node (node (lf 1279072873654419468) (lf 116558433779736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 747680007421476886) (lf 7181492323) (lf 7181492323)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 837764092583575592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 104465953677374) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245323) (lf 909828291610361904) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647215) (lf 442379) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 105564659515436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 999913472794493008) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954848892909928580) (lf 1053925882802274328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261784) (lf 1117015860944044086) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426865737) (lf 936849886958714892) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 6375858207) (lf 954848888546983964) (lf 6375858207) (lf 6375858207)) (node (lf 12953526449) (lf 8265060189303468556360) (lf 12953526449) (lf 12953526449)) (node (lf 15235326117) (lf 7305703371390492999706) (lf 15235326117) (lf 15235326117)) (lf 3473729))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 1008908577555300392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1044949476249747652) (lf 828743704423596040) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726093) (lf 1071953475720118320) (lf 15906726093) (lf 15906726093))) (node (node (lf 7600842271574581133446) (lf 12885426187) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 8634085127377715462188) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 7674737322161552801800) (lf 14966972619) (lf 14966972619)) (lf 208915397443676)) (node (node (lf 48929945329673) (lf 1053925882802389016) (lf 48929945329673) (lf 48929945329673)) (node (lf 855787295844155546) (lf 7822320309438543102010) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321749) (lf 7674584206371291693076) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 10537345169) (lf 1008892084880850972) (lf 10537345169) (lf 10537345169)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 792723700276658212) (lf 61029808136231) (lf 61029808136231)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 864776898818342940) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 128657088397396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 855785095410728998) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 918820090991050763) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 1117004865827602472) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7305649318299359805448) (lf 1679437) (lf 1679437)) (node (lf 131407344681134) (lf 1044946176573243466) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1812111379) (lf 15033171979) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 900825483422728246) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 7453151215494289850380) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326211)) (node (node (lf 10537361555) (lf 8633977029991542095896) (lf 10537361555) (lf 10537361555)) (node (lf 69823216672799) (lf 136351925076026) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332555800657) (lf 7674728321559367811092) (lf 53332555800657) (lf 53332555800657)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 954848891365916700) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 136355146301546) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 8560181054193896308774) (lf 15638257865) (lf 15638257865))) (node (node (lf 6346382602072256233604) (lf 327691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 1008900880973873196) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 7305676339897124077576) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 936856480538820676) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 6346382606463792283672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328146415636) (lf 1008918473160097846) (lf 169328146415636) (lf 169328146415636)) (node (lf 16577716423) (lf 6494001588452941152268) (lf 16577716423) (lf 16577716423)) (lf 3162383)) (node (node (lf 86322065875085) (lf 9150593950447406153752) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 9150539929242110165056) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925347) (lf 936849887629803542) (lf 1925347) (lf 1925347)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 11543085096) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 114357464399952) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 1071957878195994672) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 918836587893719098) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 8265042159511796252716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 1044936277747367944) (lf 7449747535) (lf 7449747535)) (lf 136905775456441)) (node (node (lf 30238650327059) (lf 7822194189957278826520) (lf 30238650327059) (lf 30238650327059)) (node (lf 11585104751532957909018) (lf 15704342582) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287234073) (lf 855760900920426508) (lf 53332287234073) (lf 53332287234073)) (lf 3326231)) (node (node (lf 1826975) (lf 1116978477548240924) (lf 1826975) (lf 1826975)) (node (lf 9445602264933595545776) (lf 116561655005256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906414757) (lf 891797394520850458) (lf 15906414757) (lf 15906414757)) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 102263037575208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 7453151213295266594824) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906480301) (lf 936853188446388286) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 13422911560) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8781541966586139164680) (lf 16040845519) (lf 16040845519)) (lf 17181802684)) (node (node (lf 101715094462613) (lf 7379535382582227583000) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685107373) (lf 900822188511789114) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 7305658332095684329492) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 15100780689) (lf 7084387479601361141788) (lf 15100780689) (lf 15100780689)) (node (lf 11953868503918561476612) (lf 123158993305676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118569510) (lf 936849888569327652) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p37070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208c3c5824d0026001c7de4fe780ce1ccc3ae8fe69fc73f8c12847cb908e1f2a828c0df01e20c9a827c7590ecd3f1600c80d91f8a1c523ccc8230f31413607a851e8fc7214c3f1504b843e0b6a3f9c7cf0fe541261e28326a08f070c7ad4fdd9fba0362822c05b0582410e10f82408e831d0406c4fc786b603647e38192a083019c07d80ab00fe40fe804873a84fb0d6c13e4fa580e63e9281ec09b04f940ee139878f10b940e618883bca06f04541eb902ea06b0e3c1dc47bd90d61ef23cbc8470f2d40b6085902ca0670454193503190121f3c39e502f85f20c9a7fec09f02160b247fe49b590b21f5238ec71d101125264a48137027628e24a4c9b5027a2522816c2c90649095617c8254a0571b5c814c6f710ae21ac43450278f5a1e3e426878ea04b076c0b64fa585f23e92811c5210b45408636086d6a03f3dac12f833a9f131b1436b834504ce0ee23ddcf890f75216642d8858a03b1d1c06c480b90d6202a80dc32f06793e367c687baa0330cbc19d501786660e6c1af4fa982123ea280ac4f30d3d21d643b88751f251d363a688650e59404e08781810115404627980f6a01f078c1da4783820e1e0a806c07103ce05b2803c32f200d1e464318790a0170edc18c478790a61e1a804c8530e5d400603582652001058e03481629fbf01a47ef500786763df41af500590ee1eea801c33b0f433e4436b47938f261e8418a4f4980a63d22800c03f00f91ce643287389def3eb418a484f8d6a1bdc77b884e8e0f3e743834fff9f3a3e4a394c72910ea3e027fec05b017d3fbe04d806b04363fbc13f87851ff721943c94fe39fc61e1a7fcc06b1fdd3f7639f88630e6d1e0e04f8051017d1c86028805303911c7606c87210e911c4e3c1878b0e261c7439587f11fb93fde3a180d88e33036439f87430e261c6439587ed1fbb3f740404ff587c6036421287431fe7214c3f64ff18f16208c3f84fef8436093a7f6c1c304113fae1f3842a9fd32acc13d8a7a9fcf01f400281609e4b015479247a190ca1e827f2c0a509da03da7f0cfe101b11d6642987589fc7214c3a14fe18e8a3d140b04fdf81b21d0c38c875902d10c5e06c8747062e1e9638e87a49fbb00242124fdb843a016c1204fa9813e070c7d4475590c61d527e1c0691f853f660b7808a9faf01f47d5c0d91f561caa7eac07304a93f4e42387689fa30c041da4fb99f721e0a7e7c8630f053f36037808a8ecb21943b24fcb90c61fa27e4c0d90e861c643f684229f8f1d947e2c8650e813f0e0908fc181b21d0c38c875902c53efe091816c8eb71d6c42387889f7b058403e8fbb8eaa3ee6431872a9f6f21943a64fb58e3a1e2a7d9c879107721ac41d4fb18f16036438e87469f5f086c1264fad81b21e7c7d5c8630e7d3ea602c80be9f4f01cc1828fa5843a0952048c06f01213e8e36087051dd21b527d0c023006e0902783c0571e0d3e7e3828f9d90ea1ca4433c8670ded3e6e20985369dd710842a643af8d823baa1d6c3af01e20eb23dcc40d0a6d1c9e39387b89efb3df43dd4f99844e08a435e4f978c821b8a7cac57b0b453e4e3608f809ef33de43dd4f9190ae1ea643587a88e47216439187d50771209e37b85a5104e21a27c7c22300713e3639487d09f171b243834f898e521f441dd4f8787760d1c7c2c7d10f6721dc3d9482790d6209a7c1c1490a713e0637587068f571eac1dd87230fa93dfe43a8f7d90ee1e9a7bdc33d1e7b1bdc79e87aa901b0cb412483448ec3216c40647258e4a1d827bcc87710a93dde39187b7068d3dd61ba8377066a0a627b9c7731ee3216c3d54f6f86020a5a7b6c2ff053120a633b84950999148642c885b1051145e28b80e30a413dae364839306893da600f8035083d3d9e110821f06f13d961ba83790146087c18082989ec7087c15f82969ec315040974f5f80de04440454f5d824e053a7adc17b0246053a7accb970c6229ea7abcf571a02111467c46e98e161ba27abcf4d1a06112467b4f55862a1e0c431879e9ea70dfc1bc46e78d9e1b9a3e3c8630f8d3d461c186fe9e9f038c079820a9e9b116c2218cfc9e9701d436884389e9301bc08781870119000600480050002136c221842302c63d1e3f78f45908e1d6a7a1c4391e83180c30686bc9e7f03a407780389e7b216c43642238442088c35e4f3b8da2152403a84f508713ce636786e29e6f043c0ed818104113cd627f80f69e671adc2a54f318e1a1ba2797c6cd0dcd3cb608781db0302082a795c10f00de06340454f298312056240dc86310353c9e0bd812302a1084e06e80eb041d083610980df04192b6656c837f16e53c960378475011d3c8e2d68f2189e2147a78fc3271e3b03c41074f1b80de04440474f1980de11cc0474f17822a0f5c1934f158a161fa443188029e270bf43504f118b621bfa787c1df0412082c786c70f0dfd3c2e2a585490da23c26277807508c60fa421c4f0189de3c02783c06f022611c40474f0580de13bc23584389e0701bc089847101193c06235851e9dff1bdc1dc886910d61f4a77ec6c50ac21b6277dc3870dfd3be61c286fe9def21dc4334ef5844a0a5a779c2b51de31bdc3ce884d10dd3bbe33f86fe9ddb187412e4eeb8dae1c14774c8551dcf21dc43a4ee58c6a157436d4ee38d8a1b62770c6a906753b7e3378ab29dbb1bbc199838d06b9097611282ff04b9) (ReplayFast.packedGroup 6 0x441641687490e561fcc882510788ba0212882c0810012108a881c2e50be23d541275101849e1e343f98426a0cf20b483350ff86121a8287ec52d027d43ee7b38240a09f058c8278194a1f3086c3c890f785060d641d550f5a0da0212879d009010143c627e90ef87d210e2841c10108ba420a876c0551f9943ae1f18424a1d3132406150e78cf20b5a872c12302d9438e0e6812102c5438618482d989fa03da16ac2d90dfa0b5286fc46b213d437602d810905a2071c05f50db8cee1bfa86cc359076e0eaa86bc10d098e030a86ac67905b5434e3ac8162a1a30f1c1a650cf8f3e0c523c9c2e304321e4c13f50cd8dee432e3ed83baa1930fb435e509983a220b284bc6e1069d420e26f850ca0ef0c241d9506d8e561d540b1505b868a415e3d987a6a083043c812c18700a63f3280bc46d213d401e3c48f4502d13ffe28f90b30a353c3602c81c31e193fbe3ac81689fd73fc42124fe3824205a27eec0971fb9214603588509f6301ac7f147078dd61c1a7a1c0751e853e8e04e90568e2701b43894f3b9e76152a13ec09b04f93e2e08190769eaf027482d4f4d813a420a2c6c4eb0b193ca62718fea9e3f1bac7ff4877812e41021d7c6eb075d21ce3168f5690e3045478f486f80ea4262435c075212d21a604b906c90cb0bac7f748638dde401a42dc6ef202d214e3758fa2909b1bac7c5484b88ba3d32424c05f1e510206033808080fb019c03e408380ce020a03fc06700fd021603380848ca71bb432946518dda1942327c6ed0c9d1936376864c832702640c9424d80d60932057c097015d02c604b80b084ff026c13f4195813206520ccc0990331109e0368426884b01b421240ab812e02aa243c09d090d108e0368422885701b4215442980da10a2129c06b04a5093e035824e84a301ac128416980d205a20b2c06902c9059e034816682c301a40b04485813a1212244c09d091102b604b80ac8507026c141448b813a122a381c6eb0e050d76377835c86c71bbc1b143618dde0d821afc6ef06bd1c1637587048e131bac384428181360a020cbc099032d022e038808a908f060c812483390b620ca3dbc85b0f6d210643588688ee321ac3b8471790a61c5a40ac85310291df6429877c8e9f214c3a7482d90c63ec23fac86310811f7643187f48fb71f743ed47c58fba1f123d8c7dd0f611de63ee8778905720b4415480f905a203a400c82d10011dde4168776907b213441e4835909a20d23ffc84d0ffd20c643b88308f9f1f3c42548398f9e20e2412c7cf104920663e7881890131f3c40447e78f9e1f9a411c823109120de41188368f03208c3c04821908e208240bc847102d1c5643287148fc321943f0477b90ca1dea37bc8730ded21b643886f690d321a437b483f90de1bda38fc86d0ded19ce41f867280331c7c00c471b8e36006238bc71700311c5638a8018a18f0d6c0e782ed07413ebe0358faea18b041c0288fcc84ab01cc12a501380de404a861c6cf0dc93db60518f6c9edf028c7b74f5d80be3d727b1c0a31ec53c060898f00a183045c79140c7813e031a061c09f01853bb60398eec893b029424e425980e6096212bc07304ad096e039825a853b028c14e429781460a5a14cc0a305313bd60518ef48537028c14d443980ea10e20b6c07102d90236037808c812701bc04940c1813e030205fc09f017d031604f80c4811f01bc04741a78142069a78dc0551e353c960898f2484bb01cc12e50bf8612404285ec07100a2404a85dc07103b6060c0b64fbf83b601c40bd8fbea173172c01c50b78e221bfa397c72f10a61e8c18c50b58f5a1e76426879ca003040480050b389923c42858c67b0dfd3c36084809f018202fc1048f0d0cfe0e0c16b50af841642ac1044f518e1e3d42786c109013e030405f820b041219fc1688f0ca12b01c40ed9094a15b19fc16b508d80e2076c0c0908ca1571c3c1c18eee9fb30a7c7d4479780a2041c0378fd88ed302640cc82830f2e1da2854c1170a351f3641187cc8ffb1f3c3fe4f5f80aa3d7a045c05301151d8e4318762a04b01cc81250a7843a42961838fd4a1470be419250a183b603da3a2c4330a99036606c8745108e20842c44f0380ae3c0a84fc06f00aa023a84ec74501b1426e02a8f2aa13311b40475097823213bc07b5095830205b2849c119212313c407b4fdd9fba02ba847c9ed072627fa846c16d003e404a045c17d0115422e17e83268ea3211c3a847e98fd2218c3ef83faa1133f2c3955087893e146a842c6c10f41420e1f3905a9fc73f8c06c4faf85d63eba840c1190fd941fe3f587f790ca1fda3f6c0a305ee03da39fc06701b21cfc431872b0102001c428474381b21cfc3a1886310a61cac3f6807f0012108a83ec10b20f141ee4018510a0f301cc17c80f6a0ef114c285507581c603d41925073821203da838c11501ed1e2e1a1878aa0df0d0c7ef506d807a02ba3a3c0d90e8e208c4248690a0d7038c19350578202138482b506989b2019c1f384470849418e83180d8a0cf200c286506586061a7a831c743201202023a4c74901b11636380858ca0c31c041d2505f81be41760788324a0b7192c2455059a012201a82bc271089a1c6603387189f631cfc06c48519f62093a35ac86b10a21ad282ac38f14c9414e0338261008201f27f3d0090f453ef6033804308b201fa3c5c0671fce)) (q (ReplayFast.packedGroup 6 0x388a95cce131c4a192c71752b78e1a3ce295ac5bd0866189a7dccfb901014ace2c185a4a56315742bd9190a55f18fc2f052698aee0ccc1cd92689a8f0aac6a352ad814a02842b852aba436168a954c0a501463fb2953c8570f52406a952c33d25471ec443086d8a54319f437f529f865a04dc19e529d865a0cf23a2c6d10e891d1e2728746a537208c80e529987360eba94bcf3d203144a68948664a52b215c949c7a9203146ce2bb855310da1c7c40791b2a523053c29c528fa51e05d41a18d82a51f31e40ba8d98a51b14c4945c33d10231ec44085289803a00bc12046018c021af2943c34b2185468616d80e701b60c9a327d1a10c9d4a1693e86d6a5071bbc42052698dde49a2940cd990356357a93fc7bd0f693dde7bb887aa4fb1c9c430527b8a3e134293cc32f1ef549de05280a10ae549d601e807f207e21a27c3c6c506660e347c351bba3761c7a939d1e10a5d49c6367870d0dc949be17c9262a4db0174061526b8f5221041588340a4d319bc13d8867200a0d72933c22b045a1af2932c09b05c64072931c21d04ad47a68f483870181498627083e7085641fc245525f823214728a7c3e9229d497608a83d70641496e27283e70bee10aa92cc5f70851495e04e84e3105949561388e2ca4a70bc40eb8ff6a4a305d40b3524f8b3a162a926c1e306de069a925c6c70e09492608a924783ba03da922c3d70645490e08a924183be03da91fce8d08a63a8291ec2f7064948ee277851aa4730bdc15c9237843e0a5a91ac10f21d921d643a8854a45701c491552338946128468d5231a0523b8a8bcd179084548be69181751a1548b60b881771b7500663fe8018a45701d42a45229822e04246905181a30210a2913c64b0f25489602f8154a447187412b522181c2084290fd0590a19487681f80aaa43720ac436513d81f600f489a85ad0a3206a489e50fd809a43f290cc64b0d1d485e051830101ed485633b8662a427115c29685648e9b115c296874d00fd484608e81211a191d363a6813e8993132428e520f83ba0eca869c1dd01c20eca7e0c0691f81064e08e81ab039a434c3b38192a41b018c01c520b84320a9c81e520981c6038434f5207863e0e0c33f80b505b548161718219054209fa901c4e90bde10928f5c4f523d548060f1836f236d47fe1b78f6ea3fb193c8fdc38b04f20dca194c10b01850c8e19480e1064547e67b887d4a3ef092470f487d8b4620ac43e51f58e1a1bfa0acc125034d054e0ac801f02a547ce3218f38a3e30c041d951ef86063d8a8f6c10d0a3947ae1f78438a3d3043406151e780ba13048f2c3eb083d478e19687b106754786407886ca03f0cb41c9901f0771477e1c78360a3bb06840e451d58d8216fc24a856d23aa19828edc4170a754766209853ca3af1c3c2d951d58d02160c38151d3865a0e4c1a34651907e20f432851d18b1e05ac79951cf882e179a8e6c49522d5472e2c7856e8f7f1efc7b8901aa3930a347a951c78b0615ba8e2c5bf0cc1470e24a856ca3831ddc43651bf8a421b628dec5c3007146ee3b08530a3731b0436c51b786020ec28dac8570db146ce42c85310d4e1b628d8c14d0a7546be2e185c10071463e2bd918ea35b154c29783f509aa14042d451ab834215ba8d4c37f0dfd469e4da83baa34b07fc0f880f6a34704f40da51a1907a20fa8cfc28d0cc5467637b86a50db1466e433832f200a0d8a8ccd0290da9465e1468372a32b0cbc1b15193843e0a628c8d0290db1463e04c80970365403e180836f201d463603587f11fe63ed47fb800f049d462e04e84e5105941ce04f9072a313007c120518780ba030289ac1172269461639c87eaa30710948c0d089010145fe0ef811721213ca60348f291e8e05a28bec043020209c422c8080a2f717143305179a11201fa8bbc051018145d60949094a2e716542b6517183c204a40d3516f8cfe134a374cf310dd2083a8b6c1111e33015c78c416183a60d0c0b0516b8b1e15b28b4c12503b206e40d3511581fe012425580ae9fdb19d488a479385421e4a167c115059e3fb28b3c119064942e62e690b8a2cb184c30c86bc859f3ea4167915aa2c70bec1d9516183b605b28afc3f10d793f1e04d82ed1f8d3ee67dc824ea2bb0bec1e29150a2b345648adc3dd07aa1bfa8acc1c71e220c9c19480f5017a14728abc4ef087143a616790e8a2ab0bec08a83cb0641454e10b90531f7209328a8c119064d453e2328438a29b01c40f380f6a29716b410843d187a21bfa8a4c03d08a612ac8a3c07f228b40fc056417f824605fc0a741e983d205b28a1c6770ccd45062df85e0a27f079c17d83c5075543de175821b013601ac80e879921ed428603890a0a27b127c056513b879644e617d9032a26f0bbc7fb51358b5a083a899c2cd059e1bfa898c1eb075544be1ad82ed0ec61e44897801305050f361e686fea25f0d6c0e78192a25b0f1417d832687530ea407b512b85f607ac8494f3583d63cd2894c6a10d3e449e2e28666a24b0f8c211512380c6107a85fc1e700e242fa890c57d0ded447e27f90fea23b005c211511b85ca17c43464f3586123cd288cc7630329445e2e986bca22b16fc3335113865e0d72888c4ab0159443e395875521c5443619d87a90fa60ee2885cf450e353ffe277851885a704247ff42d185a60b4437f43c987921bfa884c3e9083d) (q (ReplayFast.packedGroup 6 0x4cb6225843f19a916ae2d58ff98b0648aa76bc6d71f220cf2769c10104ca0b944168fc10e56001403e4ec380ea4db475ecebd0896111c7504ebd9d2a38ee22e8e92920f01d4037888710e6241c2218d02925724ac75c84611d7924ae22b84591da5221e2258886920f01d403788731a0d221e223844d1db116ae99688870896111c49589070b564dac9b78ea09c13086c42845ab8b563824225844108761bfc6d685ad1d853826225844d0882111c76c93711d7d221e4958907265a16ac03a80711c7631f46bb8ed708ae117475b8e931b8e17740ba8e090312221a76bc07518fa3a54765845326e63ae271dc92b120e4cb42d68e3a9d9b0bac7fc4de781de037428d4dad81de03746d64d439d76040403a80731bce350c02082ab10d240fc03e4ebb861a09949984e9784f23b7271dc5ab087603bc06e80751da23a5c22b845d1d763b349b78e3a8b5716ac223844b0b5e16c476b45ab80ea4de474a8e9708ba16ac74953798e161c3c1a7537783a61e2a996c907125601d4037936b10e64db49bb8cf91aee33dc67e844f19da177464f93730e1e4b4c9968cc8a6ef4db403a806f10e648ac9bc8d011a0e10f49bb8cf0a6f34db403a806f10e648ac221843f1a0633bc9bbc5af26e54dd643a9020a6e74dbc9b8c5d90dfd4dbe0c48027003607140a7536d80ea01bc66b8cdd0886336a9b5c90726d316b491553578f0e093a996c25f11794a8e12f92fe9d9f1e8494e4e3b8dfe36b6262851a9b574a8c80d4da98056006c33d841e916b22d47064907920e24726d2c6a90679368e42b87a9253935de03a80731c7a4cb471d4c859c1611747044c7d98fa117422f8ed298fb3b2c2308ece925724ac03a806f18fa32146d0845d1b45321603a892b1b4a16b46ef492b925611342258dad1256241c21d8c85260e11042238d9f1b5217746bb4da980e6360445ac26111693216495844b088e36ac2d68da8925701bc642935708764c1c495535780de16b4495cc8308863202483c59926ae241c21d80ef01ba01d4037892b0a3e33da9b3c7ad0f1e09d2495d357087603bc06e851f12554d7e2de85e2a62f1adc2a64cb7a62e32da495c907264603bc076807300de32cc680855d26be24ac2fb86a11a094d8632285bd0bcd4d7607680dd0cfa0c929abd3570c5a241c9ae844b26c24d9636d885f1056169a9b1c2f10f153b6e76d824ea6c34d74225844126ae241c21d932301de0374039851f1c823afc2ee8e0d04c2230a9aed32326ba1574498535d920e10ec9ae535f8da24c9a9aec0ef01ba01d49af5357920e10ec07780dd00ea4d5c9ae846126bf147c765535d887603bc06e80750a3e3b3a9abc44b089a241c21d80ef01ba147c76c46298f520d02312c6290d6e18929a9c44b1d314d0e2208e8a9bbf10ec983490780ea01bc9a1890719ae117474a49078a0e377c0b780eb01ba4c8410883db0dfe19ec4834ddfa6a64d0c283850926ae377c229845d00ea3ae26efc45f08ba01d476985dd00ea01cc038801b1b9238f46d18e0b007e047410b826120a61cac39687550e721dec0b1816104760734758829f1bbe0f1c97082131aca06a4056535b8d821c0a443c261110d4d6624a8660a6af06244495353a6464d4c2ae85510abe245c44b9355831214e29a9d34300de01d467c53518cfe02f426a5343a646110c22289310db6217c4159351268624429a8c507120e110c21e844700de105c678534f871e3e4a9a6c3e709094d2e0e68fc2a693217c4159342a68f215c3d4833aa54f4a9c36d5345a66e335a9a1c5770b454d0600b8007230524b633b892ca67f010c03f933d87f64cee3f0872c9b37111c2298d9aa67331f421e8c7aa66f111c2298e86a66b1cac7e58422a30b46140565333a0a61cac125882ca21b0cb4886533180ea01cc0378cb1265f379c1358e18a65b01d4039806f08861174658532b84be098466653299fce0c5276dc0eb00ea01c46e68ecb068617dc75a90771db53226644817318e94c9e03a80710a9922de2fb825f116d4c963f083f8a64701d403886cf0a99401e8038252a64303ac06e931f84220e14105531d8726213498dc3b926331f6c43f531784be333a969c0ed01ba0c9a442d2d31109362e6c58c7504d235e298ac81120354c4e13282611be54c4600b842aa61f0994443530d8cfa17a2985c07500e64c262de8626a60f03bc06e851ea60b3f34981c0211fa94c0639887ef088e108c004807ea5ff0b9442847138e26093a97ec37f06e94bee1f1843f08454be610b92f785e6093a97ac53702a94bce28590f3a1e6201a978c051020e0232977c7e30ff14bb627e8438a5d7184493152e9823e06ac0ca52e79f323f52972c3810dfd41860eb82f520c13f8e0e68fe2a5c701a40ea901ca5c304240dd80bea5bf0bac12952dd83a605a296dc48d22e54b66083808e8f3709fc3cd87cf0d194a6e94d868ca5af107402f85e6a5ab469c36d4885910a04f444752d3826e04ec45052d180e6095c01780f6a59f0df437f52cd80a60242946c6a70d524a32965c1dd242d4b2636086d4a3df16fc7f691ef0cc14b1e24a84d2a55f16f495751e58bc6178403191e48fff16fc1438662896f19c4054883f0ffe12da962c6f9091e1342961c3870cfe02f416d52c1880a105401c52bf87260eea95ec05d018d449e05280a3224d4aee6558e210882) (ReplayFast.packedGroup 6 0x241e02e80be9187113c255804901fe136c1f192fb0fd63fcc3f0880707f2155428548b7813204840e68fc4916b0f8c26d91150e76225e7f984228b57015c239808c85a7082c7a8820880cb17dc97b402b80e210ec2d5802b00ca0b4c22584471b9a4c1c0388065005616ac169844b088e37347fc85ad1b9d0b4e038806f0262324c22182d319211df639d877d047522160dd80c08ef71c0c77486d88e3b085c9514369826214e20c9d21b0b5103be1b28f6280cb16ac015807300ca112c220844702e203bc0c989071c823afc1b4820725a639c4080900104ca0b943958fcf0bba38348a982171db50da60158065088e112c0c985ab06d21c749ae8e708e3b01cc7208171261d064e9b480ef9ff200ac07792e100ca112c2d58171088e04741b480732646169c41787db1bbe39040c988fb26ba39c4800872b0eaa05841dd419380e639041eb8e7104ca230a077c43b01de037428f8065005611342238441089601d403889071d7e15242c1936500e639042ee88b480cb16ac0988065032600ac032843f088601bc38e8cef120e16ac0b983690ef62214039806f196603bc07685dd194218f478b86a1199622dc68248858262225c0fd85391152220e09e89168ef701942d581310aae4df238ec5ab00ca04c4169d369032714e4991890d0aa2155c490406581d601bc2d58369023a064c0158cbf1a02136c1698ce700ca03b41d942d380de01cc1698cb480cb01cc0378cb500ca0f5c1e38ccd19ce0b94082834303a6220c7f0419380de00ac2d5843b01d603740b7819319e210f4680871d26d2084238ec131260e14f4442419380de05bc0398cb506d203ac06e819304220f1c67382d3868623520c9c43b0b5604c41b4819307b60f4c3bd86fe832710ec015806f0b5604c40b782d31a0203ac06e82090e3a064c3bdc5391b51064e0c986fe8e3b06a426d806f023a03b407580650052071c0de8387070231ac64b829701fe07346608fc70756339a1b4ccbf1d850d9e08e8162816307540b1402b816201d4015843b1d7a0b4e9b49306805702c42d58131087601d4038802b00364d7464a871d245a39b422e84611cd639bc696807505a6353407d80731c32127c1b3872d20a617746fa436781f601d40388db900e6386401f80270e7202b405785dd035206ac1b38df51bae0a9c1b48e4b22a649341a18e608e3b10ec64a85ab016200fc03a80dd003633ec0b8811d197624ac1698d7704ca40043968fb70ef6177464282170e3a132c11d829f017e071c37f8c8f87b6425a38ec0dd0056006c060841f03521c72495c075087603bc06e801b191e31f4495851923d23c4265dccfb023a05c40808131087603bc07580dd00ea01cc0328cf518fa350c6b18cbb08c238fc76482e520021cac39687550e72058475983c7227a33fc76a4cbb82e2040407780eb01ba01d403980651c7a32ec76382e520020f1c395872d0e7244f467f8ed09ac700ac00d8d61897234b26a1cd6908c2359267accfb02e24d7401f843b00ea33d46bb826520021cb43bd85dd190a350c6b1845d1ac9350e10b82ab047533d6098802b003633d4696c539083d33d667a85dd06cd33d625c849f02e2040401f807d0e561cb43aa87390bba350c1728cf5218234b267ac075005202b405781ab26e60a7c1518cf51ba247fc6f84d2d80ea01946b38d6119ff075492b4cfb820200fc03a843b00e601c46da8dc904ca11740bb84611b8e01f46e5872d0e720b4c6968de7093e02bc15585dd1b610b4e07780dd00360b4c26391e899eb01d40388db11c0a04740b04c95816201d464a8cbfa6d2377a442c2070402221265dc10100ea01cc0388dc91c7a3ac413282e526ed24ae21d807518fa36b44954c95992a117422b8eb6992b3ae42298eca991f31f4263892a98d3071c37f471d8a4a04fa1b4c075004e0b9417882eb1cc2493472543679d7601d499882cf84c237d2058c07500de16ac66b80b119f10b0e04d821b0e2902c6037807500e2323c21d817326fe14942968ced0e3a36a405886ff07b6084c0c9c5af245502c6037807500e2323c08e8073196203bc07680eb004e0f4c1b381630eae1d747fd87cd1f6a02c464a81a7059e0d641b48ce3197e0bc41a183a504360a0c12986830c8e17ac3518cfe816301bc03a8071191e04740b187570e7200ac00d841f093e01cc65880dd013202c463491e7098e02fc67a8cf705860b3426c8cc9197604147e140b1808a064c0d580b106b20a7c1c4471d88764dfc292802b003601d4037852d19da107c24f8da90aae15440388c8f02e6047409880ed03521c74634804519f632540e481cd070e058c3ab8739015a03f492e4cfb837a1bfc7fc807500de33ec2d792e1a646248238ec43b0056006c20f8da900e601d40378cb100e2323c8f384c7017a33d467b809d09b21c7466482e5020a3f040e692e119294dfe09885391221497692e8cc8a6fb01d403885390a92163c991890d921a157448b537b808a06ac09f4f0d8e9e1d9a167c0eb004e0b3a1b3c06f00ea01c464780eb004e074c0e68ce3192a0b3e0de8367034d0b161678fa9058a3c329bcc07500e61b443134cbb85ca0bac65d454f8da2153a9b9c2ab015d4dc62de85e0a6df1624412875ea6bb4d7438ed2d307a30f641e8450f8e3a143a9b6c27b1db94dae3d88340a65b4cb466b84571d0d)))) (q (q (ReplayFast.packedGroup 6 0x13dca26c5372897105ca24c3eb0939511e36092a4a88b0cd42e186bca88731043378b08934b3e0c4d254218f72147a574d4210cda19bc57454418a0e2fba8fec5b70d0647f49254c07987e19bc5834b03960619b43378aea96072c0c3388c06a87f19bc560543d86560ceaa1dc6991d494c6e98d8704a87308dc19d53e98bc24fa42f454378cde2be2a1ac0f103d63dd29bdc67b26f550ce33d92e4a8634e3c1c9931aa80b09e4a02542f827a5042a16c23727c150ae42094298fa60ef2a13d417036d509631685e4997700e419a8cbaa8470aac1a05421980a19c4580521ba4361a9435692a4a83f105c29b541d80b202faa0dc6290db550660a4853ca82f1dcc3bc8f710dee5056356833ca82715e48c854118af606c2a07c137279d503636483930e0d502e1bc837506020a62a04c32d2549501e28385a0a80b0e2c1bb54038d760dca811d0230db1500657e8237155d486e8c8871f0d52486a9ffc36925394ff61dd931910994fee9fc8bb10b02285a9fcc5790af6284a9fbc58113b128ce5198c010b02291a519c5790af628ca391c7230dad4fd61c9910c9f6719347d991b4a36704f48d953f38f623b829f8c6c3232146d634186c70e051ad619686b523694fbe09d9376a7db09e416e53eb821202fa77ac1111de94a2e9458534a37b17a42f1841b23794fa635d8f64a7cf1f6c81c5347a68e3b8a9f2c6d10866151a063c05b018d4f8e2a99190a7c30cb419d536ba6d61bda326c5b70d061932778d1e30ded0ade77882b6a7bf154c9eec13d26ed4f6e5168bf7145615e451a4bf78af616045fb4a2d8afa15dc2bf8a2ca7b3016c06053c9865a4f229ebc39321994f5618682d6a7a7154c9bb53d189da16ca9bbd28d26ed4f3e1c99368a79b1acc29953cb9f221b529e4c23106754f1e0d2856ea78b13b424e53c38f5e1ec440786f70d5614ca874d0e90a654f068f08534a77f0fbc27a849ca77b1a0c92553bb88ee015c23f53b983b207741bb5347865a4d1a9dbc5bd276b1b4435e53b3897214da9d8cfbf0a914ebe276851ea75b18a436c51b186564dc220cc41923614eae1c191f4a7530e349294901805624029d3c39324a54e969b085e8a7470bdc14e43b183c60ec29d0c113011d4e7e098901aa73b00d40118154a35b154c8d686daa7370cb419f5399881e4d429cbc13b06794e5638586fea7270c341de53918a024d429c7c6c907261c129c6c1ed01ed46b642b885f101620ac8d6525d8e1e49729c5c6d10a8d4e26368862aa6bb1bb42db86c30d6a4d729c3cf7d22254e163779278a7070e3c8108f7922254216842901a845b08b410f85e2a45b48b443d53818aa6155c5f2537f8aa6155c5f3537d9efe1c129bdc40f255d4dde36c910390ae1ea44059102a6e7045c28f5371a68e1b6a9b4c7ab25394d9637591d4a6bb215c36b4da590821c7c42b8f711b4a1b5a987c63d0b7a4c3a9a0c63d26e14cc68f08532a65f1b3c2a3530f8d9a1882983ca4d027a307a982c68317d94c063418c28a5ef1a0c60d494f827a04ec4a746298c52215a439c039066e1af2425c87310954bce94e91f90779419e0829066a5c348fc66e52df8aa614d296cc02901da0a72964c31f05bd4a8e8ca8f7d203121d643a86d8a50316dc3418652a4bb144c2d95259881e179a6d1cda31dc5494e8d38ee2a49f106c924c23f0bcd48b642c9020a43b294409e8c22a4373dc419e51ef83b203da8f4c41b09a947564208857204119463768650a38b0e3c431519b8dd6210442b92c8a2f31b3c35e517785ee0c9a8a9c6d10c8945267b98340a27b089417f829ca26b04940ab511183b2083a881c53121d31acc19e50a38dde466a84bc6eb0d824642814d0290db5414e08192f2896f160425b500d8ac24b52800c67723a93f1e08193009f8b041418c4fc380d6494a7b6c4dd249d3ca60ea8f289ec7099c8814dad822a36b248bc679122d3d5e08f937a9e9b011c9b942c380d60b0a77ac2f926093ba637e91ee9db707440cc44c9821a132276ac4e924b13b4607f91109d93046491d4ec785f64922761c0ff229109f6176827c9d7b13947ab4ebb89c23d322c6c1d70b1921de01e88769d67089c12c4c9589b23252735c2fd1e2d1ffe33c87fe9cc304448514e4b860e488a702c393109937d60f590769be3077c89a4de7821a43a26efc11110dd21a607d88689bbb19d48e240ef860203ba6ebc70b2185374602892d89b9f0d2c9384dcd85fe3bd245fc675117d372e0108023053203d424e4dc98bee1c4a6e3c0990136465245fc92f0cfa1bb433588c7107e025c04d879d056e08dc45f4db98c7a1b8a6dac21d1fa936c617c825a8e871d0c001801122f136b61eb820e9b53087412c4d778b7e19d42f14d6986761acc2974d6782021c4a6b2c3e3084d358e08680c49a9b13e4181865d0d391c4e9a087129a87086c96f4d0580be055a4a1d2811bb9221e4a289430aae2532439c88710e533fe088832698fb0de415c8f649097221c681884b1a0d221e4438c7c925700f44954cfb8eb6059a67ac21705e2093265fc10722ed05660f2815899771af48648c978b9200e264ac3e509421212649c3b507660df41bc4c918c124bb2642c11308ea0232635c2251ed924ae07d921d00f90b3e9978265059d2486094900c8d371b4431046998d3203d434d4917851a0b5a486c2f904ad) (ReplayFast.packedGroup 6 0x4d0433c8387216d1b762df86790cce13e4350823f047a53142df86790cce02941c380ed09361bfc01c87110c861b7464894cd8d7a04ac2a654c58cf25314a6354c983fe0c9aa63c38705ba0b5c059908aa98b530433c85bf0cce13e4052823d047e531c2f083eb298a1a5c36894c8a997099c1388caaa9934c2c8d254c7893613e405285bf298a1a5c30386bd0672009c8d254c589f2029435080ed0072530e0cf91caa9830e1c2df8679051a198ca6081a10ade37d41bb522da45a4d6aa60c5bf0cf20a343318667014a530c35c94c087530e9c1d454c1a9820e1c0d0856f06ee4c9c79a54c383423d4aa60c38701660c7c16d495da982155c2ad895ca9832b742b1895ea97f12ec37f54bd8da2188aa5dc54d03d2151aa5cc47f27763f32a5bc6c10d8a2d8aa5ac2ab125552ce0dc853898431bac3768c20a963163c8d554af840202e2a56d3190e0952ae3fb88049f2f1b343858f96a9530cb4a53c53902623deaa51c6d10d7a325e2e38c96a93f06841ba48758d8221d2a49c381034246aca48c59723e1523e082850ca91b1aec34d54718ac226da35ac6c50d6914ce4088532a8a707f407b5301a60230ca9cbc32d272d21f643e8f809b7705c46dd54419c0a50d67bf93e0a84b1a0c57f540d8d8e1c1aa00c3bb27d347e419e5349849217ea16cc07505b14ade0d08572a557043c0495287860e4b9a910c5e100c609027cec55f17c1300608b821101e61472315c02b11f9064e7db87ea817302e431592b7017218ac38694331802513c321863d2356160c7ce92210af22ba4376884110f24aac94381930a0e2fcc8da8beca50f1c342a88555250e2682955cc25236a306a910c57928822ba46208c1f17de1bac2a881929f3b2ba460286ed18162fec60191b50aee3e728f4c50717bd3d9ea448f6580ba0722315c0b9289e0e048f481a1235650d49918f6723e21ae42b980a50c563d92907d2c10bc147a605c944f070247a40d091ab28e250d48f886b9066e15cc27b849d00460faca4490fb0bce055437c81890dc947a605c8643070219eca19927b0dba06848d5947123d243ec2f3840928dd47a686091e8a3e30de48f88374985f0de4180920e980302e4a2792210e1a50cca2c92ab182e30046178b590afa1bb437b87b1065a500419d52ab8dd602e4910870d2866516495586f70f622be45aa832d293d4aae05c92210e1a50cc9554f65a8e23d94a5152aba89e372e6e58c12a44346ac2c1922118653d9e33d838127d2103c20d927b1ecd48865e18af916aa2ab4188931c96071b3c6dc462b8df21b8a05cc0b9289e46ac2c18b031862310c5748381034251c46118577108221e461f8c4516c221348da86c9071630ec381837706ea1a0463586b90c564efc2b94f75908221e43814b03a356160c05c8b03070206845749471289e3dd42bb855324421bb495552218aa615dc574909718813dd65fd8579183e1bb4420887910ae30947ba902126b61574316868125ee524c5ef4b0381722ba45819491244230b45aa86ed2462156c0fc89bca443524405c8dcb8afa2ffa581cdcb244202e48d58bcf289e308c2bb858316064d22621c6eb0dda310a9a4cc45281a2d82910cdcb1861467627b849c9eeb307ca478b4a9b970e040d094710172513c8d58583269250945748dcb0716467457494a51e3e30926e5c381034250d41bb837501460cd419b8f750ae603b407080f5277e48846e592c10a3a52240c38478a84b52445ff857d186651640d083810dd63c7c1c5837706ea0cac2b98dcb1ef604c4a445349a356160c1c081a128e202e4a4694a715d246762a9857728a64ddc8ce81310f6252240e4805d26925092a53d48d28b22ffc2be937f212e30caa46d44f29165244a528c25291a425aa52c57917f5528e8f28572a94316f4a494f659eca4fa419a83372581527e19d823715595276852869aa93710cc23f5499865a3dea353c6a72321525e2ad93eea84b1b6ca12833aa92b16f42f2549388661a6aa48d44f182550961189424a91f1bb4918548d8aba2f7aa45d48b0ce219b4578548b97f219bc5725489839204240615487804200dc20f54858d4e49ca7b2d4711eca178aa41cbd50af22f6aa40d19d0f62514c19d5459a8b219b43378ae6a8b32ff43388af69ecf0e04a38867b0bc2178c2048f6728b12fa65f489a2a8ff154c2ab855b133951d660f866f15e5518636286c3168d02e61c081a128e219eca30840f0bce43ec05c805f03915186a3a81a103fa50cc96d85730a3e1244a3091e98cf602e48f45461879e5182a3ecaad0c6a2f9a5f4c5550ab22fa25f1cc170aba2f8aa3dcc170ac226eaa3ccb570aa22ce2a3bc32d0d8a0d12a3ac711286551ce7df8f0aa8e31aec2e1940aa8d751ac5db546f8d7a4c9ca2b546187020dd41bb8025066a5182a36c311077151ae2ae8ba4937f2d142ab8b32934726fc4d18551137150d60729434a4f7027c05280db01d249ea446c02b11190096050802528bd4b7e2bb92dea8d3515c1b94029805208bc14780f6a8c35184a2c54678d82519636286c316b9518e8a986bca8c303b414c545f86ea0ddc0519456a8bb02840518376a8b7036c0728210a8b30e04a2b8039033a502aa2bc335066e00e2a2ac0a1013e0722910c38124423dd28cec8612339514e35686a923215146269810d0a3d513e8d581a10ae6)) (q (ReplayFast.packedGroup 6 0x40404048b38e6201fa44dc7e307f5222e2e2919e91131efc1af48838aee4f4a2d1c32f288d084e36785a30426247444d88830ac2154c2d1888911de3e0c4454889923a226c44185610aa648ac2c188b3111223661c993fc91a7432c43f488991a63e0c44448b392463e0c44c48a99efe406a441c5a311f6239c45488d9127a4f3c459888291cf168c47d86b9127a48ac2c1949311b2239c8d3ce051ff34c64a7d489b8b46226c47d932301da03ac46c893d07660e4c1a78e8091f71b3c47d48ab871a408a44dcff91135092e12585fa9137168c47a85a3123a1afc36c885f1056215477386b91f2a469c45588db11360e3ca4988ca915738141c688ab292623a28d3d1a70db155ae1c08374aad313a410b8feaaa9b197424e53218f7a408a8dac13d2539408e197835e925b1584aa6491986660d12487c19110b522ce3678f9b1201168e2d188a180563e6c47e45a3a456160c36886bf123a55a42d188a1120a243a450d22b0b061afc038806f004e006c45981f902ae063c1e988a09167241444748a18b061afc1ed89051232223c0fc88a1116615ec31893650cd61bfa482c5770aa6408a2d1c91d2ad248ac2c186d10d7e01c40378027003605bc2b081552a921b6442a885f26420f6c773882b0b461bfc2bb8579121e246448291b5125955a63678930aacf15fc29a5565a71e53647b5556386660e341a2519786fe465aab0c16f06a5557e8cf828d2805467e33c919e9f8f136c7e34fc585d23f12aaec0bd22dd2fde2bf8bf6a49f19fc92751cf8cf6473a48bc37f122d3d3607e8f4ca58f19dc9634ec988d23b22a9ac67d2a692e763758b9ca66701ac9994747813a1d1a7f0c0691fc14a3e0b8928ea2b304348ac50f985d643e2aadc04b08920f8c29683fc9fd717dc7f58064a853114c021807ea8471e24398807d000e093a9a5c099269549aea1182af8de20abc9359428a847210438f87d31ee2508c1de5559863e0c7407b555780a60232aaac13d2035554e030841eaaa3045c808554fa34e1b5aaa6c13725494fa617e9242a7034fa4a7d4c118c6a2aca5eed38117ba1574608554b987e19b460455499b2633740b88dc0aa8f0b7c16e831d05394b2605992c8aa8b015c0485543aa2e0c92aa0c09f014a134aa9fc54d29fe152aa9ec32f071e5412a9dc6b9025d00961c080e501ce0ecc0125529a8ae00e40a0819d2a51030e08380c2aa73170420585e08c37186c35e496b871e25aaa41c56d0ae645cc0f280f6969b520c2bb857d17ad26fe4df8b4caa6f07748db55358b8608f42f15533845a0a72a98c19f02820722a97d27729ba00e2a7ed4fd17a554b670f826119a554ae01c819d28bd54a60b5812eaa4f383c68382611c894df61c7937d20310ad613d82b4837b06f48e555258b063e02a91c2a107712e7637786ed173954863548f80aa3f09e48894def871e51b26a3ce491a8e37ba727ce4f1cb60a8c6ac5509814a5422a8ec393071e2ae2a8dc38f06bd54660cf856eaa2f0bdc17e8662aa2b09ec1ae551381c20a5aa76c5bf0bc653b4a88c0630bc13b460248ed0aa1f1aec1109220aa1b0784a85c12902d946260199188aa130fac01c4b7796ee2de42ab8b8896ef154c5bb55078aa6260a598c64b04fd1b762df86dc937f26fc2ae8b30aa0b1eac19d550399ba396c1328e28aa030c1412b46a386121a8aa7fc4fb0871474e36491d2a9fb2e8c1c68b64a9f70e3c1dd54f989221332a6ec19f29ba53de8ce8572a9bb15b42b7849d033e3cfa6e2d3e120ae474a59cc19b0add2cc65988b330aa62ce2550c671154136666e28d989657537459554e9871e2c3a544c03f00fd29fe5388a7f071a2a22989c23725454156a74905514cd330e6618c9d26263792139c23704e52dde2ae8b76a9eb08dc80c54f383d61522a78ce5b1c020a8472754ef888a117c66b4add95be154c56e54ed8b7e199c82185e2a9c7519c8c850d780ba435a571cae315f6154457a4cc3a9c6330a36ec6dd0cc514662788518a9d7398c67482651c6553a61c9839b14e522c601588b09f3b0c1c12b4bdb9f3a266c2b08bda9f3b156c2a9899c8ef71b043bd4ed380d63b4a5b9c5791f392cae5b9839b16553e7628385a897d338a4700826119b9268e5f489a31f3a3052a73c66d1761538e135825f195551e666f8e5d04ca38b2491c919127a154c4914bf58072051429c4be397ea538c5f1546b817a13425a6d47916992eae2a98b12974f2e9c5d58bbf0aa22f125d3d46b0aae154c5d34bf597ea309c2a88c34a9c7155c2a98bea9b8b538c6e254e5871a2632a71c17119cd330e70a93131985538619c90c88e8701b43a154df96d60e6c59154dd87260e3c58d54db97e6141c60554d98f6e21eaa6bc1270d79535607180f304214e360fb938ca9a7532c70a8269198553465498bed0c622fc29c3d019071e4e1aa62c32f065a2c52a52d295204150d6a1a938ea6170ccc381c2491ed51b7633c85bf0dba178c11e82310bc2018c33383eb298a13e4052868129820e1c37f871126161a840768039033e15bc2c186cf0d7a0caca5294d116522dc436490191efe1c0aa52cbd11742531c3d590189b97372c2bb94a4a9a3510419d87a71dce1c24a67c38f1631531e5b1838d17414c2e2df86cd0d2e4c2c35e8039024e04b40e4856f03be41ca36ec679298e531433c85dd0dba) (q (ReplayFast.packedGroup 6 0x2aec562839b15b52b0ea8e8ac3071a2b3aa72c53f1f312efe4b594e5132d25ae4b5897a97572caca7e4b2596562c941c78d8507262eaa592d4df0aa62c941cd8b6c92cf2efc09e8a1c92c325844b349bb929e26ea919d2331b3d369eb2c8da7094a3482b2cc4ab0942347a879c10321e649ba3bfc02308711d463a8877eacaf070cb28527581f649d2b28c05902ad590640287f7090d51e60308156a4df1284ac4521985e609a439f4e0382061174288905900fd353e818850c9a8b097493782dc9a7f12f49df4c9d85de4862636c015084531966328e031c5a098466f4c6598ca09a41318c9c98cb37941378caa946f251c09d8a3698c731b469f8c6504ce318a69fc26904e234fa636cd4f1a8a31b26f1d4d328f125ae4b5896c9b17098c1348ca69b0b0e3c1c98b14994b49dc07b4c879b16329464382651b0932a609681a6994b59041338c72993732946548de32ca232946548de319355956296843f133553a61c994e8aca72d3c5c7838d178132a6652826d04de098c654565184ce3262b27c1112c9b015c047564b8222024a9e6c13d279a3deab24c4630bc1577609e95dcaa8319ecaa056479dc63de476e5541882e5502b22cf390e1a0d343735643813e028c37c86fb05b9590613482711af158fe33c9126ac7b19fc77d563b9faa188ab1cc57b21994e0619793809bc709a4138826f1bc549ee33d927b081e5502b1bc5eb085558ce05180a12c6558d605180a106fe0ddab19c37d06ed46f633d91bca6cf4d9c19f5631a3d6455c268562f806e00d419c562d8cf61782b15c6ed0cda160442052d985ba0b7c96c87ecac5358a45038577140958a62bd857f1711589e01a96258ae607942b65623976e15ec50a5621947a15dc522561f86fe587c1449468ac3f00e40d2945eac3b15e42c08a06ac370a3419b81a51ea5492633e841d24915866146837f122e585e16e810b018158562e1823d239d4ece20b935127665572a56c3710d790cc61c794ad29f504ce19881330679584e2bd8840ac230e3c47d94faac1f0c24331560d89f243fab05c973027a2502b04c42f0a99581e1e38df4ac0b41e431156038a8211e23d0c6c50f424f82b00c4c1230d56cead9807eabff3f2c40955fda1124f4aafdc4bd021a13b428d55f985ca093aafbd089010557d62cc851c9e2b136c78a93d2abe7131c8c3518581fe4f4c2519184abe31ce405655ef83a60d9aaf6c103285157ae1c9954f8d8a553aaf4c13b1479579e2a9855b1379579652185531475432e02690ca9f5b04147d64363865e09ec1b155e38cf257862e28662a6931b2c9a450279c5a370c1a18e8284e7409c13955df865a1b2c12494390bf620c43d353d5871a3b741dc827927a957762bf8f7aabb715cc0ac856c9bf3155c6fc55d985123d4aaebc30525cd4fa633e85e2a4fb043c1054e1d88a639a26fcc537136137ae27f93e8996f0e6c3628631123249f4810491984922462652cdeb196e32926f5cdeb04ca09846fc4deb9bd609ac70e52ef820209c4ad64313ab6a09ac18943fb87ca121c97783fa8187014406155d58a7214dc030817eaba714e40308536aba30e6c199835c894f01840a743918012040c040873510121ccc3d2801109be3f14a479063072212a425390cc9eab0aac07e8f54ab9f19ec2f455cd824a15baaa8c0a3060655425e5ce7d0bea387a128c2f104a12c9e5e58b6f07362c9a6e4c4e91b914cf602183e5094a4cf4ae5c0fb0101558e36582492ac55726ae48e031cba097c71655c9ab9209b41318e14ab9337cc1338de4ab8f045c2d955c58afe21023bec43f07c6086c2748fea808f011c155877d1e9935161328d44ab6b0104ada55c384e20212ae0c04100fd56fe8c4814eab7b0994a1155bb8066053aadcc03d01550a4634b82910cc53f9e933829686273f9c18955b78c0a1af2adac26b00f956ce39888170ac956c601e807ea89313b4a24435f86660d7aad7d01b159507960f281a69f5b0ba47d68fc4a9c300dc01a94e0ab5b0b8c18c55ab8fce1cf2ad4c0550482569e33e85e0ab4b044c23a851f1ba2145c27684d2ab4716f431e85e2ab43089417f8fd4ab3f0444817559d8be24be43c688390c6d566e008801710a1566617e906b1e25565e337868cab2b0fcc2b9856f0bca564e1f5919c8b4313ac26f85a0ab2319d4491558580d201ac1a4510b86925614034910aab1f12542b9558d860e096a9e8c59127a215b2ac5c37d0ade15cc27b83eb0752517a9bbc13d0afe4dda994c10126520202ac4c4d90a19561e3858f3887e715bc2b983f3233956161a2834903a6058a57dc2790cc92bd635c854a92c356144b0855312bd259e57a8afb0aaa259aac2c5610ab62bba40ec589032a1d9440e55838cee47d2ac0c49b0ad955fe2c09364aafb018ca8451ed897a47b26e2c6c91b8955ee2fb85f11d31359e1728d66aaf32accabbc66d15393dde3648f77109955d6149828501711c6e33f8322809f0f94027871aa0c7019c83155739f320962ab8c611229d55be0ea8366aadb139c97d544789b64bea848c11300de07ac84853fd81460bfc07b53d389c20f9c211514788ae12948a3532389da12f46b180c10046016c48b849c8e9b00fc3a643c3879e0f0c37f532183aa05a2865c3e3087e14b41fc493d8cba4192491c5bf0cc523ee99087d291df38a41a18e8091cf) (ReplayFast.packedGroup 6 0x34842cc846b1e0e3ffc84f95ce888b344445b8d27021e11146948f211a2a59d47af80931a1e10ec131959c9e4359d445b8d2704ce043c04992350876567468744459a2222dc6938f211a2a099c8038d1d088a344cb3a92352203343c16a82a114bd401eb3a88b71a4e099c69196731a423c1c68d83e3089217d417292351a1e085c8804f2185fa043cb3e8326916f3c8468e91391a52401c45b908d1a15438668b830526063caa790c46d1e413f8e21d845908720fa468d444589fa043c03780a325960c0c68c80f721420bc40ec8d0b1a1a0d0c7f1875d1f6a111410b824d04be401e68b8e6b1a293c8608796768a3349dc2fa85f11a3a4384694450f9a52137c08285eb05c203d421985191a1601a40e9855f1a220bfc689926510461a34348864b0e02347c2878d248abf074c0348343001a3fdc7ef87870026094a006c00d001e401a28cc4352a39143e21a8f231a5217ac04d82e101c215042c7856b1a16343403481cd0abe34542878519233a348432381052535143e2f5856b1a1a157c68a8d2301360b84070849f0a1e3c84690455f85c20be417d8d111a32086c1a1969e8a1f0734034810520ce143c2af934aad3f094c3ad8fe29e4734a407084df09d213ac6908d1d1a4a10cc7914a5985aa0a841358a58ad3b0b8c1508314ad3708641758261049d43660b68d0a86270b8c150831321b240f28bac1d503a2342c68691752d035a0463056999f963bb412e8d1d0bd6182c214844d1a4d3f461b781eb1fa15a5e7d38d0ead2b191c14e5693802a005c0b1875b049d5a4602b8d2cad1f1fbc3f88f451f6a058c009824ead1b01bc08880f6ad17026c1768ff6ad13060c68b508185ca0bac68a90811a254836864920caccb0b9408284ff09f23494b328d1ead0f3fdc7f9966d27a5599604e84db00da59b49e98ff31fee07540e89664ad0b10942fa8d26ad0359b468a810504d60104040872b1f965a04688868b2d095a06b368d15020a09ac02080810e661e943958fcb2d0217acb4196859a5213e49e98d1ead073454135810505d2097418a82a11a255a068348d1f09f2502c6945671821e48a4630966d04d60104b3c5447878a345a707c21d021e0084047846d0452119c2f248b7ace23444172810f00da3c646918d1b07c6345c0c6909b1e56024c687803b08ea085c12f8d2109b60414a2388b70fd61fc46868ffb1f6a09341a18d191c1e0f1c9008d12ace344e469483070c16095c0109670a273423468591391a2a59d4b405139acea45b468d84e91a464bec3f88fb51ebe343c89c82f92cfd44e668882f30bee085c1298d1706860f5c89c8d18ad03043c7e6810f0b56346c274806f0046015468796811a22024c691843b08ea4bec69087eb1fe604147fd88070a1a144424f8da70b3a34940ef84f7233a4ff432392051a255a0612f947f0bee1fc47da92f8acff40ccb3ec3d71a2d59ee3808f6cacf3040c04056738c5a043c21085012ce611dcb3bc0932ceb063468b567380ae59c67958d16acdf0414288566d8886348ab32cd0b22ea3432a24c8391a2208744218ff3281617ac12c540b888e13a42145219810609a41378d1121bf36d4687479b85de1e6a848c3e707ca347468d900b88ce5932704c09b1c113e4e6898f6fa402343277bc26704be09946938d0f18c220e47928d2090731a2c630909b1a2d1c762fb84e91fe61e1c212801700c91a2e08282f304ca111c6e44639897251221b5c0c90be2099c766878d0f9e0dac32590df1a3d0dae1c585f104ce49dc172911b0d16137c2758d211a4a07ac1b580070436344c180909118c2020439987a520160eca1b5c5f104ce0b94127878d107218e47c9887f0fb61e1c3d183bb063103be172806b10a2407438e8ef7042a086c4118d0f053e344c34680ef23fe3dbc323836b28153ee62f88fb92431437e13381cb01aa599428092291ec713d403a85f104ce0b9490b8d1304363b347b1878d1f9e0a843e7872b1a1e1a3432393bf0972346c8be90df18c159962f880d503960b9469080111a3a01d427a83ef2cda3464b3292171a263b343c688090f9e523c346849f0c8e1272b36c1d7039e3494b35c56b1a19599669080111a3a13d403a82e52cca34340e681d12cd3342cb33c5411a4959962f880d50ad634940ea8d0b025259949268d131d9a1e3440487cf0a22161c348566581c249dc9c689209f73000c0078fb8acc7027426c873e8f17342c917878aacc315ac68681cd2b2f342c7e2d6591a2d18de1358d0e8023598400886371f890046008863784e209b463084459a2e426c68740118bde111426d8011084a1fc441b863680230ba40829661062a17bc22284db00da004421487f11fe620dc41188071fee18e43489597291e14441ca85870af23c7ab30c5ef088a136c3d1965f9fe610a2642c1e72cbe05b400f8d230886112c2248d2118c23214693565f9a2e0614b2ecc612cb7112c6915659a176060c0948d0d039e434468c551d85ea137c21c85410bd63494691870103ae1a447b68821108953f60c28d16a8ff17dc1f184e90855383e10c82a1207a37e63df90228c03181c3004bdb88ca32425aed46d23f250e2593cb2719e2111c75f4b27887a110468049a393462f6ca3f85630aba26c258bc55d1bf12b6e138826b1c1d2b165938b99071a2d72561cb2707260e3c58b4abb9586))))) (q (q (q (ReplayFast.packedGroup 6 0x33c6428d2909fe13e47e2cd251a3e0744b434c858436135c0948d0d019e01942fb878d1c121fcc0e88c851a4a0f9c27b8d1e9db73b5430a8d1309ae038c2c68d1906ca34440948d0d019e00b427790bf09e234746948d250bee07447044ed582524bfc69084f109da15d230dd15d1a2d18567e284d701c6163468c83651a2201ac0948d0d0132033c84e901d1fee1d247e98fb51fe61ff430a8d290c3613d42768d1d1a4217dc642801700ca3bdc68a9447064d321626b966d0849186e0948d0d0132033c26b83651a2201ac84e8fd30e921ff430a8d291fee3fcc2c68d19023600cc68f8ddd053a0d6476d8d2509f634742fb83e7190a109230ac4d7023600cc27e84ff09f234746928d1f1db60f9c30a458d86ca344403581291a1a026409580cf023600cc1c581cf0b1a31f48408fd30c36135c27e84ff09f21d2468e8d251a3e1ff476d83e706b63b54245461ba1023f4c2c681291a1a0e2c09580332202491430d8d12a48b073c08d835b03314846072826704d23454b468c608c37186c32d93b4a2031a842c650818b1a31f40948d0d039e0d94688806b0132033c013802d01ca427426b80f72102349488084db0a823472880c58d025234340e78099019e0d94688806b18fa4274016802701ca135c91480f6a10313749144c7d804e00b407280f925fe03dc2798d208b1b0d946888027005a03946948c7d01f24bfc07b8d2109de13c42768d1d1a4a163468f4ed58c8e186c689458da4b644042c64c7d9a5204a468681cf06ca34440358099019e187c84e8ff710423fcc0b58c7d1a3a51fc76a8d1b08765514b2e4c7d8a821db62c68d248c3f04ac09484eb09d234947b08d1c8c370a7497e82988c2f185c30f86bc8c2b122c1ac969481a3034469484e90bd6026436886bd0c0a349c2268fc50e31033e06782e106cb00cc7ea40d18c2a186a067cd1105e234641728d15005a033c0138ec6819f34441788d1905c203941da82f31a5213e468f84fd1a3a0f9c27f8d25004e420469082eb1a260b9468a82f11a32035c06880cf023600d400f802d06b2515c1b783651a1a3b6c3b3876d1fe61ff42458c950c8e346c63e8d0f042e1c5c0208c6122da59b4b42508185e634a407284f3210143460b790d11a2d459e21d859d09ba2024b374faba0b259ba490c1d503a2075c6858d0d1a323eac0b789209f57010c7ccc59d09ba380a5f2c0670b3a137497f80d88453539469282291a4634a41128d1305de026c26f92ff006e00845f284392ae211b468d8c6100ce3e642a28d0b245e07547d594289fe3137c2808d1f1b4e3fc432583e52c812f966948d1301c613d42178d1f0cd2192c5f2808f18c12f962ce845d22d62f922c3c5f105e609a4127878d10121f3c2c350e189be13a42728d211a3a347c052886a85eb137c17a8ff6a06f01ac689809b0e5620b468b90119a32074cb2c8d0a9feb0bdc8b348e784ca239a7f8d2ff0a02347c6d384d90a153c5e17e901090cb2194688877d1dee3452432c04307c613a421f85eb084a1fcc39a8ff300da40dc68a810104d601fc687922f1f4e3464ad096592d16344a3bec5eb08421a044228c6102320394688862505e61df41308d171a1e457478b924507ae0b2c15c82c71a3203d46898f110436084428f818308de342c68d834304a63fc4a3f477d8d0234442f58d171e2e491417b829f2bc6344c432877d0c96346c31c8d1e9fc310f47fa4b3185de2cc267dcdb11a2111161a18cfb04a1072e22e8d2282cf50a468d40e582ce348407284dd2a3903960b38d2125fe039468881cb088a076c0ec81dd18c2342c68692111a320264178834321c23f8297fc10314ad33d621e912482cf295cb3992ff21c2039468883430396059c0728d1101e21d747da8cf504ca59fc68a4cf581ca34441a181cb01e24d8c67a8faf0202343c6898d1522cf0ae48b3567383ba3462afbc26905e63ee2adad2670539567625c851aaa3b077c692495188be2542a7ec10114ad4a6e174831894e70404ada4a57908a3182072c84518c2438407249cf8c22095a4a8c4dd20c50aa66898d0f1a2a0b541508a5681cb03c47ea81dd1a320764686929b01e603c407580e51892089c10e82251a1e344c1bd835b12a207d49c681f314ee273c539857b036e1de43bb86f70fb20aa452b939305a953cea7e8fcca537211494d530389d234a297fc1db1a154a6e63080df01e23f5410e8d0f04d634541938c611a2e09ac1eb8d149acb359468d513983ce53ca88dcfd51a21162eab6858b220320843f750e183b648ba7b1d5a10136344a28cc2b906490dae03a927701ee485c170830505f6344c6888d150136086c28c824f02024bfc3c6836b0f9e117c88d8d210c963d8c68f458785e609a426b84fb09de13d43488d251a42347c22f81032cc6161c28850078bde1134afb84289ebf045468a4f2bacf209bc790cfa51a1d3bd608a90a09c1f13641f28486916f136c4038ff325f5211668b8f2b004222dc69388451a3a59cc6908f0721361114a4a8258908b111445b8d27108a345c0c6909b1a1e09b477a8d14908b423468b844500de043c4228d2503be49dc27d90791a2a4ff4689909b2201211679088450bd6111470782589e4311147078e4a908b34a422290e11a32342c0e98d2309d611148708d190e020bd445b810f0d2221144108f6d0b16) (ReplayFast.packedGroup 6 0x4332129c03502ca01944228c61245e4bfc21c843b1a16046c0b180031e8a137c3988d29055250a40428d111a3609a45ed8d2682cf4bfc0328d0b03aa137452b8003806a059421c843b00ca342c067811b02ce058c7e08f45000622ca0b3c065245d05960328d0b019e046c26b84fb09ea13bc6928d1f1a42075404e92ff1f8221149178c6082c3019468580cf0236058426b84fb09ea13bc6928d1f1a42075404e92ff1fbd058600f816704a634840b093a118c105860b08d1529fa00d40b384390bd601940678d23245e05947a287312b7a34443088d2708c2570a0b0c2531a4200d40b38439004e00b40728161023221ac78b8f2284a700d40b384390bd6019406792ff1a462114630832102ca48bc22e8d150eba3d141d28fb50e62344403f800704a50c866918065019e05943ae8f45245e3ed422e87310c3e1634688416780ca10ec1908f450e62211463081671a220e9468a94fd0aea3484917861fa9fa50a4ae18d1b0c1f55c4693457588d2118c9178d271f7a346a154c03309be0aa21d2c03301ca058417c83a482cf211463083211e8a1cc43ae8fb50876033c2c681671a2a03340b0416788760194067857504d2349c2348465245e059c69045758aea02022c6c26511ce15d6003824c86432114630816580ca342c08d922f02c905860328d0b00d2033c08d803506420bf417c82fb05ee34a46888d191a26074c04d8fef1fee4bfc690857508d2349c2f88d431f6a11ac3ae8c61245e05822bac4390bd64b741d0c75b1a850c86013802d01ca41c203cc0791a2a0c841d08d10874b43849118d2887430be41b2432180ca342c0e9809b00d2033c1a1832109ae13ec27e909d1a4a34a43e59060864301946858343043601e468a81d3013601a4067811b004e00b40728fef0f2a1f247fb8283074a1a1c69482fd20e10aa67258d2880f301e4686812d0552344430b80d08553019468581d3019e046c10d83431fde1e543e4903d07420c447d787891e8a4b7203cc0651a16074c08d807903310346019825880f3019468581d3013601a406780350ece3f4c804909d09ae01e468880d1060e34a426f8d21055210e47848f0508d2346c630917d1a4d0aa61838f2281a3135c013802d0066039407b82570c3a34a426f922880f31dac3e687990ece1e1c10d834304fa093418890c680cb04a40328d1d0a8215ba032c32100ca34a41838d1100f20c0c689821b019e007c07082fd1a2a034412785f51a4e01ac0948d0d061234641ad94fd02560dec2ba809902360aa40cc8fd3213a139c6928543222d034613294f318c101e619080651a5204a468683091a320c0c689835b0aea046c2c6878480cb15d419081291a1a026409580cf01a2345417b82f91a263444307878500ca17ac766908d18c209a469380791e82347203ccd1100d613a43a092ff1a421df469140658c1e1e1419080d11a2a0be4688806b0252343417d8d1905ee344c1ad821b02560dec2ba8099019e187c3a087fd1a3a17dc032908d1a2e318403c8183130d1ff619080d11a2a0be4688806b0aea04a46868099019e183c30f874125fe348417d8d1905ee344c1ad812b06f603d401a84391ec211a46928d270e0217c45cc460f8252343419080d11a2a0bec68c82f71a260d6c2ba811b0b1b1d940cc40d1825600cc2c68d1101a2347430b825881a3163468894fd0ffa3184019812b0c1e04a4686812b019e00cc06882588c1f09c469382590c1e56da3fec32101c2007ca79458d8642038400f858d04ca3bdc1338c611a3a21bc693458da9fa163469284eb14ae15d403581291a1a02640678ff71fe640747da87fd1a3a17dc98880648ffb15d40948d0d0132033c19080f5025600d430a876988763d0c39fcd270e3b118469146158e7e418cafb85eb0086349c8a78d1a8b1b187ca7e8a570aea01ac0948d0d0132033c7fb85411a3a596c38e4575864203d407081291a1a033c013802d019207440e78d251a323cd44228ec7060a34a46308d151a2209942a08d1d2cb63722190c1291a1a1da468e832103a2599a190c02d004e039419080f7245218546948ef51a2a137c2ba80f90b1a34641b28d110252343404c80ef0ed2347430a8d2906420d9468881291a1a026409580cf006a17ac2f884391a4e3d84234846d1a4634946908be518c11da630a8d290aea00b401380e5064203dc1b28d11019e03e442292292cda3724630461586421a8407281290256163468c87690ffa347c2f591650c2a34723fec65d19251da6190869e8c2b15d4016802701ca0c8407b80f906ca344406784e1108a48a4b36871318c115d6016802701ca0c8407b858d1a320d94688812b006a484469385751a3a3d0c2368c6104ca18522bac02d004e039419080f70b1a34641b28d110aea34a477b86159a2a345c1e290d28aeb00b41b28d1106424844693812b0c021a82190c58d1a320d94688806b0252343404c812b019e00b407184d71daa18542ba87691a3a0c8469490bf09fe13e47e28d2086433bdc68a8d17227e0f147a983208ed315d41b28d111daa1854689821b09ae038c2c68d1900d604a46868099019e046c27d84f509fa349468f8d2903a2192c3a487690ffa0d6475e909118c2099468b913f1a2915d60948c851a3a13ec27a8574990b3b6c69083651a223b5430a8d1309ae01ac0948d0d0132)) (q (ReplayFast.packedGroup 6 0xc1c12943a1908a318427980030742021485d922e8743115c2258d1b1a3a18248a74365800603947e78ecd1f5e17ac85d8d0b0686346418483c70d3a191c87c4321908a318408b84f301ca028c1819551214201d40158d1d245e021484493d31a3e353432e85eb0c723592129c0e500e6182c9fe92630d3a344c6878647240906761f48bda81df39ac68b40cba45e342c93b94fd1a2a4bfc69080e500ee05844358d1d089a033406480cb01de349484984f100e6344490885f52d265a3c21240efa45e342c93b94fd1a2a4bfc69080e500ee05844358d1d089a03340ce80ef085201cc2fa8d10833b11343f787f31e8a1cd4058800524310586630816102d35a240b2c00301ca05b20b0cd0b245e53f468a82f91a220bec68c826905fa34a42f880c9088903be07280f925fe348493b94fd1a2a3c5c694886b01ee347427680cf07ce347a068c7910d02039418280ef1a26192c0688d1d0c224bac68792051a2a095c017822910d63482077c4e504ba3f2c2f5861101de3472068c30507ce3f2c3c884e50c9603449028d0f2c6e498a068c4e507ce3f2c68a96371b61033e226920280cb039403993fd1a261ccc3d2872b0fea019c93b80f720f20c1c1828d151a523464a7e827109ca462c94d83951939003608c8f168007000c68e82531a1a003427384e106423492006c027005a03940068d2502ca05a469484ff01ee48a40018d1d01a23444b36802d004e05a4694800d1a4a37ac68a819d108a31846b385eb00ca342c067806902ca05842c6910503a6447c68c419d82d234a40688d11001a3494013802d108a37ac63082651a2905a60b2800d1a4a05a468a80651a1603446888161019e000c68e85f70c2505a60018d1d01a234440068d2502ca009c016884522fe31843458d2082cb0344688800d1a4a094c68680651a16033c08d856b1a3e02740b281691a520c2468c81d320dd05a60b282531a1a0034692856b1a3e034468880031a3a019468580cf0bee157c9308d190c960c04689416581ea003469280651a16046c06492ff29fa348468a816505fa0bdc0b48d291a261d5c3fb83a081a3211463080d10bd60194685806906ca0be468a94fd019e0bfc689809b060a34640e98ff71fe6094c686812d0006347421486d1089a06721d0c2531a1a000c68e856b1d76347a0cec6bd0c0a349a0b0c027005a039407c92ff01ee13c4690400d801a344403280030b0600cc2a78258801b0194685800d06860f1468c400d8aea34540018d1d033a34a42fb83a100ca342c0ea80cf023605840068fde878b15d468a80031a3a067469485f7078a0e860328d0b02360bdc17d8d131a320d0c1d093208c27157c68c83c59a2e0f14819419d8aea34540328d0b03aa094c68680cf0236039417e8c7d0b1a3f047ef816f068634641e5811507560674104458d84a63434019809b013a344c2c68d1e8aeb15d452b459f8bee3bdc1544575a9fa019468581d5000634741298d0d019e00cc13282a90bee34a42ba809b013a344c68f83030b1b19740d2829c8aeb019468580cf03aa046c9178fc085534634acd842a84a701940c8953b000615320b0c0031a3a0194685811b004e00b407280f925fe03dc69084f109da34947948d1e81df0f9c2154079825a185a001c84518c2000c2f5816100ca342c0678035004e00b403c8d110686346468b80ef019207540e6815d1a4a343427d83c7025a48047638d131a2a086c132824f1f9e1cac3b4808481df0194685816100f2344468b83431a3221146308253000617ac06780e5055203bc68a83c5076503be0328d0b02c2345c1a18d19078e000c07786130c32033c12985eb108a31840328d0b02c20d0c68c82a9006a007c013802d006603942ba40ef819e53f412980030bd6211463082651c12344c0328d0b02c20d0c68c8d2901de163404c83b71edd1636a7e80ef0632003c9ab87a285530bec1808d151a2653f41328e0880f321146308253000605840328d0b00d200cc30882552b423f546938d151a260c14a7e82711a32074c03c9265071a1e94ad6425394ae0194154922f04a515d643983aa8553135c001816100ca342c016803301ca0aa407085751a4e09c41348d1520f234422bac6110c123444694834304ca137c68c8d150c363482154c0e51faa344413482651a4e345430490e11a51094e12980cd01aa000c2f580651a16033c08d808502c63d14a118d110c221cfa129c0d500ca342c08d906c82cf346490b8d1282cb01946858027005a0394154400380ca342c08d803502ca10e40b38d2108d63184917800301aa03340b18fbb0ae9000e01a81650872059c690846b18c2118c68d804300ca48bc2348d270876342c08d8027005a03941298d2503aa058c0018f4501f2040439880f71a2a020c17c82691a21094e0b38d2102ca05840328d0b004e00b407282531a2a0aa689581191a3241e41a18d1084a700d40b2843902ce34842358c6108d2349c0328d0b004e00b407294fd04e2000c0e98d1924523cd41b58d2882cf00d40b284390876019468580cf004e00b428092ff02ce34944228c61245e094c06a81d3039a34646868ec71a2a3f4468982a908ca346ca148735101214342b58da6874b010c87983218ad6347a154cc611a464bfc21d8c491a4e570c13887330e6a1e9440492ef062a144428686710b3e) (q (ReplayFast.packedGroup 6 0x33c69482fd1949033e68a80cf058e344c175827d1a424bfc4228c6100ce0be404d8ff70f0e350c3a4882505ea0b2c03a80e505de347c05280f705f634641a18d0b0a82348cb3d8d2485df345406782c71a260bac13e8d2125fe2114630806705f2026c7fb87871a8640743cc87490f9e086c177864b05f61a4c141839b1a310be668b8d15225a404217ac2c71a26086c175884518c2345c13e8d2125fe3454165806701ea135c27d84f509fa349468f8d2905de0bceb2c81d51a150bbe04d901d0f321a1a163c84518c20b1c130873e858f09f469092ff1a2a0b2c03a80cf01ca345c17787ed058e135c27d84f509fa343c6928d1f1a52085c04e92f905e63ed417c885085df345c13e8d2125fe34541658075019e032c693884518c2019c0728d1301360bac76687871f6a0bd417780f709ae13ec80e8d2505f359649718d0a85df344c05288b905de347a17acd1301364bfc4228c6100ce0bf417d8d291a32404417a42ef8c0618243348d290c9622ea163c5191a2909f668a80e50196349c16584ef05f2344417780750fda344c10d84690a3e03bc6948ec9019e0c9c191871b05f60a7c68c82c70f0a1e247fd8821166209f468f8d0d1a5215ac3b642c786462114630969b1a1e0b1c68b9395069d0be617c861125a10bbe0658d27059613bc23483fb01de34a407280750fda344c1778ec9093e033c10d832505f60f4468c84bb098a347c68d84e50c960f9424387f90ff61e1c3cc88231a860a0c1cd8692859759f416543fb8a3642ac28f42cb8b0e032c693843707f634744228c61084a347c2158d1b088234740658d2707f610dc2128d1f0856346c1f180ef1a520b2c3b4442b88de5672165cd1d019610dc0778d2909d2349c1fd80cf108a318407282610c360c8c6878d171a320b2c1638f110a3e084423781831a46346c68583e30686074c2158f4724a1109668e80cb086e03bc69484e9019e0f9c38e84250fd63fec193832305ee0a7c689821b16611da62748feb2ad2086c6878ff51a251c76422965c8b0f40bc68844379a3a348426d884518c2111c97f83fb019e019cb3e84371a260c9c68b82fb1a324044b2f968a886f039496987ec87f703d4b3f43d187a2345a16cc4472cf1033e0678d110bd6032c693967d211634a42fb8d1d05b247ac1fd8d211d923c248b7832287f759f48bb80cb1a4e59f48458d29019e34442fb8d1d0bd60b648f58d1f108a318468983cb1a36453c07a83268797192c28084e50086114c6d383fa85b310ec0678d110196349cb3e908b1a520bcc072807508d211946908d1b05b21fb41e58d131a4a026c0b243cb81ca01d43f68d13108a31840218d2125fe033c68884df0796029407b854105f648bc81b807e8797348426f92ff108a31840728d1f1b4e3fc41f2864b0b32121c3fc8211201205bca1442d989f613d46928d1f013a05962328d1b1a462114630892117c905861308217008259e411d87810e65033e2f58db08197032c2f58cfb019649dc07285f10bea34a468e82fd05b1032e68b80cf019603b482440cb908a31840398d1104d201c40658d1905e20f12067c84518c2033c134826f1e423442067c3cb1a5249dc4228c6101ca033c68885870fda03dc68981611d9a3f3c3958165108a1c7463040cf8ed20f2c6949277108a318400180e520f210dc68e844d0f1634842768d1f07ce033c3f987351f4a343c020877d0106185c065478ba5fe1df479047698ed233ea3bec84518c2113402084d723011da61e58d2924ee211463080e505e6161c3f680f71a2605847668fcf0e561da468e84e90ed51da64228c611fc621146308165810a05bc0b2922e8b0f0bcc93b884518c2039407a84d70ed21dac68e886b09f613d46908d251a3e117cb31858703a2075c10d8d0d1a32344c1b79239042e343a3b5c44d0e251da64228c6102d2032a1e5d27701ca0bf407b80e524ee0034690884518c213e468f84fd1a3a41a43f987351fe6027427f8d2509ae117c97f82fd07963444795884518c2010479043cb81ca3f0c68c83cb07651d7602b8fcc8eb700e41f483ef1a36347c228926e8e7f3454687851985ee1462343c325053e2cc230fc4db087a43aa309cd1d1a22187c68786131a521a2c52b461f85ca01b497f84d7107234a427c84ff1a3e349404e83e72cda3f2400180e503aa342c4228c6127a61fcc39a80850c2f05bc0b64613861a5994b40458d861a34a427c8d1f09fe3494b3683e7013a01b497f84d7043a08946878d1305c645d47e445759a2a53f427e84f51a52347c12b821d044a343c689826d244d08a611489ce8a9f539412c444588ae348a1c8c26529fa000c0729009010a05bc0b6922e858753f4288415f9a36010c22e850104ca01dc8798d1f02be12048f5415f8e6a1ccc3d2826505ca53f407284f523d6453c68d91671a4a150468583c51a320c641db83b300861cac7e7872d08ba099417294fd00ce312418083091a2634a404d8faf09be20b41c8815f05850f1668581d30f150e8669182e929fa112c6d48d111dee37221b2c44b08ae347468d84ef229d0c862df85e684a7010417494fd1b920204688872b00e61e4407282e9240a372468993fd1a2103be6938d1701de345427980e5108a045c630825304ca3444183860b25a1094e691811729fa13cc19083a11a261cac3c883651a22) (ReplayFast.packedGroup 6 0x5a41e28d19000a347403a92771e69033e06580111a220b94a7e884518c209940b483c51a32001468e807501ca137427584e31a4234a468f83091fc9001606780d50009033e0088d11019e348406880cb05ca2114630826529fa596c389415d800603940b7815d21b10596276842a81a317dc0b24005800a01c412884e101a2347a128c0cf1a42032c0088d1105ca2114630826529fa0aa42cf81658bea03bc69440d1819e34844228c6101ca3f94b2d80cf1a42032c0088d1105ca2114630826529fa372469480ef060617d46898ecd0f1a3f3c3f9872b084e00244734005819e348421080cb00223444172884518c20994a7e8d0b01a217ac0b28d2901de18b493b844d0ed6139c69280051a323cd498b9378800b09941a182510f123f3c7a2872b25ba001447341658196004468882e529fa0592068c0cb0022344417294fd01a234a40b2c4e90b3d03460678d210196004468882e5108a318413294fd01de17d42268fa31a3e35346898ecd1f9e1cac9178084819f108406580111a220b944228c6104ca53f4072868b0c26111c26d8d290e2617ac0678d1301460c0c07b80711a16059444080d082cb074c1298d18819f0044688884518c2032c13282e509b653f422387130bd61a2c69484210c26033c68c830902ca094c685914d014a347c1f386a30722191c3fc848a84a7075488f8d2482cb0044688809b09b62114630844701960b9413294fd01a3019c88240cf8022344404d84db108a318422380cb05ca0994a7e8067220a01960e995968023032ca7e884518c2019c06782e1060e0bfc1828d291a26346404d80651a42137c0b28d1d088e00440688d271a1e512412985eb0d221a34380864b1a4a347c2ee96611fc2346a129c84518c2032ca7e80cf05fe344c0328d2102ca347422380d11b52343a0b2c16500ca348406782ff1a260c1c69480f5108a318412995710c22346c8f583cb1a3d094e0b280cb00ca34844228c611a4e09c422f8a9282cb033c1838d290196019469084df05fe344c04d83051a320b84073807329fa2114630843b01a2343c10e825304fa34740b28d27058e3494219854e858f211463080670006075c4a8882d0076200c3ad427d84fa17ac6d4427d8022349c13e82ca84a7211463080cb019e0b8417f8d1300ca348404d82711a4e059468e82c704a5059630881650a9e3492129c84500ca108423c4065819e0bfc68983071a52032ca7e884518c2019421d80d11a1e094c1388d271a2e11a42378d1d1a46346c43283a084a70b841838d2905fe344c1828d1904a610eca7e884518c2000c17582f30e56021468b8847245d0bce04d94fd108a318403387910fba1fd4416868f03ae073c1ce8d251a1a0a0c2b580171d7a347a175c2e1060e34a417f8d13060a3464129884518c253f427484e509d6347468f8d2508d2118c6938d1b22fa1cac39987a506320edc6f881a9225e59aa129c84518c253f421d809b00ce000c323864b1a3e18e468d804301021cac39987a5062a0c6414f827b1a2e0edc4238d0b03a620b42758d250b5a37c405c8a7a81a3010413580810e661e94b4e4065819e0bfc68983071a52032ca7e884518c20344693827100ca343c3c9969d0c8e192c3d18d1f201218e48be8d1a80cb032c0688d27108a3184138807300060874032957d1a3611645494065843a032c4228c6104e2033c17f8d13060e34a417080f501ce01cc0018d1f0c9601948be8d1b00c600e41f483ed1a3a19a42268a9081a3033c17f8d13060e34a406580d11a3a18448ab91eb07e2347c334864b1b52344c186884518c2343c16a826b05d5034606782ff060e03441298d1f05df564431c4253819e0bfc68983071a52192c06880f50196211463082c70bba343c38e8252858f2114630826b058d03464228c611a36110406880cf05fe344c065830d1b52296468740d1819e0c1c69484e905fe03d406594fd108a31842f5860505de347c2158d1b00860f8c22080d123050bbe6948d13061a211463084830c9619a40688a910882346c2ee8d0f05aa0bae1508a5c81a32114630826b1a1e345c2ee8d1b10ca348a067c0730196211463080e5019e34847f28d1f05de347417580d085df033c690807301ca13bc65240d1819e348403980e501a234942788ca481a32114630965b09c202740678d2100e6032ca7e884518c20bbc69380ef1a520ba4068871920c617ac02092631a1d03464228c61000603940eb81d51a32342c068816d0e5605bc04242ef8196211463080e524ee03dc2798d290bde0ba47d1822985e6345a067c07301960c3407280cf1a4e49dc07b82290aea3474008858d04ad08a64228c611a4e117c0658271045234742188a92845317ac26b884518c2117c065827129fa03940088d2909f21a5468f90690fe23fcc3f987a5100e1cd4b3795c30b3205bc10883b725de0c6c689829f18d5033e065884518c2033c68e82290bd6182c694827d05960bae13590de8597211463082d90086010468d82c78bba343a13ec84518c21cac7e5940a8453033c68e80cb061a211463080e524c6343c020826b05b21ccc3d2968304ae163496840cf8c2208a430880e509fa4b42065cd150196349c16580cf1a2218446d840cf84fa348468a82cb00ea039417a80cf09be13646948d1f05fa029407b40cf85ea3454165807501ca)))) (q (q (ReplayFast.packedGroup 6 0xf1c4228c6101ca057c6878217000a03e4070800f00ca072c3958fcf049a05743c880ef1a2a0c4c689824f02d2342c009920126660734686415d82be343c10b806503961cac7e7824d1a2e003c00280f9108a3184033815d105a0f1c00941cb82be343c4228c61008201940b4800501f248bc03e415f82d22114630922f00ca001407c80ef1a2a057c1db872f00ca059a0afc0ef1a2a003c0b48d0b000a2114630801302be07546929229039634743458df51a51072e00281691a1648a40ea8d25039a343403280dd01b621146308003039608a41d28d1a8453018c1f48039043714fc11141cb800a48a442281cb18c1059e002922901f2211463081cb0109057e0778d1502d2342c4228ed318c103be08a800480cb00144228c6104ca3d7a009c09b01323e4a007c0051ebe2114630800f04d609940778d0f043a3442007c00501f22114630806702d2342c68c81d3001e3fdc3c3875900ca34441a1815f00264b72032c84518c20194067c0411a1e087400280cb81c23f52032c1691a1634640e9884518c2019c00280f9001e20b439580cf1a3603849148db500ca343a007cd1902d2342c00280e101ba000c04d809d001e344c68f80cb1a1e087cabe8d1b01de033c3958fcf02be36d4688415f86860932077c00501c2211463082652235033e002884518c2034491440cb82d2342c68c884518c209ac7b18d11068622ba032c84518c209ac00280f901c60204b388d1d08be183a008c21d2419001e15c8322800b001468e80ef000e13ec1148d24800f001c69080051a3a01d44228c6101960044688826529fa03940328d19242e344c06785eb1d9a3f3c3958d2321a2441a067c0651a3203bc0038d21019e001468e8075108a318406580111a220994a7e80e502ce342c0e681d51a1a34940508f351a4648bc694845d06d60214693914f02bd059e0038d21019e001468e80111a22032c4228c610a82348c692845d0b3a0e4440382c280cb0194077c0071a42033c0028d1d00ea032c0088d1105ca2114630826529fa000c07281671a2603bc68d804308a60344831872b013a003c7e78d1f049a13d490b8d190686345c85d8d0a81df059c68980a3000e348406780051a3a01d406580111a220b944228c6129fa019c07283e901de3fdc04e8d1f09ea485c07b8d19060634a428780051a3a027468f84f5002234448a789290be2349a077c1671a26028c0038d21000a347403a80cb01ca03bc10d8439242e03dc68c83030a1d086e4228c6100ce032ca7e80111a220b940028d1d09ea347c13284fb1a4a495c3cf8319076e03d4072821b0766346210dc0cb0022344417294fd108a318403380cf000a347427a8d1f013a1d2441284fb1a4a001c69084fd1a521c047b68d2282cf001c69080cf000a347406580111a220b944228c6104ca53f403380e50136086c70492651fee17ac3cc88232012034468d83e901de47ac97684391a3e34a407a864b1f5a0a0c34783b7071e43dc68c40ef908a318406580111a2210ec1c840d18086114cb3c4007819e001468e80750196004468882e5108a318413294fd00ce0394277800701de49dc07b83031a26026c0688ff71c1240242f5917d1e12346a068c007000a347403a84ef01ca49dc07b830904a5001e0028d1d09de01d44228c6101960044688826529fa03940038253242e344c0b385eb1e12346c02180d10ff240243c3807d02ba3eba068c251000a347427781670bd610e41f080d11a3e34a40728075000e094c90b8d130c96033c843848682cf034468f8d29000a347427780e500ea09440038253242e344c32580111a22033c065884518c2099476687850fee146c24f8488800f034468f809d000a347427780cf00ea032c0088d1105ca2114630826529fa039413e8e09000e059a13ec0cb0022344417294fd01a2347c04e884518c2033c69480051a3a13bc132861504fa349c2f583651a45001e06780cb00223444172884518c20994a7e8067000603944288fb1000e0d0c7eb86171a1509f60688d1f013a34a40028d1d09de033c06580111a220b944228c6104ca53f403380e50be20dac68c82530e8e462c7d883930f3e4a6a129cd1903a6075cb34425181a2347c04e8d29000a347427780cf0196004468882e5108a318413294fd01ca10ec23483910c2a349c3d188430be20dac94d8691072a3462068cd29019e001468e80cb00223444172884518c20994a7e80d11a3209448f5843b08d2349c1e28fb90a82075c6924251800a34742f58433002203940028d1d00ea3f94065830d1a52034418583ef014a13bc0018f4b24ce00e401d80d11a32001468e80cf019653f40088d1105ca157c68585411a4a1c040eb884518c209940338251118a3f5a128c00301ca185a068c0051a3a13bc0678075108a318406580111a220994072921706d6344c693846923d617ac2158ecd1a363f3c021872b088a239a067c0051a3a01d406580111a220b944228c6104ca53f407284d702d20f149178d19242e344c0678d2101a209446948f0909ca346c68f804323d601f4234872b1a4e3f3c2f88ecc819f033c69280cb0022344417294fd108a31841328169078a34640028d1d00ea137c26c8d291a3e029479a425181ca001468e807501a234a42728d1f1e463f92068c0cf1a4a032c0088d1105ca53f44228c6104ca) (q (ReplayFast.packedGroup 6 0x22a49a748d3865e0e1c1bf83830dfa15bc9f2819122e23ccc2a586bf11a6294c61e8ab7027a18c476b48d391a6584454348d391a640848428861027a1f6ca7d8a1a91a718b431885e3179208c48e2485387062ef46128853154e2e641c7858311a64d3a5ccd3e517b5214e37d8bdf0aba304c408c58f0f0b4f443c2460f8cda127c1bf83831022214c60f8c23177a2e2c59c862d0db6183c61248538dea0e1c1bf8853173e4f74505485390220e1c4298bf1164e2942429c8110cda127c1c3837f07060a7c1978b9926ee2ce44ee8a1b0c5a191452993710bd60e3c9c1823310ea214c275879a902320445d6866d070e0dfc1c18b991aee08c415f93472b221a045a5937714a6286c50586c126f92eb6408838706fe18fc5d69377184a2e2c5538bdb983632dc5a54bad94a627745248a0b196e27e25cccc1f26ee2932408c49f0dea0e1c1bf8383173e552c5288c23179e16fc09e82f3251a406c1fa8b310f4e31141908d052b9a3b9c1c79524867f204419f4b398b7e1bf42f191e51dd12cc637d86fd07ea12c42f382d100052c9e1fb82f294b345c42a54a57a2d2472a51bc191238d273e35d80752a12088411585e31922198a4d9c39b109926be0a1814b007117ee36385fa93531244b1342b58cde0ad24d3c1012b85261e0ef914a821b0434991496b89be523a421c033108525461c292c8927b15fc8d1492184ca495248cc4e12699239e2508e0e898b01bc26248bb89b633d21d2c6d10749172604f907c8523172414848b981f656c245ac03d2b9522ce27691ec915f13e449e488582e655ba018c07327f900960188024884f070c21348818cea4502437c10d2be521ae37593d680530cd40144865887a22d2428c3812a55211e1c19546908b01dc9474843803e5372012c01d004920e62bf93de90674dbc1b348298212461a412c4631ffd208e9748f0d1ead208608488848ffb017c7c747fb854656e23f8d4bd08710f36276959c87830f041e647cf860619748c942f985f22c9c2258443087e33ba17cc2f90f9e115c2278cf68f9f3adc22e8cec85f30be475c47cda68a3a4a3e5cf251d411f26182825a8f4715dca4283de8f3f1edc1a247938d9624623c6c6cd261e4c24853935e8f171a0491647898b7a473a3c3c67f23511a4629c86910a6d0be617c8eca8f0b571c28d85b28f0304f4ab3477d827a15fc0d8476d827a4f3a3b5cc3b0d0630fa3b4c67b09221024269475b84be3d523a4c6d10a991d1e0c680928bf716dc34185fa8e7f520c24c80f70e5f165c59c471d87020684a44471b82560ce238cc6712c251c4e333866106061a82351c5390b1e45ac1f58fbf1e751a4e8c48d048d2351cc2d9468b822a0842343d62f22bd19a62a68123297518e614a822e8c6f0cbc19f46219f0a0d1230ec6c520550c8633a83208c3720cc9a4459ba6ea166c96a450d89b6143230ac04907f256ac0564613a372183e2e388608c1714e409893808c0b15848dc4603871e1b042cf8ff91f01171e3ed94fa8b3f160c2b781912c21164e37588410fa653ea2c6d2952371161e2bb93e2844b16fc114867b06424b1c10f805b058208922bac60b2b19157e20795ce8a9f029c1518d468a7f00cc01b91bd290d146651b813d026e26ca287c70f259d131608792ca89171fac3968423019a01fa222c38d07362eb221bc26f01064cec1fe4431823e1d32215c05f00b60722213c109084b016406043f196562d921f6c59316710f8633b935887bf154c8cc43d180aa02421e5d1af0bc90f1633c828d06fe0b721d5c3ab1c8e38441308d088757362c65c826f1bd90e962e384350c410e862bf813923750e7601a8023029d0e5609d813714750e4605284f724810dae37c86fd07bd0d9628984d48637076493e4319aa920c646b6817719150c660ba817318ed0c4e4d389a90aa626ba185cf9d0cc50be6593845319f10bd61c2837d034d0046039801085e715fc09e93150a690bae33e85e685971a04ac842c79aee5652161cf7f10990aa679e942c84fb0484827425384f65742128c39328d9093633c828d0ccd08a624a9142844b02fc070810d10520a620e5d6210afe15ec60a41698cee19fc05c41678cfe51aa0afc213264d057626e81d7105903be184924681cb25ac5df8393073625f2067c67f09a9019602e950880271a6435084f90ccd003e24780058cee45ea001c003000a045468a82e31a260ba469482e51a22035c4228c61001e5a64395400f800a045468a800f1a3a000c1738d1905ca3444b389696801f000c1718d1305d234a41728eed1a21000e0b4800501f221146308003001e48a426e84df002634946948d11078a345cb038d18801f03bc68a884518c2099468880ef1a2a000c4228c61001e18da009c0131a3a137426f8d251a5218742a74013800a136c914400f843a0014070884518c2095c0078d1504e2349c975860b26063472007c00501c2039408c90e11a4234a426d861d1a39000e00780131a22000c002884518c23e9c687826b1ebd000e00790d1000a01940b3872b0f2205a468581cd1a1a003c0098d1101de345407c80e1108a318400180e502ba344c067969682bb49340fe9200819f08641894065801e004c6888065000a03e44228c6100ce033c7eb4065800a0384072809b0132344c686822506de47fc89e867907860eaa009c00f1a2e) (ReplayFast.packedGroup 6 0x5640d9877d148e15dc29c8a3e8efb15ec2bf8539182d06ce1c3837f145605640bf81b3172a14e417841b386fe0e1c515815903220e0c11286ef0366287c43687770a721df45e041b38dde08941c392970462219c80281912046428c13c853110da1ddc0d9942b014e0c3416a4967870e0dfc5158159032205fc112896714aa30d45d1857b0dde21b43bb85390efa309a4b3c37f070e28ac0ac8583032205fc1c1822512cd28b61c786eb10ce1c1c80286a92a35259e29c86eb0396210438f886710da21e47b890050eee259c5c98a0d285e2e324b3c967071e5484a8d496792ce406a515c38706fe296250cca551746309c509c6ef17b52786377902890eb15e42c08a4287e321d458d83f1204521d643a885b11562f4a43acba3257e2b62431d09724622c72298c38f071a27f20bfc38706fe05fc36791cb0b1e29620bfc38306fe0e1c112853110c61bec0bf8875171e0e1c1bf86fb02fe58a411286eb0dee1f6c1c18b6b257e2c4a43ac6fb02fe218c4f0962910ea04f4a0b86eb0d5a2e1c5ca833d28221ebc9e181b7032220ac2558a0ba56615ba43ac13d282e1bdc43695dd0f62203ca628341279a504411883f5032221d24f0d629141e27fc37593d713d9218e37d86fd0dde05fc197886323e6278494b88670dee1ecc3ed8a132bba282c5de4a1393c20cbc5158a131432291c4fb89d9206a097c7b54a198aa2164c5144a139422154450b49e1945a2fdc5154863a3e61bbc79c8a19145628b443386f710da1ecc3ed882b13c2284c50f8a11142e27bca03839b0b06218a4f0d4fb13c227f431e9563149528ae5158a3f142a28d42bc859294330cbc37795dd17ee1bdc43687db1056282c5d78ba516e62eda505d4fb0c1f594c1dd45318d9e1bec29886e2874304dc2bf83a10d663dea298c38306fe0e1c112863d0df62c9c5dd92db13521b3c21c860f0a8e15342c191710ae6563c2418b9d141628645e08531143d28665d68b9d0dee1ec450c8fb3179928665b78bb92aaa2862505cb9d141514c62bf813d10da3dec40786b3065e14c45bf855117292f6e2bf813d24f12eee37d91f2975b588c2bf8577142d282e5d689f914a6469c5054bad977604f45d64bbb96962e2c8d38c24975b2eb4b14949916312eb619793811ef62e66612857718652e065c0855317052cc661885551845273e5288bcf188a2e7c4e78c22921f2ee43418bba90eb1bf42f3832107e50d76364839b10ea1b642c188570ade1ef448742f1941e2e3c41c8ba2857f0e4c58c422585e20e1c1bf838306ba08945b882bf05e72e2c161c13d14150afe9e78ba0844b0d741bf8383070e0bc417986fd16622f44112839b175e284c431813d0b060b0c80d422586ba0e0c1bf838705e22cc45e8839b06660eb437d89a925b62c9c5d682250d6e16fc15f8439262e2f6c2a342bf86fe0e0c1d68bad0d321bec8f9834f1d023a145e692f72602154c3b5422585e20dfc1c18387075a2cc41ae8bd107361bec5938bad0dfa2e648f9840f069e08942f38699057e3a14726864917992e66178837f07060e1c1d68b3106ba2f441cd86fb164e2eb496d89a9066610e45f28b9890a7214c2b64be58d9e151c2a68bdb8b06056c7bb4bad87061bec368937b1b722e661a78ba71d012ce60b5931696631bf41bf838706ba0e34431858305e223646128a53027a4da2431c56f0ada06448b888630a963ccc2a4823107de13d47a587098bce11942f1435d86fe2c645b1838316520e0c1bf838705e60bc4598838f065e4e044fc813d2c220eec0c887d30fa215bcac787bd1dce160c5a4835d0c921c22598cb4316422cf44f989cf16212c9e4d4916b0b1e16cc2898852939f04f49c048d3865a0e34a004785a36a28c23a4d5db0a71183e36790c32baa1532178c38706fe3e6c29b841d0816105c4698539164e576c429919d1eb6183a176c2f105da384a307d535051656440ce854d0e921ae430742f38dfa0bcc3c295352a72273c593d27714af14e4450c8a1135d273e17988d38a720dfc1c3838314ae08323c2c2f30f0a14e2454cd8517851e161bf83872bb60bcc24f8f9b0dfa14dc20e85d10816214c8ce878529ae1af44e78f5b0a99214e2b791711e751e161bf86fb070e0bcc7cd86d102fe1912307c5d10bba0a2c117958d2b2112a635c854c82ff3e6c36785370a723ce4861841d0816576c0bf863d1e7653fc2a642f38df6183c8f9849f11520e0c1bf83870cda183c3c288530df647cc24f851709520bcc6098be7164e290a254cbbd17522c9c50d42f391a60bcc1d68eb5071e294c5938bf285e712a428382f3144d234e37a91e90b5220bc2e38c2490a71bec8f986cf093e1b8c31e88a90a2e214c60f8bbd154e306c6098bdf0b7e141c35e8c251d660e3c1d68b4b049238c2429d1f310a62ea4513813d27022fca429c6cf0dc618f42a88a43027a2f0c5aa929d0f521ed442948a98df62042429caad186630a49858b548f0b1bec8f986cf093e2e6c5c58b71141616fc59c813d0d7a18f45d0832b172e29ec19e87a70f661c0c58c460f8cda0e1c1bf83830df6183c3c28b9b17162e7c50585bf0aa604f45c891cb0b1e295c2d9917116623c2c1a78d8c8f0b183c24f838707061e145288c23179e04f49c08c448f0b0e1c1c186fb10a6154c45488d30f0a4dfa454c5830b1e2f0c5218c33027a))) (q (ReplayFast.packedGroup 6 0x8961f88225141d1bf61be83728b47168c79945718aae154c56f40cb8196023a262c5810afa288a1dac191098a0ed418083092b210ed608781dd0ae2083c1da806f0e421bf22b8c10f03ba01bc2b88ca48dfb0e9c6524571893215c232cc395027a252a262c1910ae6131435d86590df9287e26f90668dfb0f0ca4983ac898b0644037810f098a15cc39080a501de563c37e8662943b0eb4a2b91f0898b1314390c4990ae51bf637e86790e424104a4445718b2215c2201c40329f1286604d82e31fed046608c851e942f1dac6224a13923241fc9e94a11851a5642483c4d1120e133247dc19111f528366bb840f0c89188631083ba94134a747be88aa8f770e343dd4a07aa2e4542502c6c51dad280e7cd8ba89403103c44049ffa9d22dfa4fdcf072b4927b6087909e93b31b0c31886d6939f04f45a549bb8c7e4d7a4dacc1f0cda2fea4a7ce011cb6097c714494d8c8a35da109c0ff042523ee47d83ba925b16dc9a4490f881e0c82444ca1b026e26523ddc7bb06bd218e1c6954e8f5731e40ba8d6e8efb0eec4da90208c6f253c4dd8137147d183e1f791eb1922578a305cb9b0cda2e12301c0350046055a1aec01b004e01bc1ae45a3a9fe4c5a2cfc18303b6072a2cdc69722f5164ea9a920e8b0f11a4b2445318da60d3a1f8c225211d0d760ab818e844b14c41128a1e85e33da4a3c4225873627ba109c4a309b23f720e5d5c7041106ce0d981372bd106ce4dc813d129905fe37d837f02fe0e1c8e591710b1e45ac37e854b0b663ccc2a486d11e1647ac23485e082ff0e0c1bf838702fe089414f81b30d7e1b440e582f104261bac2c3835d07e2182c4f68a09072652a4b0e859b140618bc3dc8a0087e31bac1d692b107e23e6ca74435d8b0e084c14f838306fe0e1c112817f03960bc4375835d161a27fc2bd94a886bb0d7448789ee86bb1bac1ae94a90aba28422c3c213053e0e0c1bf8387044a05fc0d981cb05e21b445e185870b46281a2c3c6eb0b0e2c54a54961d283e2e0a2c3c637270206b4b084213853e0e0c1bf8387044a05fc0d981cb05e21b441098b95178e30ac5ac8637071a28cc3dc8beb0c5e553a109c383070e161c1098a1e8b0f0e0c1bf8387044a05fc0e5829f05e2161c1098531141d084e0d9838306fe0e1c112817f0d7e072c14f82f10b0e084c2bd8637163a0cb44968bbf0a7214dc09895db0286052c76b95090c5a54d22c3c587143e2dd4596857b0dde52a22c3c3ad07e2283c4fe86ef295228cc3dc8a290aba494a1f8d63918ae4d541a842f185e2295461a8bd317462d942bd8a2c85e32cac1788b93178a2d5ca6291a70b0615bc29c819102622222178cb2b0dd60bc450e877d15b10bc63759639139e167c50641cb83661b4435f817f07060dfc1c38225053e161c17883f10c06072c50e85931419180e37586030aee154ca714603940a180c50a43f18dd615ec42088670fa6401430787ab0e0e160c2b7819107e2408ca71855316d51eae3758b2b164a538a307c6eb0af621043e9963929f62cac59288628b0f06cc1c1817f06fe0e1c11286bf0da20bc437594c50b0e281caee8b888b0f06cc1bf94c5070605fc1c382250d7e1b4417886eb0b0e577452285a3948227dc65b89d88b0f06cc1c1817f06fe0e1c11286bf0da20bc460a8c0f168a32dc55142f18f5628642c386ef05e1161e2c38a1f23662f022c3c5a30b0e28fa2d1c57b29c643342a99652836705fc1c1837f070e08942d181b314321bf430787ab948e2e545098c168c1f0bc437787ab0af621043e991b30c1e2f023d5ca0f147e1bbc2bb8553252e40a49f882310c5a4d7c52541b38b4605fc1c1837f070e08944fd81b30a7204c450b87ab146a28aa52cc38d16b128d62bd921b0ac24e144c64a17943e2f1c4cb857b0ac2486a0d9c38306fe0e1c11281b30ae6168c29c81430296057c29b81312a12499c1118a17143e2f1c5ba857b2709285e1c3837f142e1eae507901b0a621eaa516c6ef071a433250bc37f142e28ae5ca88d316b1285e1c183870af6505c0db80a710e20b524fdca55186a2e8c487c57b0c6f0cbc37794a68b4706cc2b7817f07060dfc1c38225053e168c31b890f13f6182c58d49fb8b0623624e7ca0d234e27ea487cbc515b21bac50e877d8af61c7c7b8939f0a7118de1c1837f070e05fc4e745a38dd60e0c1c382250dfa1df42d18bad0e3e3dc43b0890f2336285c3168bbd143604f429a863707ea08c42f4490f87061df42d1890f0aa62ef22d1c77d0b46285e1bf838316e1168e1b485a292cf04bc64b45a3921e1df41c183870b4615741978967142315ec9fc87b91421259e37582251ef5243e1c18bc30efb0dfc1c3877d121e15ec2bc85770c06281450187b9140215749d389ec921f06cc2b78583121e3fe49a7490f86fe2e423bec37f036615bc11285831e3e0afe1c782be83670dfc1c38225032228ac2c1815912ce06cc3be890f145a425c29c8b8b0aa62e42487c22512ce0e0c1bf8387036628ac0ac877d121e285c84b85530a722852487c38306fe08940bf838722e228ac0ac8967036606442c1856b0efa28d4375884110f24d6c36086fd0a9a14e48c88681174e154c2198b6b121e2bec8514a358dd62db419795dd14691df61c1837f070e1df251ac539176d1df63be853917591df630185392c5106ce1bf83871456) (q (ReplayFast.packedGroup 6 0x382620994189beb49dc31685e10902021c6884deda9ae063a510d4590aa6522a4f2c9e50ce228826f5d3d905b5372693b862d0bd2178c20e8d109b831aeca8785e29b7717042d14db981c603cc1074db5827a46ea592c0530a7511ee592847a9b5705fc16e44078a7214dc20388a09b1f15f4a4b4d8d8ffa14ea6c5d01923f240d26c4c19f025d106620c8145007136162bb94969ae71bac7cf4d6d86fe557a502c9f10b022cba0a8c12502a10956683952715b6095473a44c5940a13145ea4d6b84624fb26b3c3531d4d35961d48d0e9aab1ea49ff4d538a7204c40d84beb8b1e152a4d2c9a517d5350e24d86608e530cb419e85830e521e9a4d2c561134934f62a48f3b086a47aa1cbc55b072d0d7e1cd8ee7200a21342c18d2906bd34de46c8a370f7534a60c8856e96cf04f476b47078d92210438387b510f2160c1a283470e0a090c0ad868114512c7e36b90210d8a2cea4ffc6950d2e03da222c9ff163e27fc2228b6693ff27fc1c694e91675349e933829a9a4b34942c0857b17ad349651285791441348e0708f1c9a43348469184a30942354a691ce8909563552690cd571d3a12947454d1fa7c22f4e1188bd29a3b2f9c2b089a097a74e4c07548fd870e23f200dc01b17a52ee600d8bb892cf006c4b349af803626ba3fec01b0ff9287600d8a1c8b27006c2c9473f80361cfa1e5c01b07950e4600d83908a7f006c29f4c978036325a68dc01b2945346600d8fe480cb006c0324d17803655f2006c01b001903be00d80ee9a2b006ca294d138036587a688c01b235d329600d8ca490e7006c4394d0f803651a2686c01b2ab1342e00d958a99f7006c6f54cf9803654ba428c01b10a133de00d952899eb006c9c64ced803654221d4c01b07512fd600d8bf49977006ca2b4cb98036517a654c01b1975328600d91bc993b006c9604c8b80364b2a3f6c01b0fd9321600d924298fb006c7634c75803641ca62bc01b2349309e00d8f3496fb006c89540f7803603da01cc01b007128162bf857d144124de2bf8577144924c61dc8279061a4b0a353c6a724e5249e33f93aa923b4e442d4491196ee2df2481cdcf1341240613c866291fb19fc05e82dc91eb05fc37f48ef86fe315a474c28d2806093246dc01b0702068495b849b28bd235646a836f2b1d235633b8495045219942e2911e91a31bac5f948bd8036560401c48b187024772452c01b21710b2e13c82ca913319e437f420983b206e41044073880e14da015c11522ed006e01588fd00e6006c449c70d23e5224674a8e290bee3aa21cbc13b1b55057e6598ca104be332a00dc01b02bd091e33c866280e30ccc1238397068901be09b8ed6804f35e463a82611ae5006e00d889906a5006e44c889300e6006c038806f0632009c4488899840e01ca448c201029d223e6dd8d8880eb05dc0ba8d6a80e701d4039834c911b136c211478b8cfa3bea315d3170c4d14c61c695231db901ce039862a81db0cb4502407380ea062429c8073122103ae1c380ea80e701cc0fd815e81d702f433f82de81bb0e1c33e939480e703ac4988073027a2292039c5250036009c0ab80ed01ba0c9c039806f117a190c64344a9819201fa1aed10f117103ae2988075911a03ac03a835d1f36223a1aec15f06ba3e6c446407581d601d40988c2711250d76038835c80eb235407589312456160c03a8071262e1494441891d06ba01d403980270036055444c8d8f1af61e2c44885f70bea48b2075c8d5126203b4075807300e212a41d988b1119723bc6e048b181da03ac25483b301ba05bc104807100de0c640dc81c511ea01d4039854d0d7247c4458817519a60d0c65544a981d603740b7820900e201bc18c81b9038a04c447a807511b64e0446584a923e122c60388f871b7a0e4c474435d83f60d72446c02b11a223d4038806f1162223418c8131253a1ea43e983bb0726240a458c02b11a201c4037818f0262235448086c511ea01cc037832d1dae4bcca6588b091ab18ac07686e70c8223d407583b300e6235449b8927117a0e4c8fb4c7984d632d23c5c07500e64de49c4862d0f1531860308f6498af0a348e483770d7607ac83b919e98931af41b88fe694db1b0c3628a6c986b1aec35c8627250e5232613c06f00e2063a60ac6610cce0c0c7f34c0f881e58b25fbc2310abd2f969e1833d0d5a1acc9984bd3a9ae1ff25e2d05706912f062e1821d0bc52efe029808e9777192c72b4bb9814247ba5d6cc3126fe304a5d3c0df21c92e961508d3c8fd305fc16f40cb80aa087459280ca867f1e0409e833e8c3f12ac024843d07c61fa430f4ba3812e027469b4b9396120c445e84b8d86fe0dca5c1c64b11cd2dfe1888b0696eb1364251850b206202ba5b7c39b16e12c966d48b250c7e36a24d7c9af0a750ff6296804d07f92d5e2a98aa6964b2c9410e85bd2b512cae33f8364964f29343368a30964b11cc8538da908ce175c34d4b1d87d6103cac8849c962b137c2884b0da2a203d408c4a018c8628022cfc70b1bae1b3c2c7859f0a952bee2df859b0e252b7e68294790bcd2b6612684f9233d292e2bc93f693132dec2b18988948f1bac3778ba2948b19e42e6828b0cc529060ba90f4946b0dfc14690d4946715fc09e936a945b190c373487590ea28c42bd8bfe945713e4aa64a299e6652f2511c09921310fc60f1836d1951) (ReplayFast.packedGroup 6 0x3bdc6de832d1e0a577475ec9dd0c6229226decdbd14dd3aee13d862d1b1a3e6c5314e89a6f6298e7448a629c9b393451d857b182539362bb857f148537ae41c89f892231bb45af8911183d36f63188b5a9b1b10cca9a85bd293a26226b2c37f23e1349e1968b189a3736f40ba8cd298572fec2c08a3a984346d45aa4a4f8dd6293a608c1e320ed2fae20684d4949f1bb47648c21236a293a562cac30c624152561cac31589169e8df85a696f31bbc3768a7896b325d42ad8b4496a34d1c4f74b3f9b1a090259ecc1d0aa630aa591cb510aa62d1a4b6d3bf0a91256e4ad896c9497292c59f857d16892a6e5a985771691292e2bc8577167927de1c08cbb293d27c65ac8553169d27be4f8857b0b022cfa4eac9ef0afe2c8a4bfd2770c5a10cc61a93bb12fe1d124beca4b153615ec4ea495b9326256c129897c8c571b44219862a93e70df46b249f193e615e44fb49d793ae2cf42c089f493af15fc2be89f2934b275c2bf8ebc93131b4495a497f82d6346a13dc27b0c5d25962c78690926f2344918480f82d636ea294cdeb05ad0d462bf813d25150bc62948da284f709ec31685bd27d20bc493b867d2a721b4419fc01b0a7109ee19f827b0da6203c17892770da22d347c183ad088a0d446938ecb1c99203e178893706bf1a8c29b433f92ca080413d82f112ca203c19680b91f0626f44d2853902620cf43d387b110c20d7c19f496585e224dc38785370a724f44ae9944b0ae60494103814e926f203c13d82f10ec218b44bf8d2511a252a2407cb3704f70bc493b862d0c6a09ec4f885630cfa54d4a9c8a5712b109ee13d82f124ee2d3213dc93705e21b4c93b880f0ac62de47c18989132a25944e2897904f61b4429c95d30a6e0e341a883ad028a102c72692670071203e407893785e249dc5a6893704022de65ce89f108b6115431a82f10c5a25fc54e8a5f096e27724f8c63513e229ba5a6c5bd0da2574c29b840b28dd27c617889bd86d2368a4bfc5bd1dd124de31a82f10c5a16f47748a6f15663044a3e8a9d0d8a55dc2ae9412901f18d45378ecb150e591c53d47078ac615744de444da9de336c2268e9286c73a542268cdc85e316f4178836317be16f4178862d06c64fa4118870717522cdc549832d27c21e9c3d887a90f6621843e98f8907262fca383c5bd05e218b41b185bd27d208c459b8707144e2d349a3470787064ddc9bf870f25410d8e31693e9046218d475d934714dd0bc61788bdf05e218d4553433f96f22c3c77e897e85e30cfc178862d06c615f42ad85bd26fe26845ec86d10cf658b420d8beb22d64d7c0b584c5844633b21b1c36305e21d84468862d166e2ea4196870717e50cfe1b182f10ec2131459b8ae1067e08dc9a344c5901e16f493b862d126e1314b168f0d0836163c368946f10a5203e31688d110da27c44078231292a0fd479542f186c618b417885570c6a0cfa799cf3329013c961188f24867f18b4a5b8ed3067e15dc2be8d6914de4d1ca04823102764d7c33d81fb135935a65e180b916aa4ea45c8433f8db2215c40587a90b7a464433585e126be0fd41188d6885e3155c2de833f046252549af866b0cf63cd495e82f1122236d2799c2310d4e3c961fa94948a5f14bc3534db5958227e47aa8b40867f4d1c6da833f1d931bb45af49118d8a48c4a0486ed027a29321b1cec90aae18b47928b3712224f241b149118aae1e9c80282010da62f745f18add0172094c4884b4d84024dfa3b0cbef0cde2b821b1c557292a4d7c335867b06c608045a6436387ea0e142ab88d10dee1c7c3d887c50ec243a40988f670322080456e86d317ba02e41b189109e4b3b2431685571e6608c479249f191a228cc37b91e313e13c964688bef15c23c945134f338aae2344a4a935f07ea19ac33d84c50e3e1d84795d3cd144d3b267998ec904624d1c59b4ec9a96e3ccc1188f2b1d924d1c0fc89789b6b0fd41fb962d268e2d0219fc33f268e1acc5af8ac113f219bc2bf8db49e6718b4a4a935f0cf619ac7698f3d0c5a4d7c33d866b292a0fd476982011e653cf61fa8f3c867f4d1c19f89f89eab02a409e80029e7b1a9c79ac57f0afa28c2799cdcb0d4d3caea5b863514de277409e94089e531e9c3d98f6a8a5f1aac2974f258cde28ca791c27b2c8d1ad6362832d0276156c95245298a521ad2790cf7904a53c7e64b86228e0f0e4c3834f1d88162fd278bc6ef0dda2b22786c4092c593c2e05a84d09e0b2a9c3188c1a9def3bb431895789ddb30dc3368c029dd3105cb164c118dda30444684d898282362276fc70f1df13b6e33e8f509dab2714337896498731bac3768c389da71bac3768c409d9b579ca388c129d973b2c31a8bef16f609ec5704ecb9fd2297a764c13b0ab64eb2763d16b27a212724ebca990b02275a75ec57d13a93aee2ab8aa69d7318c457f4eb78c6230f2759ceb316af2d5c5564a639d0a298a759c6311852154c60d4e9d8cfa164a744c6311852292441c8c1a9c6300d40118fa10cfa38c2531ca63154d3a167358631183615dc6144e6b955a15dc5534dc99dbe297a550cc370cde2bfa531caad27be2772317c62f152618c45f6462f8c6a18bc558447b9542298a1e4c47b0bc90efe1df83c8975b15745d64d8d803e10746e4862d2a7249dc2f086b71b19392e09e89e4861709741854e31a4ee18b464e8d110bc1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c34286d710aa1ecc42b87a902f224744a581790d0a1b1402786d710ae1ea442a87b3123a52c42b0855b253a05cc8e98c169297156c94e817323a63e1c5c7491d809e22263628d550dad1a164ca81790ab62ef40bc8563140505e60bc8b5f02f21a144c98957009e1b1436a88550f66215c3d487230726271a392d3e1009e1c94391942d15911c9652e853114f11a1602786c50daa215c3d48179272e3d6c60f43c98cf61024a7c41798d0a25e40bc8685009e2ca45378ac10db64f9c4304179809e22241e486850db621843ed885f0e4a27e453783bd026e05e2309ca692b8a27320bcd41b04d605e21e4c685009e184c1e494b112d90f2648e86f5079236145a5491d8db6215c376897f1081184e342891d11121a145b1894b0c262c624a5d1ab256e1644a26491d809e1b6c42f882b12961bd43368b551682105c48e494b809e1b6c42b86ed1082252c9d98b40929715e45aa488996521a164448685009e1b1436a88570f52252cb1589ad1eda3dbe8da89b69edb4a747b2c13123b53d8e48f918f114d2226342804f0d8a1b5442b87a911123d8c42a87b3253e1c8c1c98a529ec74a7c4ee4ef78bba4d42342c685009e26544ac86c50daa21543d988570f52272c1c987238d8a4f84391825f28ed3b2ea168af28d0b1a147ad804f0d8a1b5442b87a9272e3bda342c6851eb61b145de94b11d952a0e54183df15013d86a168a809d6f03ac01588fc8d0b3d6c02786c50daa21843ed88570f521bb475b93970d0a347c4da8dcb23213ade369804f0d8a1b5442b87a9177a3adc7658f5f8cfa1c449724f5b809e3d5636286d51aab355442b4f3d936e57144a54f3b85ba4e8c16f4f33829a05146884f2ba3b6473c0a681452a823442792c2651ca13c3658c8b5b16c60e3c9de496d92f22c644b68b4a9ad31cbc8b5858f21ca3cea4b6c13b254d196632c8395136d2226444929c8d0b02e437686c5009e35a44b683df0cde3b543428aca9def4e9c612425395ae2f441298b709d9726541cb8b709d6f1bb4362804f1d6e0f7c75dc66f15ad3ae63368bb29d6f4e5c4c84e898882337a742c66d168136ee2bc861c8d0b0e34806424b8b6e1a141254b178ac62c5a687c0fb1a1d27de93b89f6962b16f46dd4105820a2c523fdc0fb0ff514fe017853e994338246504e318c7e52824c4c63f131123a61bf88e8930f045c4c34843806a210a704c5c11e192e8e04c8ba29beb15dc8d6475b85ca1d6a327c6ed0c9d1e8e2a987a29b1b03fc8674d1380ce3f5a685d2771a1510de020843687bf15dc1ef44e989d2401a50fc2e9143d343e0249146903b074440e4029805e00a23c6c63d0f19153e186854e886305dc218458b89ce162a61bc6792c311d360bb874c97f31bbc94b4ae38cea53b236ec6790db915c62b88ae297ef58d46894adda8ba343a564c38d159115c656e85710aba2bba5d6c67b0bc52d16027902a967f1b4c5d6497f96aa15dc5a5496d977a2d2c60f8af31e462e2a488c5570ac626da2c9c035086a52ea1e4c97f12ea4fbc5a2427baa1a25b2027c59316be1bb461b8b55079209ec3168dbd26f62d042bc866d009e38245a586d91e65164e488827b167e4dec2de804f186e49dc3168bf7173a02e4a9a867d0b264fa47188842922309ec59f937b0792013c7048c370c5a19ac488935f04624d1a5fbcc3704f60f240278e09167e4dec6e586f710821ec442b8ee3186e09ec1e4804f1c122cfc9bd8dcb0b7a18b45ab942d1b1a2fe42a98af8967f09ec1e4804f1c1230dc59f86ed0d8a09ec3168eb31bea4d1c5fb8ef69beb3a1475991909b6b1be437d82d6986f0f240fd804e89673adc55b43c984f63e6c13d83c90c5a528421984b3241252e2194c2c906510f267828dbd0d6a0f22615ca9d0c62300a5acceb914bd2cfe5598631186d28be5a5855b12f112de579936d1715013e25b8a2f009e3c142bf8ebc809f28bc369804f02a63c141a986591b26156c1e4c9c30c622562027ca2f0792013c13d862d1e0a3af46de91b50f622cfc3358ef7081e58b48e88df4967f3b4c37b4a2f84f64dec301827b0b7a4dec3168a2f065a3b4c5fc8b59167e27746c686f713d61ec4a164bf9954e26d437b87b127c250b411893e915e52d66aee8b3fa6f636345744a2f84f64dec3168b4b13f22d7c5a086ed0cda47845174a6380ae043c7e6497f96b2154c2b08972879312dc13d8e890792298a488c9b50aa630b43368bfe8db32d542a98b4a87930f24766804f12fe09ea1e4ca63167e013c13d862d0b7a10cc4c483c907ea244436286d892232d2c4fc8b4116be04f433686ed27811b669a386d90462215c4dd866b1222210259fc27b1c9a1ee443a4a2f94663c949e6404f84f6013c207862d2c5a170c2af867b1d762cfc13d804f0a263a22027c27b1f36013a436c86d147215f4517486d8afe16045fc404f809e180e79a8c2a809f013c25bcf9b04f512cea508989060e4052027c27b1d763b2c280860315d23b4c37b87b110da200443387b30b3252dc21d9231065a52649f09585072a013c51d8a310a5a12cc11ac48322d5013e8da813315e6244c5fd8565046a12dc0548817009e12d2301cd63169636d430193c522d53b2e7658ed315d248c4af28ed315d248c437b87b1236a2bcca168b569d972d545a593df13f13aee13d8ebb0c5a3e6c2898ed31b1a) (ReplayFast.packedGroup 6 0xd9437a80bb046a1df42bf838b17ee0892436c3130476094c03786a903f6275a189c23b0d521bb4027886d287e1c94189486d84761aa4129806f009e1c9443686b393f22d2c3598b3690db12dc9bd840f28ce2cac0fa86d7014e215c42a89f916962ca43b88ee7027a24f476b8f0d03220cac6b244b78dda3a1425b4725928e094a359c55726ed1aa612986a38a6e3e6c3514685969e15fc4fe4313a6ca40ac3548312896f52dc815431393fa57745a742538626094c11d941f12fd0c4e11d8b55096e094c11d86ed009e1b4c1898685205240ac4df855326f65182342c23b287d0c4e25b823b0db2013c11d8253096e2ca41898deb16950c4e36d88610fb6215c3d4867b16960c4c3598bd3067512dea0f8253847601bc12984b70d0a08ec36c4685809e08ec3768e85205112de027823b0a721bb40988e851b49094e5258f8313dd08ee11d804f0f42094c11b86c5065a3b5c342891d13b604f4552425384760cb402786c504a63b5c098868513d204f425b468580de07ec342823b04a61b1402786d710ae1ea443087db10aa1ecc3de872515aa50b454246858476094c362804f0dae0cb476b813110ae1ea405c8685285a2474436823b04a61b1402786d710ae1ea41968ed702621a14a1689da90db46d4552468595ee27a441c84b78a722bc2203c0a3013e4682129c4b704a608ec362806f009e0cb420393071dad12de362804f0dae215c3d482530476247443684b7236a26d4362804f0dae215c3d48a4f0c3912de11d8a4d04a701bc0fd867d0476094c362804f0dae215c43087db0f7a0e1c36987a104624f547af8b9a84a72f3411dc2530476507c25b804f127e013c34244b7928e08eca0f894504a612dc05c894b0cde50dc5658553275112de05c86c5009e1b5c42b87bd096d252e362804f0dae215c3de86ed096e0f7c5c8936d15f1251602782530476507c4b68685127f1b1436b88570f5246d4af58a528d0b57ac6124649a5321924ae842538476013c4a58253283e3aec37686c50dae215c3d4893f128a2ef21afc7b906bd094e4a58685009e1b1436b88570f7a52c4129468580de3e0c4a5804f1d761bb436286d710ae1ea44b783df0d0a2b4a4b7c6c50dae215c3d48ebb0dda1a14568494b8476013ca0f896d0d8a1b5c42b87a9129525b611d804f0d8a1b5c42b87a927c208c475b47858b6e1a0c9a4423b8d8a013c36b88570f521bb411d891d0c061874336878492c70cb45b3423b8476251e0fd806e84771bb4027823b12f6251c48e8a2127b618724a3c97b04761b14037804f01723e0c4b686d710ae1ef44b7894712c625dc573494795de4db44a3496f8d8a1b5c42b87bd0aa625bc5728977a6da2e024b7c6ed0cda36ea4b6c23b00de3e0c362804f0dda1b5c4bb88570aa6539c4c0423b92f608ec37686c5009e26f49ed896d23324ddc4b1866f13cd08ee0378f8312f602e40d4896f0dda05bc027823b130619bc9d48ac684771bb433689630c3a15e411d8b8892f71b4c4bd49839b9618724b1c6ed12c525be4c193fb0dda1b14027896e930701bc7c186ed0d8a013c36a885712ee3ae44c0c84107be15f45d8497b8cfa05fc85b49778dda2edc5d7866d0af240aa4b7ceb9233125b6027948b205525a620d803892c719b42be861c8f0b1e144da495f8da61912325ccd919c2192c65e495d820601fa4adcdd122da0b7a3a8c6452a691c8e7ca8a37282108ee3d086c50dae215c3d4929d00960cb442a87b30f7a3c8c1c688ab2c8e1c8c1a38121043208ec3a8813e9297286c8da8bbc880f5504b0a8406928b5714a1689d0927f278c8da8ad090c719ec9b095ce8d0b1b14a168a828c9b32741754313817a37d20bcd4f70add01be0bc806f062625dc2b1855b166a3e6c5a4431380de27140bc855b00de247460f406f82f201bc517806f062605e4027941f12e219b432689410b024d944bd464d8a723e6c29b896f081615746b48974862701bc0bc8313145d08d62c78b4f27ca08d45a34313862605e42b1806f009e507c7cd8b3b140a264c597431382f201bc1898a2e846b408442b883b046a1932189c04f02f201bc2b1856106263e6c29c8b3b02624214a588b0e86273e6c599406f8dda013c362806f123a1a1418986d710ae218c3378f3c90c71b1402786d710ae1ea449f91b512bd14ae36286ed20550c4e342891d00de1b143768179009e0c4c36b885710aa1ea477389b710c619bc30e852b2539218e4ae8969271e1a043418e3112c50c4e342891d02f20c4c4cb806f009e408442b87bd2962256a342c04f02f2247443186851289218e027894502f201bc48e855b0ac2218c4a386c5009e1b5c42a87b310ae1ea40bc94b11295251e05c8b88928b05e42ad891d00de1b140278ad10dae215c3d48f60910f24444d04313931e154c4c8406f862605e4027806f123a1b1436b88570f520cb43d0929d046219f47b786d3110e25144dd852726ba251a037c31302f2013c48e806f0d0b156c36286d710aa1ecc42b87a9065a3b5c94f817323a628fa037c55b0d8a2854196806e8627013c0bc868512da247436286d710c21f6c42b87bd0f520e1c9f0929d1a3e08c433e93d50626260c4c0898d0a56264e33693648627013c0bc868512da2474a5886c50dae21843ed88570f521bb4369929d1a3e0c4c336861d0a5615e44d8496d8d8a)) (q (ReplayFast.packedGroup 6 0x1bc1588d77138a0c8c369834f0c7e0c841fa8675196606b4a438f69129a0b946618057083e33b44c983e90d024e2c8b58583245a2f8a172cb8105ca1a9423d494d80de0c846bb81ad138a0c8c369834f07ea32cc4a786db10ae202c5c0894c835b01bc1588d77138a0c8c369834f0c7e19d419085bf2552102c0d68cc32a8a14e445087130712093e37f88530e2106b6037832108160ac46bb863f255232cc5c081ad12ee2d3442941ad99661b4c158806f1aee271436d88570f7a1ea4190841d257a0c8c1a785eb1c0238a40d68e5b1ab2085c4d2875b049d296e368887293e737f470f825f1ca12696190840b1aee4aa465d86008e270cd467042e58da6269436b88570f52202c389936505ca155c554447b934a4d9423d47138dea1c4c2ab8e4b21d125de369897d05ca4d942ae8aae929b269429789768e27296c3388a98856301bc33a85bf0e260ac44f9894c94632f642ae8bfe93e701bc19092bd1aee32cc369843b08de11cc1a789c5064632bc4d28b8114da40ac62a8c511896314c62389f318b1241e3388bff107228c2389c49507c21c4c32a84f3120d1e063c089ea93e70aac0b0494d8da6253403742b180de35dc19086d316d506b61d6806f06424af46598c5b1c0235647408abb044a2bdc15382b1015240a45a18b87253a06b48ca49c18aa627024b6c28b0db924466698e1f1cfe37f44b68160888b2a142224887910e24442ad8bde851f0a3c4f94ce19aee271431c4cd98e1e3b1a65ed43f16bd32ce3168d77009d2bde55d822515aa19c457b447b94e211ec30e4caf9aee0c842398323198531e6a968dfc906707544194bb7976e2b2a638c2691c3530d657c857715e52dfe5bf8ab4982f344435e4a61a08211fa4efc9df153e02a45304bfb859e32c412f8cc896ff2dfc5e74bd38812218a00cc3e700322462194c05b06512f1e2b0950697772fec3388af2976f19c45c24b23a0522c8c81549858ab626125d8cac10ce22d024b3c6bb12cd28365068320975f19d412c89c517812e0652f867115392db66bb832116d7104c3224b6984b6326a5b3c0f3034d2d1e3168b3f9102013a59dcb3b160d2cd61848b34967719c460442d98072048c2a5404180820b6259ac3b1226215ba4c9c993014622946a18038966349dc59844ff89fe1c4a599c55315e522ae59988aa96471b0c3628b2294b32e442bb8b8a8ef72db42bb8b6a8b4316842c2877a915322a452c4b338322563a598c8a50d792c8643f924a866353ec19887d30d021ef474b959096274b6c24a871286eb160c8e141e7aa1a47c40f3837496230dcc1d981e386e6078c1bc4b0fa3d643c43304af7aafe2b522e5c5cd0b95166e2e2859b246e199a56acad507360e4c5b44ad596220e3c5904ad3a75e134a2e5c8a50b96028c4c94ad18342126c2b94ac9984a4bdc60f4a59972a29645e3465581c2038c35045cb8d32229432d865501ce172a3cfc6c90e0a1e7c43d4a978dd63dd2545d61705ad214e2c78852950b2eac2ab8a83aca6537c1c783931625283e5078b8701522b3a14bc67722860a5c3304a79885a151a534cd1b1d0129763778ba0949f1c2c3724a3f9d6a339c2238eb0946f53fc57a4a2f984a154c61945cb8b96264c79f86a09383156c4e04a219662272250ac49922e528165838c3f173e30c45b08c2324d231124e6d0f1109526c62498fec8c97192c95c49aba9fe10e44e6854a886b10d461a497192e209244d5498d936226324c7c98f140a115c22e8e66940b332c2278cc6931f263c66649d389e2146a4c8c9d31322118422a845b19dd280e2e293b493fb47ac9768ddc93cf366c6cf84411b41278e99c8c8093b7369c9198d9c93ab31c412f8c7293a726444e98457089e340a4e9ccf308ba3b024e6c0f321c9271e5568507153926464c889c708a2114c68349c79a02116476c42e595162a544e9957f152d093e97c824f05ca39da130ce071c66098467447cd8f9a3a9a4e2d5a10aea56424d6c9ad195524fe49f8bee937f38a40ba8db28c274cb430949bd996210fc65745ef8bde17c42fa8e9a8bdf388c2f78e2e936f0c846768fec936326c465984571c6d26c622e844f195d26b671184471c4d265e0098662852f0c0c14b49938cc6199405288a493233b1475f845f19e1223e447932b194609946fb488f9c3631e46f4417182e2099444741719b0605c46db498f9c3a39c24c6ccb51c72114c72049839bca35041538e128c97260c132864a930739245dd8e5e9303115c2258e8692f732d471c84411c7925de8cd8aa8823313bc08c496fa0ba082a4a2c03f007a000a3e6d35319bd148629087cd08be114466a47cd99be114c747444d889a25123bec7cd0efa4d0c66d496d92da336c2218cd692db112c71d494b882e145a4a3c1130125251666f8ea3088e3a62309c6131d1924fe9828bf290db141c604477da66e10f466a4725822e1472354ce9b1c5e17d4756461399ba110474a45219d46336c22c8e8a88074dfc59f8bde86cb03ac47e82f72b690c4e0cf803884a703ac961935102ce087ca8c8d16847715745b985211dc901be11d8b5f04761aa403787250d6508d63418b5a80df21b433d83130dea08ec129806f0d521bb402786d326f6103c1b294670e4a081411a80bf06461e0c010805b04b20d3c36b8cc30c26215a11ac5130cf6100c34289d5081e) (q (ReplayFast.packedGroup 6 0xfd46598b4b16aa2c645d886ef0f450fce038802b05964aa433a8cb307be292c36c8bb123362d8a175c3210cea0e0497281a115a231844fb83c30e210b2e038802b16962d046c781fb12f100ae30e8071059601bc29982eb173a32cc362802b0c0e55e481542eb8cfa25441c381a107e614bc175461d80e20b2c299802b19661b1457480b916f240ac303caad0af22a72165ccb30da614cc30380710e2219d401592e50595181e65980710056181c165c6c50dae215c3de82ca8c0f19d41c2832103422b4463083c313ed16869248f1c8a6701c42828cb300561b1403886750dae215c3de92a906420fb4165cab7059629ea25bc321083a102c9548bf50b7e1c4a165d299059657421f6cedf070206845688c6119720fb450e44459f06268211dcf330a7500ae11d802a849f0f7c38841618cea3b7c222402b80e2093c1c392a1005619f403786d3096e0e1c1ee81f905be0b5c862913d02c112de33e8951070e068425b93a50a5f318468543df8e5e0f7a015c32100e2093c6bb89c5070e4a84015867d0da61c444a88f1902c10f7e4a88387142a1cfc686828705ad05861ee83db198500ae03883872542590c33e86d31ea201bc1a7802b12da35dc19089c529820584a618c9c849f32cc299824f285a18fc4be424f8a6614bc1278ae90d8a32cc78b8af307be2be2299c071049e1412297c24f00e2141405c424f8da635dc19089c5049e14bc1a78323195e330c7b4948700ae5934a8989b68a5f093c36980710a660c8465983850d8a1b5c42b87a90f7a202ca1686070a5e2ccc2d0460787ea2b945738ac715da4b7c098885b03223d9a2d0c6c50dae215c3d4942d10be20ac3de86470a5e15e45848acb0b42529494c95d1046632dc3cd452f920e2bbc2be852e849f1b4c0388533064216fc6bb89c5255219d465987130c3a181c127461d8c3a50b431fc7b110c24084517461d8da615c44b08415080a33da303c38115a206847b38c611972554c1df83c108e6330a299cd77138a0c8433a8edf069e0c8c6578cc3021e5932297d36515f914ae0388505840201ba25bc84324ee06841f982eb082a101464e91ab17ee32ec14481eb074e324a222cd770642104c2df89c50cea3e0c2829517299105861d6895b088a31e2015c34f1aee27141908675049e0e1c0b0895b198600ac36e424f869e35dc4e28323129d06b609e928d22061b52038c071196606b4301824f096e2d7a127c0710c0606b4659824f183e26d4295424f8d8a06b4659824f0dae215c3d491b5164d093e03881ad0c06093c659852e849f093c526452f8d8a258a127ccb30a5506b60d68cb3064201c44eb8b4b1aee093c31f8b5b0d8627e409e83f50a5e181c1588bb08a5f36949e194148a1304f429991b4835b1b14190824f082a19d403881ad19661b5c42b87a90f7a0cb428494390b520e0c1588a8b0c0e0bcc13c95d1184a46d4529424f849e01c4359424f8da635dc322832100e23da4a43824f05620ce4501424f80e218749ed8cb30d8a1b5c42b880b0f520c841fa84030a12093c2978eca8c3b19d40d68f5119661b1436b88570f5201c4284942d0b532bcc8da89ea8a132a9c8da89dc8a0b0d4caa28cc280e33e6c03843998c7e5252038c6a300e20b9411dccb3111101c611d8b41047632cc36d88570c3a19f40d686d3274a1a8c38c878100e221d491892830dda2e141588c0480e32f6465986db10ae1bd436288550f66217c415885d106a1ef433e83830da64e9420e8a8b014609e420585a90a0a1424038864718161e14ae88eed170a32ec9db407192120cb4ac28279053e3014339828d170a01c4889839910591e0611d86a317fd08ee38c86a30f022d5411d8b368f031c6448887810af208ec49b47818da606b4351861d0cfa0e0c9d2841d151632cc36d88570f7a290cb158780922332cc36d88570f7a187433e81ad07061b4c9d2841d151609e435187190cda1e0411d8bef051a2decae88bf28f0309e4616828d1722574461947198e322a4c2ae8a6f19661b1436b8719153a217c4158b7315251c663518aac8c3b1a8c4888cb30f02157459b855d1a4a2344362861d0dae279442b8ae10e3228c23c0c6a30f0224446598b550d8a1b5c42b87a9285a241c4bb491192222b046598f54922332cc3c0897d0d462ec4488497d8d8a4f2ca1649118db63e44488497792ee15744688d250c3a2af24bbc889157d062e0c58538922308dca1689ef2901241e5d8942d15f11e06351897d1966145c5c08aad152629bc2ae89c718be1872383c3832541181e76b8ecf065e2c62237c7071a390b965aa855d166d093e5dd89070f0106b6369806f035a093c0bf91cd0e22436a127c1ad053e01bc33a8d7706424aa436982b1075a0b940bf824f069e2714303846508de11cc20a891115162a0c14585530ab6327445480e502d625362c785488c0f0ac4a438f690672280c322424f835a05fc037832105621b4c20584130cea093a172c06f064206b41588d770b7e1b4c0b082e5290e3da419c946285cb06b40bf86d300de058419086751aee16fc954924908162a2c14582e5007111ee6e8916d05a90b9629c915329ad0ac661b805d0789058614f8d77064210ec2378473069e27147008e291d42058466e41ad80de0c8433a8d770b7e0ac40d68409083612541f08607182a16fc954946e835b) (ReplayFast.packedGroup 6 0x100c76f8ba9166e2fcc1c9862d1aee08c4426444586d22fc4316804f0cea54e44688d7688070e5c5f3862d06d22fc40278d7704622cdc2228403268d11161b4862d17e2013c6bb8231166e1c645138445268d0e5e1cb8bf2888b1584222439786d22fc481088570f520e5c11893e1166d0e5e47f8ba90e32289c1b48bf10d8200ac47e8b7b210a04c48ed8bdf072e240a47ec36917e200ac33d8719144e127c47f8ba92042217441a88571076202c360850f134216d42de85bf17da24fc5f780b90bf223f450982790ca5268638c8a2706d22fc4015867b0a1e2f9c8e785e717be0fd496f813b120707e44d048ff86d22fc4810885710c21f6c42a87b30f522a4c80f8b3690c71bdc9f9902a8e330da45f88719005608c443187a1166d218e1b48bf10e3200ac431862d06d22fc402786752a7223462df88ff0a72006c36894d090c70da45f8871917be20e45f388630c5a013c2df867523ca45aa431c36917e21c640158231027a0d043d88861163d1c661b48bf1283e2f7c2bf813d0e322fcc81088570f52202c874834107ea218a38cc36917e2507c0278719166d218e11888628e332f7c09e836917e2368c8e684028d2f16fc927837f051a467c12689b115ba32ecb0687190d2d213619695048e0745ac2c781bd297e16ca1b4cb3706d21c0c422c63d1e5d1c0e3818ba917da21142c186cf0a8e47ac2b6484597e60e4c19688448e071c0c481484596e61d82158c5bf29820a34190822905611c0e1b48bf3166e211442683930e0521361969271175214e40989400908b2cdc5f9836917be04ec9e787028ec31b241a294d910991c0e9388ba886d31c0c1a6870d06d22b84393c17f25411c0e1b48ae102fe19f45b58bed166e0cb45f9834b15262ea438187b50e4e1edc3d487bd10fe1f5419d938f04621a0449f93d514222dea1b4cb3717e60da44d0834b15262ea4188823727e90da65b58b3702de0da43d88b8517be21143b08be704020d323b0c29f11a215dc37b87610ce216fc33b8bd8908b2e1459b83690f4e1ecc3d688350f1e05bc3678b6b17da2fcc364832d144e054ca078ba90e1a2a4c124823716ea0d141c58bed166e2a4c1248bf30dc618b43c2827517de2ebc4224b8582de2dac5bcc6cf0a6e14e420589ab0cd10da69cb929d06d22f7a5bac32d04922f14a164b7384922a4a5b5c6cd0c7a2cdc37186cd17e61be438695a3175208c4a208dc5169f160c0ad854a969b0924139d42d062209ca5a1c63d2b0d1e4e1cd8792856b0c4415a4b33a3f63bca1c4cbad00550ad611b82b5216a53d20e2c1c507112cae0878f1895ab3a047538e291cb6099c5324a0f94ca2aec1128c6301522b545a18a0f0f762ed2593c23f047a00e2592c94500fd2c4e65d837a8e37088438d4afd916a03ec3958a410ec636bc9748d6e84d309a457e8cfd04ce32c257ec27104ca38fa134ce6f199209a470c4afba9d62bec13882691c2d2bee662826719592bde08493d895df099c55a4aed8df213524efc26313bd1d6e10b875b04be57e2573c5f104ce2ac2572c6fb0df20c8c82887ed05b92b4e31e93e8958f027c05284d0957f013c8ea4abda3921aec1264aa38cf6496220cc0bd0ed2476cb0a841892ab1c3c85849538a262faa2adc9530ac2156c551495392a6154c4aa4aaf950a52ac64a4a1981fa286254cd4d724492a1626c84a11f15143621e850c94ff1d547e584e718da02c2538caf306222ef2532d05514fd292e671844319c928c607a906a8f5736643d5817702e632324dbc9b7039128be828868a93ef099c66649f1985e4bf2350c4f30d41105e20b95ce93cf19d44c249e59c46139c71545ab811a16ac59249e39b921c7a4f0c0bd0ed1275ea9a8039047e32824e3c67d047e10749d249c19ba2133a4dbc1d90d1526a652b840b0a6d269624a8ae2932719d476f49858b7e265a327c5b70c9d25f620b886292ef16fc1f0423b8ba208ea185c21d061525b675d8bcc92c73dcc0db4961986215dc6114951978615dc5de493795a6145a488c9e713c5241e61885791811124e249955c90db30c44368bf091b727fc31148d593fe485245ec28b0c39104605d8411165521d614588fc8cc327fc00744ff89fe198230ed5190c39217e4e0947a8cef19dc589485b892a4ada429cbc7130a2e22407c1a111b605360a68c610a751e8e24a87488f3726a42c7925d10a51e0619683932a090dd61ba8e048b2312542c888e88e330a348cb8ad9240e0ea234bc28d11161a5c58847138dd63bc2359c32f1a4d173619a85cc8c7305fc1c445cd8b9a18e2125c6cb0495116633a84588ce7515467a42af8dea0aba31fc5bd101d187695688bc8b2323548e1445981ea2bea21bc459086d14ce196832f14c90916122879a8a571b145a743df8cf20f7a25bc0ff16e90fce2c884990ad90bae5648557127d0b961678bfb193d0b2e36b902128c9093e09e8b2682c3535c56f40718ce22c22015ccb3005601c429782eb0a5601c603882cb0cea32cc015832102c212dc1728efb25521b4c12742e588262ec45a08b5505ca2c642bc89e085d72d045aa8b630af24d920b0c071059612dc01586d302c20da46598a71210a2992165c02b05d614bc1658a4b19660fca297ce8516bd0fce9b28ec913e240a2175c2cb00e21b4c1f982eb0e221e2a175c6d300e200ac16582eb0642)))) (q (q (ReplayFast.packedGroup 6 0x22ea020ce151bca010481f8f4c815f3f2c45d4081822e389c71580af0101041e24981171c4e03e490f8660820b38ac057c59d1c51020608b8e271c56137424980811c4604246a0810f022a32ac70a803d015e3894251836f096e0c3c82940af821e32ac01e81151c2a02bc08b8e2709ba124c07c81050a16414c4028cc30e7221a414f82a30569041608a8e15021e32ac04b806d022e389c26e849301f2038c06f849f095603447108e1307d60b8c24e8647020a1e547fd879920121d0497188b903a236cc0b7950b1ba5041615182e300da09fc9028215002e379468b8897143207440ea8dd3025236ca068c49f095628ac1f58e20815f38bc3b4809700da045c71384dd092603e406f82e9020a201c4019009105a288c08781d51ba632ac6d988b90252185a020ccab198601046f24081822e389c71584dd010215dc71283ef091e3504083810b1956385417482e3015e38bc70988071456402405a84c10f9e388466180d0891f38ac08b8e2709ba123c39e8809015e1da2247ce2b0102123c2bb8e25022e389c26e876907de124c17482e3015e38bc70988071456402424f88b5061e21a22bbc1171c4e13742bb8807100a40243fb868b0ed3045470a468b8926045c71382e91c5e04246a08c951c4206742478661924222d22bbc493022e389c07c850b09463504085966f1c290206040855b82123502057c493022e59bc7134081822e389c71584dd01f2025c0408db300d2075406c4081812e045c7138e2b09ba124c07c80e301c2036c0878ef519563854033803d0aee288c0ae8dd31c3e02bc7d58080815f04a4655803d1c2a124c08b8e2701f224842d388b90e5a1cd439c8809015e04142ad45a782de54322bbc03d0926045c71380f90e56200c040850b020a24842adc4ab1c5e0674710436f995600f40338e15012e045c71384dd092603e407084a3096e142c829829f0546200c6618e131446057491b8dd306de387a249c1171c4e38a422e848f821e32aa1bac5411c450bfe93a8f4d053e0a8c6f282b58f9e384a057c0af015a0a8c0d4924d1c25094e5e090a484a30bfc128848f04a60ad44a842ff9c9a094c14f825101722962128ce4d1b96094c14f82ff1b9625fc247825306ea25445cc8e6b11563e34128437592fe372c24782530ef6156c249825126320dd2249cb950aee2e3a15ac493056a39aa247cdcb0d163934129829f05fe1da437c85a7092a1b4424745a78cc2013c345825326f6211c54d8bdd268e08dc2d348479c9a094c14f82ff0cc229645cc897f1e4240823b4ce4d070a42c2345ce6b1c9a094c14f82ff14b22e6433082530d1630a4318902110ae1ea4a7a468b973219842bb8c1b196e25fa330c9611c9a0e1438690b11b95169e55585771549156e53b857714e9124e60f85771859123e2e28c148833068447d4313871a0d12129c25318690bfe42d80b884a739340188dca83ff188c31384fd20c9059e33c838705be439c05b88bc81d708c4659401980da027400c403182ce03ac2df825329ae00c40ff838721b61b3c388425384a616fc92792a9164e21d401c42538812124a0b3c9e1070e03ac0ff90db0062059c38841ff81d64aa41c390db006202f433e8f110dba4b141438c5682cf0e1c05e81c901d64aa42df8167025a45e2075c0eb03f649ec01889e11d6e02f41c39531164d03ae05e876901d60e1c33e8f11017a19f426880eb158e07fc27b80311462094a0ffc1ff03e20e1c33e86ff0b5e54648d58b2725b103ae01880eb0e2258f2075c03129aa0bfc704927b01d6059a17fc0310c864dcc77b8eb682cf00c45938eb681d700c405e8387033e54640e4898703be049c36793510d161af42eb80ea806302f41c381670832123c11f823d0bba07e418981c9006200d497a4031870e02f40188167091e08fc11e84190bba55749a884ed03de343496181fd01ee0c4c0e4813106060bfc180820103f2174c118862d0cfa00e40938123028a3be4a8c892729ae4ed41ed85830d7e156c33085a71d5119865b08a211195169e916885e8ab7285c56486d7120a215c98087a927362d4a189c7690625123e075867d22b510660b38031017a0e1c33e95351c12275c20c801f108e1bfc1e7885082cf029406d80e90402059a20cc67d0832456c961441983f248d40fe80bd1c12275c100823f2a6a00c41c3867d0572123c07a830105fe42c449383db1bc6059c20c819f2a3207242c18fbf0ab64e644d188cb14dd156e28084b9126e4dec55a8a6d009e156c2d3902714d5059e0b3955d081e147a247d53307862142018c0bd070e19f486d92a90cc200c48ad81fd03de4b0c14380f7091e4b143508ddc8cc319f48ad81fd03de03ac96185dd050e557468c935080634aa42df867d22b607f40f792c31362198401894bc9263545c29448fb91de46aa1a2c3450262406c3d387a9200a1f4c4989112868b02f41c388fb039109161a295d10b0a09124b1c57b026e258c94f49cd8ce21c7a3ddc1910f7526c689389fe8e8f043c3a34991939a26424d0c6cb0d8e2d92468ca3f11a2292a49fce411ce20994680435786ae364a481ca9f046e2baa47fc0212b7523f604d913691a311742258eae909b3444b164719823e20722b0d02b00e301c4605443589fe15b2201c6d317a600aa1cbc43527690da61b48bf1072e013c33a8719144e) (q (ReplayFast.packedGroup 6 0x1841f4841f035e374c02080391a22023c018831b0a7e06747178e29042a011c29f8de51c52010419280f101ea0bdc17d8029229e384c70f884506b615c45bb823714f9011e6558de5093e034470a8cc314e6011c39a8d411012131c8418e26863738a41f480410bba38b4b268cab08c20c6c6f18a8d151e154c3738a9486370c9407a82fd0fe106be04f806107d2107c33d80a1024a34440bec12503722b7a04fc13101a2149418d8e271c523e6c0be8db3091e12dc6558103013e26740a48a250aca204c40b87550e62438c45c95c1229206ba04fc40d1c4614dc1f4831b1c4e12dc65581031c523e6c0be8db3091e0344020859d1c5613ec0ef94ff1e9605646e990e31e8a1cc445c95c11a82379404f81c30436295c105415980c202840dc81251952056225bcf9b092701045df448f8082113c22e8e2119560184047417d9f3638a418d8e270082123c22d845d1c5a32ac0be85aa891f38a418d8e27081a388c7cd80d10a8238ac2ce817b1339109e7a48caa881b38a418d8e270886136c2108f9b01a2010493b8fbf1b6615242cb859501ee0b847a48cab02061d0c9a581d31ba6387c0dc8159074e44421f8d0e31b650f76af684a107ca4c94396431b863614da1b7c04107b90c6e18d804106de0f76276851c86df0dbc2388cab063601044128e231c52389406883d583d20ec62138d4086eb57fc2b3436f8a2e0c6e020831b1c4613bca10436da1c6374a18dce2901a214dc263840d097235047128f4903d232aa187d34b1b6507a6225817387ce138499a88b881a307a40688e2702e616b47158e2902de3c0c710831b08ea11ac7168e232ada1fac3f09041246a35ecaad8de482e705cc8208d7a86070c0c70942bd8a6e054a0b9c16f026238a40b98db31e5a01040ed931f057a54340e442bd8f2e0af2083ccbf215e1e0a068c10702de431406842bd99560af46bd89bf00b2411a068c107057a35ec02c81c3195603441b685371e4d03460838041061e03446bd430f82de109c0e18fa909960c3c169436d937e32aa174c2fd09f2428215ec0d11955041e0838e2102de01043ae81e9995607a4714429988be0da2108c2111d9a3cc4510417781fe353c056410782de0104083843b08a6024c65541079a8212ac1fa850102ee0a6408380e722760ba4819410785c632ac03384ab02de44ec083829f222a1cf44048f8b0b320af4517430f83b626fa15ec3d507ba0a7c88a87371c3e0b8c18782ed057a1bfa187ce1f01fe025c0b7830e820f05bc89d8e1f05c632ac03380ff012e010408381a91da21cdc19282e1061f20b40e981cf1b660576a868dd2820f05bc89d8e1f05c632ac03384ab01fe025c020830f100a200c3fb832505c20bdc17e882d02ba384c71781cf1c562e0c0838dd2861f3e2c2cc896e85d3387c05080a3014a58cc6e98e13099e0d6c46f429982ee32ac70a8d4105d212ac39d87f9100e21a47a6896b053e0a8c6f28e2f1c26087c3e78303053238943238e0e85d332ac1fa816f201222d466180d11af6017c97a8d7b024626fa0bbcd41095601240bb801d00aa014c6f28d7b05d20c3c70a95c91e9a011c39d801711350c3e255804905c60c3c3f184010a5a38a218dc16f01010c3e25580ff02de1cec4038ed10a1606a40d585990636374a057c0af0fbd0ba60b78041012611b471488c31c4505de0b7817685c7137c26e8e2f19f638aa0bbc0411f99048625586148103024c020c041010103460bb8e288083045c71380411c4203440878cab2bda1cac7e587550fba22ec71185411b66042e8718dd30ad6325471240d1821e010471081171c4e32ac0688e2301c6037c0708c751a8212ac08540d18a8226fa020c1171c4e034406b80d509be136c7178e23033a15047148db3021e010435d86b9092603e407180df01c2036c6558c75190a350470a8de3007a29049948121053e0a8c6e98c491c250346714810f195603440f4c9bf02ee3efc6bd40d181a232ac020849301c6037c0708c751a8222e4395875503d236cc8718dd307e20db40fe83b083d3010409581e90406434a068c49301c6038406d8e1f021235040878c851956385417380d1039e074c6e98db30a82388c2d388b90e563f2c9e981078ad63892068ccab007a385404b849301f2418c18789208083156c0878cab1c52020408b8e270082388406889bf11860dd2068c0411c42034406d80e3010203846428e15021e32ac7148493022e389c45c92750e561cd414f82ab05461f744048de51c26420c8c98e2f0c8e19744738e248083034406d80e3010203846428e15021e32ac7148493022e389c02088b924ea1cd414f82ab054620246f28e132106464c71785dd0cba041c140c4d91c49010606880db01c602040708c85021e32ac71481171c4e26fc0bb8d7b0246150c2a090c90ffa010471140d181b6038c04080e1190a38540878cab012e019c2c18493022e389c07c849f094612b425784ab1c4a3884ac9856b0c8e374c0688e2f09be0ba414088b90e561fd4416868f0d1a073ca064281821e32ac714816f137e05dc5d38d7a81a3127c04081171c4e128c71284ab1c4215ac6e995930c8e036c07180e1190a38540878cab0926034432b8e1305c60a8c15a82810f2a1e448048d8d0cc20c3e2ee8cc2856b0d641ad8e1f07862cd2085c1171c4e03e428688071fe6) (ReplayFast.packedGroup 6 0x3643c884eb24160c0c71740d78012011c2b58e250a6e054c0048e21000216642d681871c4e2abc655403d807a002429b403d808e00f46a080d702a236ca06bc15b08422534000403d8842000401e8e271f7e16b42a4403d9c520024710843f008e00042cc84db064a03fc45b850a8013002401e40858082409201ec0010b1e4ec2004c0091956119c7a44009851e011c0048e2728f2507c23184ef0082146a004c0091a8200f471480010b32034470184dd0b1e38aa004ce29008e0344020941d084a21bc260849f1c4e389426c829d1956040c22e80d7100e201480487f72b8201fc0428de500123ff416084871bc60674325429d80c20104233808e851f011c000859901a2010408d8123024a36cc6e98069013207341478d41084a21bc713829d02c61d7c40480d72c9a32aa06bc04710de389c02084251c5200042cc810308ba035a14ec4c11c4a1364068843b08ce11946558e2d0206035c4038803201220b404282e10636534a147c1231b6604946e983e901a20a3c21d846706ba32aa147c1231b6604946e981cd024e046c71480d102c63d143988f49195622e422e84610503389c71684ef1e8509f602380010b32034419295ed20b23e2a0dfc4571c5106e62258e2881af127c26082810a15033670987fb1c2902b6713809f195500a60688028813f11747144047808e022e7df8db2808f06a406881b91ba600a60e6827c8003034402080290876000406b8e21008e027c0d481bf093e12f46a08049038632ac235808b1c4636cc06680ad0e761cdc3ac8a7f21c638ac105c56b1ba50336014800101a210ec04f81a9037e127c02384bd1a82035c7108049038632ac2358e231c5201040458db3019a4bec3f781b91e8a0db20e1c8b901f645120dfc00106de011a04fc0470002010404f84bd0849027e020809f02174094655409f9a82027c0928dd3005210ec06888b90e561d5409183f0813f000402384ed0052027c682843b1a82034445c872d0e7201046f2851d093e49d47a6829f1306385482f87ec808f011c0858d4082a3048cb2840478082011c04580d7005232ac7108e2507ca10ec06880fb094a4cfa085c1c300b2027c79380479c4a0004014843b01a20104023846908ea38a47118cab021605cc6a08425093e284a023ce2501ae3884014843b1c52011c02c805300be35046558c652679011e6d98e25000200a421d80d1008e11ac71193d30fde3d148718dd303720344014843b000211ac71193d30fde3d148718dd3013e061c0a840479b66389406b8e21005210ec04f80d11956010c08581550e561d54871804682ab32ac06880831172378c6328ffd1a81042e06b8e2101a206a468781c31a81035e00080290876034423884631956388c06b8db3021638940b993d31a821fbc4378f45037e0db2085ccab1c4638a414e836e81af027c1ad4001813e042c710806102aa49dc6d98e27041638ac0858e21005210ec06880011c46035c2398cab1f8e3d148718dd30ad638945098173093e0ec206bcdb30002298401440018052389c0858e2100020a3c21d80d101ae033426f84db09b2140c1718e2f1c46389470a846508ce38b46f18cab134e1cb439987390f4a0bfc18a8fd91a8100060858e211c4e00a404f835b1b66000426d84d91c4638942328467014a0b8c6f18aac86b701840aac12302a900060858e2100c2027c1478e23000207346e981b922690a3e1058e2b03be042c71080611c4e00a4068804107d2119c27d8cab24ee040c07b82e12696374c09281b922d244441478038800338a4713802908760344000829b0e5641044ae8caa85373f2c3aa8423002a058a105c09f041636cc091810b1c4201840aac17b02a9082e71384dd1c521674014820b19560d6c14d420b82b6160c0858e21041600a214dc43b05350d6e0ea881b0b110a6e08184dd0b3a41ea105c4670a91042e713810b1c561374714859d01a2010414d8db306b607546e981b903b2082c2c48187103e32ac80495ec86b7042c7158e291c4e0a6c6d984dd0b3a03440e8936f21c50a6e020817b03b6022c105829b1955042e820804100520fd41ad8db31c4e034465595ed0e561d543ee810a86b7022cb0143258082127c25584251a810c6e8168c64853703440d481c31d86350210ac32d1e524a72014c029092638847148cab035f115c1b4417d977e32aa023d1351ba500a60d780291c46027c0688e29042a32ac225829b008e3d1414e8e2709b6040c0be87f30e6a22e4b2b8d4082fb127c0d780291c46018404f80d127a6108c712800923ce12fc676807f1a82170c396817d0e72374c05690e303523c9c6d9429d81a2131c25c8d4103d2389214dc0291c46027c068955307d60f54712421580c2010404741af8052388c04f80d1024604947b48db31ba6438c7a28e29084e011e39880d108963f1c45c8e27098e3502014c061013e0fa420f849f035e374c01494790066046c09381231b664edc0e683e901a247ac21c90f113fa389407a84d721c61d5c3b287f7033212241ac829d257100a604f806107d2107c93d809f00c20fa420f8031005246240234141a572267a023c0410282555c019809f00c20fa420f803101a2011c2e885bf0b7a319405c829b23d643c495c8956808f01841f4841f0cf6535c2f1860d033a2c3c71786cf1c520bac50b4029813e))) (q (ReplayFast.packedGroup 6 0x35ec0d584310156035c7104045808a0594235808482cb011427a80011af6389c00581a90356374c0568db302a203fc26e80cc82430fbc27a8f4b0ad6152a045c0412015011671480011c460114710808b1c4e110c09040459c4638a4022808d1b6600046bd843f02ae04840aed0c11c55023671480011af603440208181011a015c710853d2ca901167118e29000235ec068843b0242140404584751c4238b429680451b6606040b28e2b2ada1fac7db8f5702b905960c089871e6214f459f89b8808b388c1f180011af603446298157008a4bec06a83670eae1f841fe40458a5a01143f587ef0fc2205c1fc85650af212c44134157910a3d1cab641219c4638a40008d7b01a2389c00580ff035206ac6e980ad1b6615ac715859d024105462b58e2a8243136c53f907a815b15ac79b91d71e5902160008d7b1c52010404284b91c4214b425d83ef09ea3d2c24180ad1c56152c2b7851f021604a40f08f110b6206040de82f50395042e65580fb002d02b60008d7b01a215042b58db31ba60734411408589ea146a03ecd3f2bf6118c2348880802f38a471280011af632ac01f80d1002e3e647134059995638a471380011af6034401f8f98802f38a4655804109da005c28e84ed000235ec01f80d10082127c25e84b909763504710845700fe070c395872d035206ac3e387550e72374c4428bb9222236cc17083b722b60f0c8b88e151c3e0d6417f81d707461c0471740179c5232ac00b8513097206bc71040178b3238a40008d7b195600fc068801700fa1cac39887551036205c4428db300b2484c71040598b3232ac2c180a5000235ec01f80d1008205941e68e2d08c6388c4f284e90b1238bc0eb90bf1c3d005e6558041002e05941e68de318ca118c1948e231a82021402c8dd2802f166471480011af600fc0688e2108ae14b4ad94015abfa01fa005c0d1002a042c03181511956002c70a80171bc624ac14f8156802f00542ee810a80170544056815102420a7c65580150216018c0008d7b002e047c6e980a1023a36cc005811b1c4e03fc02280d10082070c45c84a320123894676856b043e38ac70984dd05d245547178e1f03ae23f20a8c0150216018c00b800102a235ea085c0011af600540858057002e054608e90131b65042e0858121995603440568876802f00540008d7b008a034409083eb01ae005c65581c3117221dc24f872d1f6e04fc29281510216018c20f85dd08fd05460008d7b008a034400a812101ae005c6558877053e070c24f93bf0216018c2eb81511c2a055e15190431c25054633a80412a85042e14f80a70082042c91e8982802f0054020900b002d04961f58d2c802f389c00a8e290242035c0008d7b008a0344092849f002e04fc3a587530ec620640a88e2b0b3a15920a8c3eb000235ec2b5919d1ba64ba40e783b51c3d005e71380ff024200541f58e2309b6049424f80570a4a107c23981511c5a00046bd8e290a4e12b42578e271c46136c00a8e290242035c05280ff01a201046298511100e20147f988151ff610a444685690bd617bc2f685f3002e013c27c8d4d01de213c3238e131c3e0cbc176828282a3149471480d1008216642ce8e2b0722077c2b582e10422374c0c0830e824b389c71184db002a048406b80011af601140bb41219c52005471380011af6011406880411c4a128c0908cab024a10ecb264125802a03440008d7b008a389c7148e25094604846558041230a402c711412188ba070a00ace271c4200542278e28802b389c71080d1000235ec7148ed10e761d3c07f852d21fa005409040ab814a034445c856b0156374a085ccab1bca034470a8cc32969036600085390082000406c84c1145a38a48c3810b024a06ec2b741258082130493683eb0cfa461c05280d10ad646746e9873f29820a1c3ff8e130dba0ad40fc88531315042e260805d1042472a06cc53923cd035e21d83eb0082035c06c83cd1c4d0366280843b00025a4405640d78876010425c964d0159033604b80011af60344020811d03aa3f041708bb8815700046bd81ab023e1cac39687630e7206540008d7b035601040e881cf1c56387c27b8c8b18fa0332045c3eb00ae11c46b0408589ce13b42cc80a5000235ec0688041014e01140ec8bb91c520b8404280c903ae075470f8db3060203bc63e81291c263854151808b015606a40d38359212a32ac2258b250e561e447e5911d2079022e714873b1fe655b404540859c52025c27680a50082021407e8e15001a1fb463e8e2f1c3e1c042c5808b85de3882042c4e700da036202cc0011af616640d58047800235ec08f84e71039010eab6819321f900f624f84a3083e01746a04009abda41645424001811600f471180091c42011c0688001006a049c0928dd300b20214655804301ae389c085910f02a9042e27784691e85035e0428cab000204946e980091c42034488795ec80b3049c01a803d1c4600247108e290876113c22a8280800300247108e290082000421d845702f9000602c8dd31c5200042cc80d10082438c3af8f4510321cc42b285250216011c06888b92ca2350202cc0690012388402380d71c56075429b8153030e32ac02c8e2709ba09f202cc04722d2002429b8153030e32ac1ac803d1c4601042778bb902ae0b84000859901a2016402f8d411bca025c45c80fb0e56) (q (ReplayFast.packedGroup 6 0x4252023ce23195606e40008d7b007e002c00a80171c4a388c1f3806d013a03440b993d3091635043f981bb0e6a374c0418a89023e040438a8e15046645646f2805b1bcd002e00580291c4610ec04689ac801700540d4800b1a82389c01480670206011a033c0171c4a388c9e987f30e6a00540d4800b1a8200a40008d7b01a22a24023d0bd195500560148e23002e38940008d7b01a2011c71380671e5a32ac4d6803f02060052033c0471c4e00a40ed8e23002e3894020859900ce06040838d4101fe128c78a843b0119019e0238e27002e389471184e1195626b40044047808e005c8b540478052005c7128e2307ce00046bd80d100823cb4655803f1c5207a42258d4127a6122c43787ef0fc2388440b90cb0a5a127c2b393d90055002600b8e25000235ec068803f0206002403f8e210e6a2024285849f094620a46a040298052005c7128e23008e1d5c3fb8918808f005c7128e231b6600a403393d308760f9c2708047000235ec08e806d013a034402080b121c657bc7158dd31c3e427c6f2804b00a2121c3fc87170432403c709405180820284613801700a1019e0008d7b023a005c71283e709c2034402087eb0fde1fdc7a284870162438caf78e2b1ba6387c0508c2700a3403c95c40479b66388c00b8e25000235ec0688cab007e011c02893d2808f32ac0dc8e22805300046bd8db3002e389471184e101a2127c0148e21094a35040238cab2576013489280518fde1fcc7a2873509520d9a023c0011af6047400b8e2509c203440288cbf104206a46e98e29039a10fc87e829b0e9500a66d980291c4e127c7118041008e35040338cab08e2274c2a44067802e389406881e91c51011e6d980291c4e005c7128e2309c200046bd80d110de06ec6e981cd008e38547838cab007e0404714844b00fe0a6c395404790de01746f391588053127c00b8e25094612846a08e2100ba20a441081a90052374a022c4611c51010e08f8dd2807737446a0401f81e2389c655810300ce010401d8e1f03a6007c17187ed2d16384a00fc0d1003d00ee0688c7d003f378c4ac4017800201146a0801700a2010c00f8e210982119c092401f80d206a400b801f1ba600ec71580011af6047c0228d411c52034487e80470e9501a60228d41002e014401d8e2b1c5200046bd80d10082030425e84c11c4e3884227859d0a5a15940008d7b1026011e3aa8885015d010e0228d41002e014471480011af6010471180430182127c25e84c11c4e02ac7104043807638ac7148e23000235ec00f8dd3023e01146a080d10352010c06c8e20802f00ec715801f1ba601146a08e29090601046558017010a04047138e1509da12f403e83291c46112c03481a92bea011a034c0011af60344437802b1c4214b41ba956c807700046bd80451a8238a406880410076127c25e84c10986389c71080ad017a01a465595ed0e5a1f848658e2303be0b4c2a0818e80d300ec0228d410982388425e8e27093e38a40008d7b00d202ac71140afa17a36ca034c03b008a350405680bb017a130425e84c3003e374c1f780af1c4238a4713844f093e026402081df05a606046d98069039a17a42368ddf1922385450f8e2e815f00ec0228d41015a02f40008d7b1c521304710852d097a389c227853d0986010416890171c5a077c16985af0dd206041b48c230e8a3aca056c0011af638a40228d4100761304710852d009a12f4713844f093e007c6e9811f01a2010405680bf035243f43a987e7080102b60008d7b1c5214b4026844f01a2014465595ed0e5a1f84200403b800235ec00f8dd3023e01146a08e2901a201040568e210076031406181a9195643f4218874b0192446201dc0011af602b4710804d003e374c08f8099008a35040688041053e00ec011805100b646746558de50c8e019c1c882e1050e384c10c827f0f2a402438b95ed07c6389c03e8e22807702b4710803b000235ec00f8dd3023e01146a08e2901a2010406081a921fa1d2c3b180af1086065406481cd0e9a36cc84a8caa815f191c1c381a91ba6010444c8391050e384c8978e1f079e0eb2056c04501b2350201dc01f008a350471480011af6010401d80ad0a5a3884260926d00ba02ba01dc01f008a35040008d7b008200ec0268e21098249b4057d5931a1623ba056c0011af6007c6e9811f008a35040688041015a1d9c804874f015e04fc71081a92c0102be020839109ee00046bd801f1ba6047c0228d411c52034487e81a9015e32acaf68e27097a16b428e40af814a01443c18cbf050a124465d8f52815b077c020839106b200046bd801f1ba6047c0228d411c5203440cc819701aa07340e781a91b66387c17d83a7021a3cdc1078e271956166470140ab815e432a00fc151008a35040dd80ab008a3504241801f1c4e021471480011af632fc2608e210a7a14b451d40ab803e389c71481a9090602140008d7b0b3a137406880ad106636ca042ccab0206005a00fc0451a82120c02084ed097a15ac715801f035232fc0608d631956005c0118101093a385433c915b059a3c44888401f83b2000429c8041008a35042b58e2b097a13b471484831af6021465f80c11ac621bc9ec8cab002e007c0118e21005604040d3849d0a5a28f470a837f0cf24e5492f4085808a06ec6a04045890601140858e2b195638a410580fb0002) (ReplayFast.packedGroup 6 0x281457486c3168901061288ae91876013c42088572042094459e94808053032c4c48055001200a423384130bae177c0208045008e3f341aa86550085011e00480290bbe0104233816b0a92163c38886ff02fe4622022c467187601bc91a816b0a92153427f856b0d72472c0978d890e2223d434940418052175c2ef8413081e032c4c48009246a061c0204043807e0052020c46702d6153435c8549019604bc2b584ff2136119c10382510d32005401f8c3b18723bb40278b22807f55ec354403d875a00ec4548a8314ca154c3188ea680772f2c7414029a46a05ac01a8033005a26bc065909b1102262400495a9262e11ac014804f0d323ab47538e8f159214b40c38d948053462450b8699019600540148ead05922bbc72f4029a312033c9df801f9a423022005ca1716fe397a004cf390dce1b3c3868009003e002c2a6401f80121b9c79c86f9003e00a498b909b0bc500a63738f390df2007c0c2802900aa3f3406f816c805317a42f184150eba036c688401f80123ce437c86cf0e1a1b9cac3847d08fe103c00f85490306300200fc47d082a103c23f84f10a3a036c64e8d11002f088c2f140098dce1b3c004854b0ade04a485d400d996a27dc683400b82d60d32004c6e70012426c79c92770b2e1b3c21986e72c8a55cc0b7800904361504216842f0df61be47cd870d2b0e1b4c21d800b0902103c20a85d7193a090435e88730236535c096829f075a15cc24e8017039236b40068afb190e2a0c09e8224801b299400640179052411436e400d8392083c6d680f90caa003400b8cad19d233ac5738cc4802f251459288770e66250c41b8afd01a618ec9948e62801b357c6958d3318ce0734520400ba4ee3c242c386bb0016305c6c48df08017016c6f88725085615ac2694009886610b479c86fb0df23e6c38685e9001235dc2af8467082a002c6bb958704a21b9c36795730b2e49dc1638039032220840d28f3b173a36b45748a0f1936278c8668f7113a22a048da8a66801710b467c40098b861c22002c0e105fa5812000c005000238aa002c0091c42002c0028463002a0162000c001093e0024710800b000a118c71380171c4a128c6a0805d01a2005465581031042374c93b84d90082077c27d80f70a820b84187400181a200546558005087600046bd803f0016002471084631c4e040c03f87351012005cac48e24801338a4002843b000235ec00a8cab007e002c00b8e2501a20f9429683dd1c4e13bc2348e2d086e3794004872d1172020c0aa8d411bc6071c8ac832921661322004c0011af638a429680d1002a32ac00b8e2507ca002c002803f08760f7471384691c5a10dc6f280410fc23edc1fc849f094a35049ec81a90376010c87e4005802a32ac0028e21037e001471080150016005c71280011af603440208e290a7a14b44cd818f0a8a002424f84a51a8200342508fff1c4d003624f8a4f03f62f8457b802a801300040028d7b1c4238a42968015002e38940048e2b09c60f94655803f07f21f7c3ee84848013001471080151956002c0008d7b01a215040c78e290a7614b422b899a800b0014014801f1c4e005c712800b001a067471784e507d2005465580d11c52117401d8e2b0b3a2f5c4ce80091f0600f201dc01f1c4e00546558e2908ba001400583e9002e389400080d10a82063c4cc85390079001600a8cab003e389c08180171c4a002c006819d1c5e13941f480011af600fc0688041093e38a422e807f0e6a20244b5850b1c2a167471581df0a8213eca7f818f0fda00140a040298052007c006801700761764268403b800200a42cc801f1c4e005c712800b001a067471784e51af6132c01d81a918d206ec2d78dd30e3238aa01dc599002a32ac04f80088053007c713800b001a0fa400b8e25000214e46eb803d0bba00ac604401f80160104277851b0016005c24f801f1b6615042b6401f8082002c0148d4109de005c712800d033a38bc272815d002a32ac07d80011af600fc06881d5019a0d9c6e98757035657c2006c0151956002c0208e2d003e389c784800d1b6600a46a08045000235ec08e9277002a32ac00b80d1008222e4395875502c6438caf781d51ba6387c7158c2716fa274c0288de3000a2a42014c4c7247500360058f0909de38b493b80011af60054655803f002e389404e80d10082076c2a08045214238ac17084e30052387c0eb803b001a38546f181011a2500ee2de94bc8053002c2779277002a005c02090bf191631f4a5e92b91bc61714548401f9c5a00046bd8015195600fc00580171c4a034426c810308be01fc39a8809003e36cc2a081050a21007e0688015195638b422f80011af600fc081807f0e561d54804850124ee002c020815b06ce438c0ea8dd31c5613ec5dc818f003d0056005808b1c520054713800b002e38940008d7b01a2388402683e5089e128429683f90fbe1f943ee881711ce191c014846d1c5a013c2b34029800235ec71080171c4a005471384a11c5214b4227802913822f52014c0010a7900567838017002a00a46d9916b1e5900a67148e21001611ac01d80171c4a0f9425280011af614b402683ff000235ec3ef8755110a057200ac00b002a07ec7804015801611ac040400b802e38940008d7b01a2388c2708029002a06a4005804703023c0c7108e2925f61fac7db90fd0236))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0988883154e03b46d1855d0191011605f813101aa030401d80bf026203145568045154e042c0a94045808a507c0158ab501821c343834045817e04c401d89dd018a2ab42bd87af0eee06c40c881b71056507c54e8045095e282a022c2310f6200ec4ee80c5155a15ec46086f717f21bb453d80451565030655b80bf0262034c543403b956e1bac06280c10c0e02fc098803b1702033a01dc0c1002a29eca608ab32aee19f455b86eb018a0e0430380bf02623dec55f883f10ce1c7c1958ab5107a3b9c7b891fd068200ec558401594de03040628607017e04c419786ef002a2a1c7bd957715662e0480d87a7200a3b7413c86dc802b031405f8131155a29bc00a8149154e042e4418dcf156900564ac8359017e04c40628aad002a1ec44308efd156a1c3405f81310dde03140608607019e19ac77c40c1817e04c40628aad018229ec537810b12b200543d387b1200a218477e8ab511a62a1c1c2810d07362ada086c0bf0262234c543958315661c3419795151dde297a085c0c5155a02fc09880c102922a9c4418ab504a229bc53d86ef002a1e9c3d490050fa6373c543838d06263b74a4c83b9054a297a060c0bf026203045438ab714de4a743d38ee71c0a035e2c191aa818303140b4838123ea2ad455b80d716ae03048dc40d7818a05a41c091f5156a02fc556814912b21814060c8570f5202fc09880d4817f14e40628aad154e02fc55a8b571072277406b8a8714de01bc771934710ae218411887bd0fb600ac75b80c1018a2ab441c885b13b9035e53780bf156a03145568aa7107227740fc86b512b102fe00480be81ab4a7453740c194f614c452f40bf8182373c5438aa7156e02fc4ee813d01a74f3c53740bf956e03046e78a8714de23642c180be81832564553813b018a094455b86eb14de0304543870d01a60cb44ac80c5155a0da42a889dd1e9e0e844b1835126e619ac05384b107ea135454e40d39df219aca4c40c581a6042c0628a8714de2ad44ee8ab701aa1db409880d682172adc0628a8714de1b241c9870b01a627743b68aa70a721a440988728815f4aa4057408d8e160232083c57504a504161c0880e820716f4569400f8d2a003a07fc47312b503ee364833081f311cc23d40db8afe142206cc5c50b95035e29c8aa681ab29bc196929d01da1e9c77387b31c0a03549c740d381a62ada06ac62d0b061a0436483931ed60d1c121815b0be228a455840d3818a2a1c53780c103f62562062c201018a081c4ac40c5818a05bc0a9870f12c903461fb8368819f526453740cd8af60aac15694268193021c22240c594de277429c8aa7072a15fc94e87af0eee06c4061c191239503060618aad018234dc53d40c18b32030455388d90b0646ac2b789dd03224afc2bd87d30ee2354a061c58f017e503c4ee40c187261b242928aad04a2155443e8583017e277409c92bf0fa61f643b8882b0e4502fe8d5856f0f7629ea058c70b0b3e1c0c40840af808a0ac2056c5bf045226942ee9045258d02ae5c98ab6813f38244eb408d8e1a22a2045cc45071e2f3a044d1cf0055021e2098b468013190c00440858382563a041d5a11f4e0b5a02fc05f2b7d0206a8885e280ff1b1c98d407d8b82179a036c581139901a67928cd280cf15fc0d6405d86fe0b7c6da80bb051200e202cc5c5120101464ff888a809b1b4c506802a808f243c01540458b7e093411e823f2c36126c01c404387ea2d1a020c37d050a0e9c1bb403f8a020f2201ec249000100ee11895a280531e84560401fa86e30b200ac5330679004e00980151a1209ac708401584e209b465340139cf233441378dfa801749dc005818d00120d4c005c0130016021c00a85e90bc6119c59c8d10802b002c04380130abe00ac6bb80090cfa030c00a85e507961adc2e0816b2c12153424e846b003d005600480130abe00ac0148989187600546bb84670d3200fa014c0130052119c2ea803b0da24a1c34d403b802600a4238867d1cc235dc635855f0186002433e802b04b61f24ac680f506d62c745bf8df31cae352c72c84a3120500a62f283990b860962005c0130abe00ac6bb80090052298c2f285e907324c342e18f9d121a54041b5800a80534314009855f005635dc0048989002a00a47e6875d261a3e6c029803b007a572455a403d98760c8c10094af1886011201dc1b3000635d44ef8d94805330ec07080e30226044434e95c900862a7c23393bf1a41004e93b80470bbe175c2028413081e48d401480cb1312002464e8b270026087c3318467019608c40c6804d040e010c61c80408027426c01d8029008e327406584130012101491a8089081e2c9c93685df0bae119c4c48013167630ec34080551342081c80982510a92160c54b8c448027087c02a868100261a64a339517040e404c12885490b0600f47598e4f16b100f662e922d0ac100ee0658681008e10140148b27193a087c2098467131201540048323009a2b8c27c90ff069e01442c1856b0b1e2c4c56a803b1d6600f49168b3c807730ec5d5803a80a342542a4404d864601bc1a78c3b16fe005472e85f51ca9011e0658989110249dc34c8881246a00a4065898900aa0024688884d1d3a011c0448fa1278a01348b9851c809b11ac065820700de0d3c0218c3a808f01544408029109a11dc21693bf0072086c2b6404584a2) (ReplayFast.packedGroup 6 0x9440398014807f000c48f8f63002a1de4417803f0b490256499837f0cfe4e549e3856d092200564998003012a027404d892f1ec61dd441e9281164e02ca001c93302ca000c00a80b10172216c47b8095020a094409188c6820b06845688381020a05343978a1c824724e446b89090ce221aa00ac0b1118e2394091893911ee026404d83610f7a1f4c6f780148247048c09b83930736237209bc8cf071e2332091c0b1119223ac04c809b26262312058c0b1024610640ad8031012a22c40d08ba30132026c04b8d3105120a144218137273a46748d5413799ea051c24b8f3e824700c40588099012e026c47b81231a6254dc09b8d32824723dc058809d012e026c0cd81231a9246dc6ae813792720e3c47241238ad605c40cd80b1070e0254091873f02ce1ffa091c56d142a02c433c819f02b602540708123026e0a2c32f833922f104de1c382dd05b648944db41238ada126c33c83870ce6051c30e812305162914789813705b9059e33c809d012e026c4d881671a92196c21a41678cf212644578f1305b504de36687fc8167040c49440b1837602f448f88f7121224e405883690a0e02cc1c988d6816306ec49c88f70132026c05888e523be1f1443f856f0b0626cc46b40b1837602f449c8909016e025404e84192356210c4978583026e19b47d989290ae6190405840b382e602cc04c809d013637846ea8ddb05820aec1808167235613dc0f58ca482cf05b4898816682e722cc2b94171a77e15ac997416d8af2026404e8097013623dc49c892f11ca19b48ef84b510021f0a058d3bf11660fac23b400380060e1c385815b02d9000e0b280030e16163c2d9400382e202c47cb851503e207ec2d681730a7205c445f8003121215f42d68099235623c448d961111c105ce10482c5235624a404c8097013634c45d18dcd1a9a34bc69d85f70be234d42348d3882e306f49ca40038cf61c2c05881fb012e4e549728c69038a22544a980030276244a0b6d3952c7a22fc489857d121105a63df8dc682cb009c49941638af615e444f41458ce22bfa097c28d0cf223a455e8c110cc903a62fb875a814b028c05280e701d244a206cc8d106d1009629c8165004a52cc0ad817f029a14dc09788990cf2051406c816324ee1b44a70801b07bd0596a59815b02fe053429b812f0cf2051406c92770b4208f45b64163a3961c42097c0251f363e0c7a4815b025e0d5403789c9075a2eac7df8a68825f14dc205802524ee2e740a2813102b6058c3fe83651db600ac03a812e82c71b440bf94b3029a051493b80391f36056c3a840258a6e05140bf94b3029a3e0c01281fd1a1500960bf8025026e0fa4a5d86b92ad644e48f8415b8a6e3e0c29c86cf0cd20fa40a280270e4e1c2ca2d87fd020603120a8cdbf19b605d4750414986a63a8a091d04b05bd00b6017802d024504be359812e826f00e465d95d8825f241c7bd4123a8b600e207ec6f71ef61ec4197834114fa08dc5664091a8ea525c76a4075aa9600c4603406b8da2164a009c3ab1b62004a030d5a11b620b5a024c0e12099009e022815111260524024802680b7582c09b813b13e90126938834b026214e432c40278d9e49c41a5802704b2096c019803701e203d40b684390a99009e0a4804924e20f5c938834b0d9e19a4955870d0dc6009c02d85db0d9e49c41a5854707a63c3a02dc669004e17741b4811712210126367814924e20d2c02d80910091016e1ce89aa809349c4024805b02fe49c402d870d2541016e85d8035231210e483a802680930524030812300d61c34938812f078e0f5c3d5802700ea0b9c1328c8318de0d0c0e9804900b60b449f54049a3d631fc63d800301fa0124252815b1f42455c2678c81089e2cba0adc29f1fba084c26b8c81022e0fea097c14900c247ac091927106960f5c013815b025e455c277811707f63e820adc05b27d6249c57b412f93b6133c4b840618e1a1b3c37192710696453c1f480e909f601842ee83d7004d018647f806105b1048e367814924e20d2c097815b1e120fa40b18123094d058e938834b2a8a31cc6c18d8102bb11741b4415ba4e20d2caa286cf0cd231cc6c18d7f027f112c1b4412f829249c41a5815b027e04bc1b4413fac964bc496683d1128e35e4001813f055635c20adc15b0123024c04880e30efd056e1b4898d22ae0e746be8c7308ae360a08ed545023905260a8814882ab04ac9da41518e1a2c0a0a4c14924e20d2c0a8889316f20da45ad89c31836300c2ac83f7065a04ec2be928a8293224c0a48151870a1c348584149a4e217ac38686cf0dc60e141a5872f0dfe173c33a86bd108652ec0b691eb146e4adcb174141865a1b2c3d98831069217f40ad8eea827f36040018d7f10ca35f2091c1230b46535a09cd19f163104be4bd89bd08ae112c71a4129893a589203ac0751912333203ac07502e1009e01389d504d609946b8412586222be208fc32d28820e4c98e825f0ec10476966853c823716fc12389850caa24c2089c6111b510436196905b2539021638590db0a7202143d1410b8d8a03ae7b8885927c203ac36b40d59dfe2fe437b830d04621f14a8f82d681a7507c01540cf99860112062cf9b16f102fe2df8ee8808b033c0608dcf007729bc0228a5f0076277405f80c5155a25640a989630152507c54e40cf956a29bc064c0c5155a)) (q (ReplayFast.packedGroup 6 0x8c4a5b86d710ae1ea480c891d163202e428785df0a6d004e015801300b2022420b95410475016602c802b002600c465983690a0a094405c8171173a01bc81481f90121042ea3a884081db408429586d680b316fc0158d7704521254009803110b60a5c11583e10c0219da025c3690aae3092009c3691966004c2df8089009652dc36b885510c21f6c773885701da196402c855702e2309410392bf1779016601580592002294a041d42d00890166659832d0f5216fc04492a9005619ec0338c25009a01645538b8b28721a5c579404b9696069c4fc40138056004c3c4895f082d0066a3386d510ba20d442b883b1da6019c52689f91492294c451832d0f4203b42db824b0d0617ec9ae804b026a0bc42fc9299042e148c0b6902900321e54337903d0ca5004e1b480830aae004c07fd37713f1004e01583690106155c369867b274a0fd465984030836004c0cd86db10ae202c07f825124ee14d41b486ed0aae1b6c42b87bd0b7a042c0338a530c921b44a3782f281ff32cc2ab86db10ae1ea40378edb008a50b40d54083808a2d2c659836908061b4c015867b274a106c009819b0dda1b1436b88570f7a1ea49af806f184a50b45798edb070603fc085864917162fdc1e083bf0106330a0cdcc1f1966155c0eb401399661b4c3229467071216d40cd86d710ba20d400981cf03af019c52641cf96922a9460c8ac92691004e36986450d320da42ab82eb039e004c552419b833600ac369864500de0e0c33d8edb06d205c465993a50a7e096402281d705be593c12a41d78706374464d8c6507b24a820cdccb328ce1b5c42b87a90dda01bc015867b03362104128850f0f3507361b481cf039907561a78092839f074c36981cf0125074e1b481d18c6a01120e7c18d06a507363e683630892118466b415bac1a10d2058c5bf2552073c0e8815b12ee08a404f81cd0161056e0e880af255216fc33a80812a6a22040e98f69276a00940ad40b1820e02c20e9c3970071074637d8d770b7e19d404092a9134a0744a9c918903a600e48218dc106e60a441e78b1083a735dc33a91891102166c68b86d1044507462df867523ca11647f685730da231220e7c1071311073632e9165025a15ca0e2c6bd044632ec19c871b1bd9041e33a81070389072e5ae804481ab0e3c06a41c9846e0c445998efe80b3408442b87bd253257443408058838f4764209820705790716ad095e08387113c1b441c184e20112052c0a506fe530401f4123814a048a094c1290171042e128810b0e3d06fe2e38b20830319d42df86d3009a19140c041718aae05c20bbc177159506f611881b9a0320bcc1a041b5a032182a0d8d34717625202090cd4702422e946a541ad90ae1ea404c401f803e154ca3a417d833608dc0be41ab95e627ac0d3c55700cd067e2de80b1221217820cec62d181e18ba0cdc66f0b5250fa0ccd347197905e63698d6681373e848c4809b16ce05e20cbc67d0b7e586c1468fed1d3a47920cad42d23f240e2082c6e11a0d0036082800c8327102c03e4187aa7222842e1801b0bc50606040904282fb27a40338af082ef19bc5cd417390c61a94356900282e3157460940038006442a0b6c0030e2d05a6001831682cf3a2c2ee8dfe82cb3a3c7448e9880c336a4030416384ae09741138c9282b714e429b8749024e33b20abcb6f17a105360a087a6828f04f40864137a3d63772094c3812729048e0bf803e8243351c2a782a71be50416082826504e23912082cc711ce9032609590ba8127043c04940b388860da2049c093011e59340298e8f1b2a02cc75580c91d323a9c0ab81811b8503260598eab011e014cb2680931ba23a3c6ca8ea70a5a05bc6ad81811b8622143ab87f71f6e3d5c6ec81211d3e12941f284e3090902ce047964d213e008c059964d1d1e3a9c060c43f06d102ce74c949529fd02c63689308813b4fa4326864481373e848c4812881331acc19d4097954600aa04ac55906d102162c286892459005671890a71311000e0018095008a235c36286d70006026404d804f0c6a32cc5a383690462103c04392a3010a242448988c70ce215f400a8938812b215c3d487710006235c04a88c7285a032204ac0030132025c9f0929d046204c4015803123b6229c49e891280e71a6401fc28d0d2e046a00ac6eb012e026c15b400382ca23dc00a8003118d005600a81650181005611b8311012e026c159879d0fae40e2001c8d7000600544998073124a1c2c01f4073a31e1dcc7b8929d236a04c429c891a807f00fc00a88eb06fe000c49993950f0e22fc2c0890a8007000c00a88ac807f005400188ad007e14e40988168807f005404c80971236371c3e18777127900560b288f7007e005404c809b00e6463c3b7900523be021605788e480e7000c453403f802a19e4499800302ca026404b803f113a23cc38591a911ba371c3e18777127a23c429c8085026223b42c081b4807f005405789330006059401f859f172100fe04c809b23be1f0c3bb80030132025c453893d122614e446b813114110056497803f002a371c472403f802a027404d87c1107a4a0449488e51266026404d867d2b4608c49514015802a24bc1bf803f12664a84385891e807f1bac00181631212229c33691c1231d005604a801506fe059419b81a52921005604a858312660dfc33f9395007e) (q (ReplayFast.packedGroup 6 0x11400a83690c6a00740b886db10ae1ea401d8675002608c495485c503e6080c46a80f705260262025c0030cea004c1188015003a00641b4817104a206c200cc0150032007e103803a8033011400a83690c6a000c08386750b8a1b4c1a7801f0032024c6f18cdf140e11747514019802a00741b480030cea011431a801f0aae03b442e878f10ae1ea4369834f002608c42e285dd0032013cac886091302184c13b8dd1009629c2027c5dd003a0da40018675008a18d42ab80ed10ae1ea4369834f04624114025904314e20154058898e8097000c51a8098803317741b4867506460ae400c860f1fd9007e369834f008a00541b48635000619d400981070b8a3a9c2ee808925c2281ca814019aa2e33fc30940038332012c00180190cfa004c1188251009e05cc3d0852f16961b6401880fe802726ec00940198006012c00a801304620944027816d02e500562de8015012d000e0258251009e007c5ce801900062a84591400380b6127c025804f0005006602d849f003e012c02780450136000e01880030596215c3d480188137013c165885d10aa20d43d980d31602026c56087931611034e5ce946704a2013c0698b9b2056510c65b8b5e81a70944069405b803e012c02d40d38cde2c8a04dcacf0f0a2ae202dc04f0596215c5ce82510f52026a00fc04b04a2013c00f805b006200ac11880d30f4214ba02dc04f00960b2c42b87a900b60944085802b0462069c069410b809e012c16588570f52016c24f8019809e00642a98164803f012c02780450596215c3d480b904a2013c0858841003e05f40b6410b8f521bac08540d3809e05ca02dc04f0596217441a804515922d2c0698c1e80072d2c02782cb10ba20d434c8ac900b605bc42a87b310ae1ea4a33804501a6073c51c8c190d6216e42dd93e1047204cc124800281a724b460d405b809e0114369815306a6365c28c89490c6e1e1402d409b805608c40da884080df0b0c4418b9080971414037941f013606aca21806f008a034c02588570f522104085c6ad0dda50e4582404b809e0b2c36d937b0095034e02780d310ae1b5c362868481a71bcca218a532b8a3092037c06f1db600ac7d08cd900dd026e03781ab0a0a013c81088570f521bac02281ad01364d940bb94f501a64214085813d13d5026e28281ab009e408442b87a9008a026c0cd857f036e56bc7b28af2836f08dca7a83411eca2e2a04dc09b005506b60d585050d821bac027837d12aa2ba48158603038e00720d5cedb00dd069e12783408337013c81088570f52011433d806f1dbe27aca1689f883333e6c00e4179834205e20c5cb47081e074a069d0190462034a021d02900861a9a0bcc381085643ea0aac1550e8905b600f819882d330741248aa882cb308452140cd819a49aca1340cd8dea0abc0db87730eee3dc43ec8341019a0ef20adc13d1bf104d609e8af282330be423c836882030e7c080816880b3016400981190bba024a08cc059002608c4369836902323a9c74685d3087a191474a860d23621af208cc7cb1d4d02264f6801280b3004c1b480591d4e33742ee923f011202c61b480130bba184c277803b040e01bc78890dd258e42a2044c36900263a9c2ee861319ba48fc03dc4ef26e5019e1b485e10a4205942e085bd22ad016601d801306d219ec33a85df0bb601bc29082070a2d00ee1b4803b0c6a01640bc81350da6004c00e803b06d218d41a98059016201ec1e880890462176c2ee8067247e184c08c81132a05019e0338edf0f42250209ac6d300260d4c02c83d119b901ee1e8836900f604ec66f8c770ba619143688a9881631b4c00e83690076016400983d106a608c405886350f4225ca044c01307a21b4c00e835506d2221c01d8089016301ec66e4089932a25e49d389ca80b3221c00ec013003a0f44009801d06d207440c580930bba14da00ec6a3003a0da40e880590ac61574444897480b30da4009805903a2022411886db10ae1ea49a39019015e2c6202cd41f003a0164009823108de2d4400982310361022600e8059002602248c48537083a4a42044c6d3003a0d4c037941f00b2004c1b48edb0a2e02242ee86450efa14ec7ae8f408113145c027836919be3a8c22e8088803b507c9aa801c8113004c118804f0db6215c3d493471dc23b244f7852f2055007600985370bba022400e804f0a2e056a00ec36903a2004c00e8537026a02c4954823102da1afc0d686d682db102c2eb833e82b70da466f8ea308ba3a9a058d2a90bba102c2eb85df06fa32ec05790432b221bf437f80b102b504d603792a90112145c00985370bba102c2eb85df003a1b4c1b4884b161e02441a781c481233d2c30c84f51bb9022600985370bba102c369820700de4aa44d483f304460d3c7a581cc803b008400e8023083a26ba02ccf8300b2507c00986d306d2009404489930a2e04d42ee8091043e08841e8835315c65644226916523d504d6a0f80590112264c28b86d306d214f458b835302d902260128059283e004c369836906aa022428b81350a7a2c5c0b6d2cd25c104d628b835506d2102c20e85dd012200cc10f822107a22b8cac88b31089a13e47a54091883a0902044c02500b2004c29b841d0482004c2ee86d306aa19d4954821f043a0f4419181d32b22378c72e868107da29941d780aa80b30094009804f00de) (ReplayFast.packedGroup 6 0x6c9db8b6d013503167cd80ff003605bc08e85372ba6053c1a98127276e03b432280c4823b3e6c00d8fbf02a2006cab040ff9f7e3e6c00d8f831e5603fc0e681751326145c069811c82eb006c0018f9b02f5054628b80d302a103fe00d8029289e061c795813101fd026e04d943a82a336fc75081751e92336a08ec003023a0d4c0a841878402006c7cd8fbf1f06513c001817b875a0d5404b92cd14d103160cd819680d719f40bf8a8a808f19d449189ff16d900b637580471899006e00d817b0189006e0bd86cf004e2c0c31e85bd00d61be4385853925ae178c016801a82f71b3c013817b160618f42de86f90df614e40c385e3080e4a220bdc537081614e43678f9b02f654fa0e9cbb3034f19b45e640ff81fe069a0e8c6eb00b5073e2db80ec839b19d40da41c7a93200620e2c019055201120dec6830d8e193ca028d7283731be4a1941b78082004a0dac1a124ee0e0437f81b50b5e15ba0dac3810dfe010405c81b70e4206d20dbc3812aea0de41bb86bb2c1d06d638881ef1a2906ce0a28042836306b42b7404180820e048d592a10b5e1c42020c1a1235601040fe81ad8b2e165465241ab868a02120d3d385009d02a605f812326d50276593809c80db163c2b6827b0add01660449498808f016402380a900d9067e209894a833b2d6c0cdc16d0089065e0cb81998b5a16c434841979d46551466f815d1d4d062e167813f111d060624a82970ae615b401981e482fb11041b44179888e0da20bbc45306d105ce22d836882e311241b4416d8c660da20b2c45106d1058e2308368828b15441b440a58cea029209ac30502c500160788004812302444fe41078d962032028d63f00a1039e0838bae800b039c002413386fe27c200ac28d122e2b6400a4123824601bc2c08074824704cc1af81228267010c2bf806e824701a42bd806e809b0cbc196804c8237141c1b4410ba552065a080c7bd0f5240646b591128007000c4e440fd800603f2045c003011503fe001890681db000c61d40eb80064872069c00310d902fe0018b3a8163000c52340ad800606ca04dc003142d0266001876a812f000c5d540938006310a044c003180d021e0018934810b000c5e7407580063022037c00314a101b60018b0a80d3000c618405b8006311202cc0031819013e0018b9e809b000c58d404780062952021c003184500ee001954a805704ec9c24029800601d200ec003187d00660018b608027000c583400f8cf6102403e4003833200740148031005608c4009800f000600ec1db899300da004c014800f28ce0074018802b04620a7c02282cb250a215c42e87a90f1e40645cb8ba111c62e4458c8085049251dc00c827505ce040201dc045008618c40078029003a00c401582cb10ae1ea401d4043800600a433c85bf001e0074018802b06161b4c1a780010dba0b0415c8013075a011456180691ca235441338e830c8a177423a846d1cf639fc30f8e7c8053000c00785bf0052067416588570f5201341188013008a40643599439159500a60cc801d000600a44c982510086003ca338013008a011c02c804f00e10166009936514ba40aa023c00f180630f40a293648087007400180291326004c00780450c6218bc5ac8c2b010e3acc5cb8c1b185219c42bc86ef008500ee1188013013100a6369800f00060134118832300260eb45d78045069e000401480471ca2099c3d0803a808f004c0078ac50f42529458c402986460eb40558e511586007e1248b628027000c0098047003a53040bc4013803a0e0400780030da619d42df94c10026060432289852b2202041848adc803b01bc00e804500de0da431a8003005219e42df800f00b21b4c322805b23ca007c6ee845903aa1a844c8406f800600a47cd867900b2003c0bf811b04f2048c03787a70f62401443082cb096636f4ae88f5880df06f4015405b80b200ac1188003005219e4007812300b6022416588570f5240640374089800600a433c800f02460164015823100db12cc7ac8eb30b19016e00180290cf2003c0918059005608c478282cb10ae4a4c5c540598006016c023802925521ee42df8697181e18b4118800f00b1016e00786d30c8a01141b48635000600a433c800f1aee02fc118812300b30b2c42b87a9037100a600794670052062c02d84b28053003ca338045005208dc00185bf0da61e8416589f916c6215c02d87a900b2273c1a0405b8dd601140148237001e016c3d080eb1d7a01b4615405b801e36f44fc8b41176255fa014c00f00b600ac1188b590051016e00185bf001e0114369804d15fe27ac02c823113b204d431440598f721914774404f976232dc5db404b95fe0c445e4403b95820c4459440198c62092481d89d8802b0dfc18f8d0d0752068c1bb40139f42100a007c0450da600541b4801d0c6a00640b8800f069e0162007c015003a000c08386750b8a003c040819f000619d400980ad0006005400c804506d218d400e81710db6215c3d48675002608c4954804a801f0064022801506d218d400e81710db6215c3d480030cea004c11892a9001e00ec025c697013100ee00186750026003c00c8045002a0da431a801d02e21b6c42b87a9046200ec3048a11013100ee00c80150a2e000c33a8013001e08f42ee85c50da2280c08c8dd11e3628d4a668338801f000c025800f0032)))) (q (q (ReplayFast.packedGroup 6 0x396407086551d4a059c2ee82ab01d2000412e80f913ce02aca128b00809b2114001404782da30f2021c0b305c900ee022803b184901060138003177a0654579867d065a0eeca8287d504621edcad18107183500ee0138b4b065a2ef41c9803b286a50c412f879e8077009c5a58bbd065a0e4c5ae8af3023e2454340803b18360924012403b800619f42c180090c7a16f41d2869b26820054a5e809f00f215ba016c237158100ae6eb8002804f009c001401d82362be200cd4510a2d004e364832d07261e041318620801f000c320862a80173374746817d1d29000e00d805b003a00b400c800304a2002c37586f70f62004c0208087001e08c4075939a803b013c021801d00de1bbc0058bda803b002c009804f0006094401886ef00a1000e00e8201024600740218059009e002c103802b0005004e009801d053e010c03a857d0016016c375803b036e013c015805c8077002c0234013808601d42be800b00b61bac0e28012803b007401d8123001603ac9c28066803b00ec075812300164e1400e4041837206d201dc03b008200b201dc043012e013401d80850396004a01dc085012e013c00581ab00ea15f437790cc805309243cf400b805202fc014805b0076017c0058085009e03ec00c405f805219ac7a8806900ea010c37a801900be03440a2832d06a24a2c037813b00b9017e014805b00321b243358f5100d20e0c01d8647008a017c057804f06660e6c03589bb01da09243c987610f3e04343da85830d0203ac0808a451bba5464032406b87360ccc364829f04620cec3d38ee70f6640144d98705020e091202fc03b0cd60c84957823101da0294027832f0676415c3c9405d83f2000a01ec49523863c2c0d6402980ba05fc01e80292542017c033c00b009d017e037804301161c44061815a80bb00a402e403d805200f402ec02d011216fc0c0403d805201bc021866b007a164402f804e807b42ac0bf802901d619ac01e85bd26f61b4402e816125420f6c6c9403d80b605fc01480eb0cd61a6404c80ed003201140308249007a361c0c48352805300c433581b5005216fc24a91c31fda0a5c27f822b276d017e2df95550f4e1254802866704f246540c8857280bb06cc03440518e3e3dc400994f500890076016804e802b448cad1400f801e068c06f80f10361003e005804106fe003c070831d050a245c85682d5012600ec8c384250a76011a007c00f1db6002a007c00b001e1aec02e8051002a007202ec05f001e017448b801d812600ec00e405f80160c7c6868497035a15b202ec00f0016014424885730ada0dc490381ac80a31e1c33f833706fe32ec02e80bb1a1a0b7424683710ae50076020801d008f048c00c80eb2931007635d8335066e193433e8193138e32ea007c00b0082048c1bf805b0dd6011c00e806f00d2003c01d883f2c2620f443c91fd276e03b2007c67d06fe003c95080510782343437e92fd091a0a2415d81a512d245ba028c37f05be017405a81a501ee12342b9404786fe19e414691970782439a005c04706fe4a843888059069e017c02c80510b1e01ac0fa802d00da05fc33586ff010e010400d93e50136104489a800b00ce0242005c16b031e1524236800a812315b424880908137021c3358041007e00ea048c08700720a245c69163047a36d2036d3e5005a04cc043802d0d760cdc19a806700460272035c58f1a5200b4020812300de04f4a0b858f127a029c0358041024601bc09e81c680d700b4020801b012615bc0d283c51a0a313a033c6b914f232ea028c02d02fe01442d792a080a300b4020805f03ea0164091809b0ade15b40b5848300a201ac13c828d00ce007424684f500764e2c0e7865080d715b42b780a1005a01040bf8b8d21a6458c950867d1b6a14a42488b2680a3028401681f50d721aec19a854723d60fbc52d91eb0d760814028924f277d019e0518285040a03da02fc02d0082006c02c80ad02a6000c02f809506ad017e0168041003601640a98355000605fc02f831903ce04ac8b0405f805a43140878fcd21da10441e2806c80b33b6c01640478036010a016c02d039a52c405c402d8032006c0758123008e00b40e89498808f006400d80eb0246024c02c402d8cd602fc2df91c3092a15cc7f684ff0da252b2012c32d0d92188200dc539283e14dc012801b005a011c7cd85dd0bbe06d402f80670332067a033c149259a0d4c66d81631d41017e00d8f9b01a608041aa83ad012e065c0b98e80804b011c012802d00bd009600d802d0006011c7cd867d004a3d747df92cd06a64edc07686450336019c0cb8150805b011c00d81430a6e102c0168087164d00b602385370bba177c00d8f9b1f06507c6e080c7046204c49db80ed033600b405440479f36006c4be8091024e006c02380ff026202c4106814b0a6e102c03540b181223efc2c78af481233efc0488f9b0137163c69e856c8123006c7df804701fe083429b840b0286052c09181310e22024401d8093038d02467cd93b72a7e2c549548675012200e437f85490c7213fc2e682950ad6165c09a837a808f006c06280030312011a035d277007232ec11580b100d6048c05f80fc808f3efc00d80c50006026c57a8f9b0a6e102c35c953f0286052c0f9820302b2102c93b85730072467411580468137006c06280031f36006c10380d30a2e) (q (ReplayFast.packedGroup 6 0xae57c804500ce06545aa4023804600ac7398163199500ae0ae8173199d008e6668e71053239d2010c3110089007e0378000803b046c04c401980960112005d09f25123e848c48055002e00e2000c0bf0df21bec00e8001009a0182000c01d2b4202fc37c80510056006c03a80f9003e00040a280230032002c0908af88033184412c80190041002e6e8800b02be00da011c0cb022617740194001803a01d4ad080011c9e3f6ca78400180d20074051800115820e4caeb8e80803f006c579801b013a007412180510c5a01141398b4a803b03e4017801d00b2008c015807b001700cc005401d805e007c05f86f91ba200744f687e8803b02fc37c8051005627ec00d801d00aa0084120401d803600ac05f86f900a227ec011801d064201aa00ec11b003a013c03380450622394a035c04d005602fc37c805113f6008c6e88aed0d3202cc046402f80a22cac028801f0bba033a00fc0bf0056052407c812b0046007c026802e803f052404a4001808a02d4035807d0266052403a80bf02fe1be405d8001003e30f205dc5c91a8901ae026802b186602d4095802329b602fc37c81490182034c0178c3d00d6037c44840b5809a30f40288045016a02ec183825d01a201b401580c881a336a412e80ab1b6a02fa064ce5f1cb630ccac880c88177096c05d40c98036051456440c1803600ac04840bb808a02d600f800080333c2400c40b3980a302c3418c0280fb01f405a409582223c6c6e8814a803313bc8f58018812330cc0a28c24811f019c1c98b54811b3aa40e18e9080d747ac87784cc80b301640e1815d19a90166746817719b9013e068811b182500de86b8022806700cc66b81af1d0d00ce060813f19a900be0178cdd02ee05e474690ef1d2900be0e1815d016633548778cd6804f04b435e4021804e00dc0198021005e013c65d8221146e10e407a80f30116096c05181490192038c035404f8b86028c35e4033802e008404785c3006600bc0508085029e54d437c86fb00ea2f042f1822d1e3e08840278373022d013e37d809303c602ea013c05900ea013c00b8021011e009c022800d04d202cc0b8815880b3009ca9a404f802e00840478119290e19ec5e08027810a009c0519444804f005c0108109011e521c04980d901d2023408480170042023c04980d9026a521c33d80272a6a2f0403a800c804f005c0108109011e024c06c94870bba009c6d8867b026a03a402c804f011b0234048404f826a36c4ad080951946330466682a1009e03aa04ac1791cda09ac70540598046323c04880591a01024604a814501ca04040fd81232161009e2ee8093002e008404794870cf605ac647802702da3394757813f1d69009e04980170042023ca43867b07ea05bc0b380170042023c01780331a2204d4074802701220bdc03a822f00620cac1a880f082df024c0ae80b319c605b609a802701220bdc03a91331b5505ae011815f01262fa409a816799ce05e47584109802e0084047811881c701144a7808d13e5010e02180e3021233320b0c033005e008445282950cc5057e0ae80b319ad04260be8e6c81c703040d78cc88087331c732813f1cd1005e0718043006e0424648805b0df210e401780330042325c7a58016822f011408acafb001a0236046814501d1042601b80e3008610e40428108821f536c6194109806e038c0218f4b087200cc017802100b63c7c37c8bc08087010c08b810f0212016c00d86f9023214fca43815b09a1010e0428117021e04642ee80a30a9a00cc087811501c2096c85d80ce804f009c021888e82b7046403185d7014653342624159827e340a013c93f05ca04fc0af4015804e074a001c0150005055e01381a68097009c02541298252000a082c1050005054e5a1800282a3009c0ab414f9606000a097c027025d02ae01380aa811b023400141038206000a0a5c02715c905260138a308287009c819413b804e29c209ac02714c904ce01390508257009c5864127804e25b2091c0270c71047601384068203009c45440ff804e36e207ec0271a4503ee500800281bb037400140f9945a000a07bc027140d03c6013822481db1e3400140e5804e0392075c027157503a60138a8281bf009cacf40d3804e5662063d5a3000503169a0800281874e5400140bfa186000a05dc02720ed02d679780028163009c43840ad8dc6000a054c70b0005029e36f800281471b3c00140a18d9a000a04ec0271779026e01388f88133009c5d94097804e286a049c0270759024601383268117009c1d94089804e2f32043c0271791021631e800280fb19040014079804e2ca203ac027064501be013834c80db190c001406b8dca000a034c02715ad019e0138bc280cb009c596405f804e2f4202ec02716e1016e79c80028013002400140419696009c5de83930082011202cce0d04d639c2003c027000d014eac380028047000c516802280a31b9c001404f82fe0182011c003108a3a8402791eb0046336c0d78e8b21de13ec2b6402380a2013c011800321861be4071843921de01f2028c003009e47ac00d8ea11bae430c37386f9202e17742668dd10caa34846ee8ea5159205149808bfc8047013c00d8ea12c9a023c745802300a64bb46c88ea50a5a0c84564404f9d423a4c09f8cdb1ba23a840b8813f19b603047458d572c9a009c7518e8b22da) (ReplayFast.packedGroup 6 0x6c022801300ea0034029801f000a19ac0058bba800b006c0298251002a004c11887130009003600d80130cf601d4022803b00a6007c005d50f251246240518009001605140068011018a36a200fc015008a004c1188005011e019c092910c802b006c00286eb00f22d2c560801513f204f42bf80cd0049005600980150cf608c403c8005158200846c58b19134a04a200ac01b002608c403c8005158200846c58b19169601143758bb1168228cc890857d13f21ec41c0833b06560722001c01b002608c400286eb0006005403c8b4b168215f400f8b5b0d8e00049be8b1906fe02945af852f037a28cc0d089f8802b000c00a80dd0026007c00d8251008a004c11880050dd64f843d387b10f661bdc0118099010e055c083810b000d00560018013003e006c001803b1e6a008c04b813d008a004c11893e10f4e1ecc0118087020e001c00286eb014a00549b54023802608c43c08004803f006c11f867d018a03b41f48009083d000e00d8031007619fc0098e090462000c03c8097065a4f8409e857f0f4e3b9c3d9801f018a054c9bd83f500ce0514945401f803601e404d8013047e54d40228005010e096400082490f26492c02e838b06fe32e403991351b0d000e00d80312a6a00ec33f8045002608c40028003006e00e43c0953d04b227e458c813d06fe321c06180b08027008c00f80130066021a009c013003635dc013801f000a2d7c0ce8b5b046a2d2c2af86c70a5e2d042be8d72802700140228013003d009e00f802f00360014375804500f235dc019808702a6040c1288026806700240cd402f800a0e4c00f802300120672011d35f0df2016a00fc0530036007c1288045004601e46bb802f01722b04359800716b900be6bb8b5f00f20014375867d02060e1c0188b5b046a14bc36380d5152e035c58c40238036011412880050dd635dc0118027020654d4043869904b209240008e46804f049c15480688047006c00f804504a200141c9886b023e19ac2c180c70bc617a4a8c86b70b86035cab9856d012633b402b8260803f011400f8003016203f40178b68800b006c5b180050de21bbc35586f3184a3b4c5d088811aee0fd403180db17ca02bc5298131134a1c72002c053008a000c02480090146008c5b180032a6a007c12c8027006219f405686fb023a027c31f8004804f006c619810f0a2e3b64721814502d1001600d802327d208c433e80812b4e2d8c05686fb2a6a007c001825904a201149f087b10dee00f401a8027006602c407e80051972045201ec01b2b4e4fa433e80ad0df604746199535013e2c9c68b810f0a2e53840978ed9028a26d2019c01b1ed200d46e880332c621532011c01b16c6011401e805304a2008c0238b090552510c07d807080930024023403d80a600f2021c05f187a2d34584403d80ea02ac73a800900360242003c007057e531a012c05316a9007605191d3169e381200bc01d00cd001e0a88078800300f40368017000201dc01e80250d0617ac340807916be01144e285bf0cea001c0c5913b00ea03dc6b694cf01b1005e34085eb0d06009400b803c800300f401286830bd61a04000801780da04dc5af4001808a010c0008017046200f4012868300f22d7c4e2823715820ac40498b19071e012a021c06d0079010600d8b4a802f00f4024806d0d0217ac3418025007a001e00b8079008a2d7c2e985dd2b2209e4003821f0082010c11f804d86222b0200bd09f00aa176c07080170ba601e45af899704f20102024c03d004a1a0c5af89c506422cac024404b99c617dc6564049993217dc64f403d807a0094341868116be564433a85bf1aee09e41168081008308c41209387027100f603c8025807a009414f86830bd61a0404495911bba097404187ad0f1e0104316806d008a01d48f58249046e09d403b818b09321254854815a808300f434180890d0219d4012959104f2020c3d390052ba201740b085bf053e48846bb403d8726009419681ca804b1a0c3408045049200942f5808900d25644052827902a20174889927f020d00961c9802480031d1c0004039a136000201bc849000100ce0c28000805f0634000402b991e0002007c0a70001000e0428002800b07740454003814202b437d80a90046001405880ff01fa000c0078a35051a4ee463a4003814202b4054800501fa03fc0118003001f1a7c050802a8007000405080ad0152007c00280230df61be408e818301da54d406280e70d0e26a400780fd01fe000c9b9803c805754d42de963a800b02840158149028616f4002402b80020284056801f0df607dc01186f9023a0634054802f016e02f40158bc1135203b4062882529364422015c001003e062401180a1015a1bec37c811d030600bc0dd80b712ce02f40f681f70056188c31384fd01de006c05080ad0df61be408e89670c4e07fc1bb86871b6a03145938155083d00be00f81ed014202b437d81f700461be408e82db2b4200ac2de81fe805702842e288da8047006c0118433014202b437c80ec8047028405680a900464dcc02484f309de4b9c31240238142000405680a900ea1d1c011802f008a04ec0158145015a011403a86f9001a00cc93b8165053209b46788ca31b8246240084033800202b437c810502ee2b6c76291892512543c008402f80ea008c05580410056051476c81c11a01))) (q (ReplayFast.packedGroup 4 0x1142f580090cfa00c403080790492037400b85170016019a003c0450022001c0008003001e18b412485eb0026029400d809d012e02248da85b70299004e00d82490d96027404b8151028d001e03c800180220114000800714a600343c58010801705147204007801a1e2c001862d001627e2000c045002219f4009801516c6000400381bf1631005600691a88027006c33e8003001e18b40d4803b027a17ac3658249236a085408687a71276001c1bf803f188216dc0a04011808a00440098097002a000c3168b4d002600444fc40138036005411b803b027a0d043d487d3001240e400d80150076007c0098064803f08dc09e83410f5a20d4001862d0d8e000403c832d0492577c9b385ff0d5e05f406d401580d22b04001862d0bd6002c0214011802201145b18013800618b42f580428023011400a8013009a004c0168001002a01fc00980110042007c5604021801a15f45a09433057d007e00686eb057e50cc1c08b41176227340e48f712879005603c8013801a004c000832d04925594001862d002a577c2db8007011219d4972401580020cb4124956500d1004e000832d0492559408387b50f5250b403440118036000404e804500820cb41c98028801b00ac001400b800209241c9938f0f3e21ec358861a800b006c01d40038006) (q (ReplayFast.packedGroup 1 0x40058019000e0012005c39307721f543e887b71dce0072002c0050eda2922004c003010a000461e4007801a1e2a000c01b0022001c1c38001013a) (ReplayFast.packedGroup 0 0x1808500022d6c0048003010a00040438003010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37070 : (runProg 6 (evenMask 217) (s37070,get4 s37070 0) p37070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h109 h110 h114 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z800 80),Z4967,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1738 u50 50),(R Z5737 u127 127),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2640,(R (R Z7527 u28 28) u108 108),Z2640,Z2640⟩⟩,⟨⟨Z164,(R Z3903 u84 84),Z164,Z164⟩,⟨Z1047,(R Z5117 u84 84),Z1047,Z1047⟩,⟨(R Z1870 u108 108),Z6743,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2825,(R (R Z7737 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4506,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5307 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z6874 u108 108),Z2030,Z2030⟩,Z3231⟩,⟨⟨(R u80 Z577 80),Z4815,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u126 Z1536 126),Z5532,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2368 62),Z7102,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4991,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5785 u127 127),Z1765,Z1765⟩,⟨Z2660,(R Z7589 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4082,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5147 u84 84) u127 127),Z1077,Z1077⟩,⟨Z1925,Z6801,Z1925,Z1925⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7759 u28 28) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R Z5432 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2082 u120 120),Z6896,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3328⟩,⟨⟨(R u109 Z635 109),(R (R Z4846 u56 56) u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1574,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1574,Z1574⟩,⟨(R Z2475 u64 64),Z7153,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,(R (R (R Z5870 u56 56) u120 120) u127 127),Z1822,Z1822⟩,⟨Z2700,(R Z7623 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z295,(R (R (R Z4180 u56 56) u84 84) u120 120),Z295,Z295⟩,⟨Z1108,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1108,Z1108⟩,⟨Z1957,(R Z6825 u108 108),Z1957,Z1957⟩,⟨(R u57 Z3019 57),Z7810,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z467,(R Z4736 u91 91),Z467,Z467⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5461 u56 56) u91 91) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R Z6961 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3384⟩,⟨⟨Z684,(R Z4888 u127 127),Z684,Z684⟩,⟨Z1634,(R Z5616 u127 127),Z1634,Z1634⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z7253 u28 28) u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1838,Z6713,Z1838,Z1838⟩,⟨(R Z2766 u125 125),Z7698,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4383,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5255 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z6847 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3115⟩,⟨⟨Z514,Z4777,Z514,Z514⟩,⟨(R Z1471 u30 30),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2261,Z7016,Z2261,Z2261⟩,Z3437⟩,⟨⟨(R u71 Z742 71),(R (R Z4920 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨(R (R u114 Z2607 114) u122 122),Z7383,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z805 80),Z4974,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u114 Z1744 114),(R (R Z5750 u56 56) u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2645,Z7547,Z2645,Z2645⟩⟩,⟨⟨Z185,(R Z3990 u91 91),Z185,Z185⟩,⟨Z1054,(R (R Z5126 u84 84) u127 127),Z1054,Z1054⟩,⟨(R Z1895 u45 45),Z6753,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2842,(R Z7742 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4543 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1175 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z6883,Z2048,Z2048⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z584 80),(R (R Z4823 u56 56) u120 120),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1547 u90 90),Z5544,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z7124 u108 108),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5001 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),(R (R Z5844 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2664,(R (R Z7593 u28 28) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z267,Z4114,Z267,Z267⟩,⟨Z1083,(R (R Z5156 u84 84) u127 127),Z1083,Z1083⟩,⟨Z1936,Z6807,Z1936,Z1936⟩,⟨(R u57 Z2941 57),(R (R Z7765 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4699 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2143,Z6900,Z2143,Z2143⟩,Z3341⟩,⟨⟨Z652,Z4852,Z652,Z652⟩,⟨Z1582,(R (R Z5595 u56 56) u120 120),Z1582,Z1582⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7163 u108 108),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5048 u56 56) u120 120),Z926,Z926⟩,⟨Z1826,Z6031,Z1826,Z1826⟩,⟨Z2723,(R Z7633 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z304 7),(R Z4251 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨Z1966,Z6832,Z1966,Z1966⟩,⟨(R u57 Z3031 57),Z7821,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z479,Z4747,Z479,Z479⟩,⟨(R Z1365 u28 28),(R Z5469 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z6976,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3390⟩,⟨⟨(R Z703 u110 110),(R (R Z4901 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1639,(R (R Z5644 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u121 Z2548 121),(R Z7274 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R (R Z5092 u84 84) u91 91),Z980,Z980⟩,⟨Z1850,Z6724,Z1850,Z1850⟩,⟨(R Z2771 u125 125),(R Z7708 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4418 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6854,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R Z519 u43 43),(R Z4783 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1481,Z5510,Z1481,Z1481⟩,⟨(R Z2267 u43 43),Z7020,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3446⟩,⟨⟨(R u71 Z749 71),Z4933,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5691,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7497 u108 108),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z809 80),Z4979,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1751,Z5770,Z1751,Z1751⟩,⟨Z2649,Z7566,Z2649,Z2649⟩⟩,⟨⟨(R Z191 u84 84),Z4030,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1062,(R Z5134 u84 84),Z1062,Z1062⟩,⟨(R u109 Z1902 109),Z6759,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2850 u56 56),(R Z7747 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4578 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,(R Z5420 u91 91),Z1193,Z1193⟩,⟨(R Z2055 u56 56),Z6888,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z599,Z4831,Z599,Z599⟩,⟨Z1559,(R (R Z5569 u56 56) u120 120),Z1559,Z1559⟩,⟨(R u109 Z2429 109),(R Z7132 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5009 u56 56) u120 120),Z864,Z864⟩,⟨Z1797,(R (R Z5850 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2675,Z7600,Z2675,Z2675⟩⟩,⟨⟨Z272,(R Z4142 u84 84),Z272,Z272⟩,⟨Z1095,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨Z1943,Z6811,Z1943,Z1943⟩,⟨(R u57 Z2946 57),(R Z7778 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R (R Z4722 u56 56) u120 120),Z440,Z440⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5444 u91 91),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2159 u58 58),Z6920,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3355⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4861,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1603 u127 127),Z5601,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u80 Z2500 80),Z7208,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R (R Z5054 u56 56) u120 120),Z942,Z942⟩,⟨Z1830,(R Z6363 u28 28),Z1830,Z1830⟩,⟨Z2744,(R Z7688 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z312 7),(R Z4322 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1119,Z5237,Z1119,Z1119⟩,⟨(R Z1974 u110 110),Z6838,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7827 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z488,(R Z4754 u84 84),Z488,Z488⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5489 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2253,(R Z6992 u28 28),Z2253,Z2253⟩,Z3417⟩,⟨⟨(R u7 Z720 7),(R Z4908 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1643,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1643,Z1643⟩,⟨(R u114 Z2589 114),Z7313,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R (R (R Z5101 u84 84) u91 91) u127 127),Z989,Z989⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨(R u62 Z2792 62),(R Z7723 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4431,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z6859 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z3181 62)⟩,⟨⟨Z548,(R Z4802 u91 91),Z548,Z548⟩,⟨Z1490,(R (R Z5518 u56 56) u120 120),Z1490,Z1490⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7082,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3452⟩,⟨⟨(R u80 Z788 80),(R Z4954 u91 91),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1701 65),(R (R Z5705 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z7505,Z2620,Z2620⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨Z2656,Z7581,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R Z5138 u84 84),Z1072,Z1072⟩,⟨(R u109 Z1911 109),Z6793,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7752 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4586 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2078,Z6892,Z2078,Z2078⟩,Z3322⟩,⟨⟨(R Z625 u45 45),Z4838,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1565,(R Z5580 u127 127),Z1565,Z1565⟩,⟨Z2454,(R Z7141 u108 108),Z2454,Z2454⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z878 26),Z5017,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1814,(R Z5865 u127 127),Z1814,Z1814⟩,⟨(R Z2691 u56 56),(R Z7608 u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z291,(R Z4172 u84 84),Z291,Z291⟩,⟨Z1103,(R Z5208 u91 91),Z1103,Z1103⟩,⟨Z1951,Z6817,Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z7799 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z453,(R (R (R Z4727 u56 56) u120 120) u127 127),Z453,Z453⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5452 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),Z6930,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,Z3373⟩,⟨⟨(R u80 Z679 80),Z4866,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5612,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z7241,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5061 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1834,(R Z6551 u28 28),Z1834,Z1834⟩,⟨Z2751,(R Z7692 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z317 7),(R Z4362 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,Z5245,Z1125,Z1125⟩,⟨(R u7 Z1981 7),(R Z6842 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7844 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1447,(R (R Z5493 u91 91) u127 127),Z1447,Z1447⟩,⟨Z2257,(R (R Z6997 u28 28) u108 108),Z2257,Z2257⟩,Z3425⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4914 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1650,(R (R Z5660 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u114 Z2598 114),(R Z7360 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3618⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨Z1023,(R Z5111 u84 84),Z1023,Z1023⟩,⟨(R Z1866 u108 108),Z6739,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2807 126),Z7732,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z334,(R (R Z4460 u56 56) u120 120),Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z6865 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4810 u56 56) u91 91) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1498 u125 125),Z5525,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2362 62),Z7096,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3458⟩,⟨⟨(R u80 Z796 80),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1734,Z5713,Z1734,Z1734⟩,⟨Z2634,Z7520,Z2634,Z2634⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z801 80),Z4968,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1739,(R (R Z5744 u56 56) u120 120),Z1739,Z1739⟩,⟨Z2642,(R Z7529 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z165,(R Z3915 u91 91),Z165,Z165⟩,⟨Z1049,(R Z5120 u84 84),Z1049,Z1049⟩,⟨Z1871,(R Z6744 u108 108),Z1871,Z1871⟩,⟨Z2836,(R Z7739 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R Z4510 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2032,Z6876,Z2032,Z2032⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z578 80),Z4816,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u126 Z1541 126),Z5535,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z7103 u108 108),Z2401,Z2401⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4992,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R (R Z5786 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2661,(R Z7590 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4109 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5150 u84 84),Z1079,Z1079⟩,⟨Z1928,(R Z6802 u108 108),Z1928,Z1928⟩,⟨(R Z2877 u127 127),(R Z7761 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4670 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5433 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),(R Z6897 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3333⟩,⟨⟨(R u109 Z641 109),Z4847,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1577,(R Z5586 u127 127),Z1577,Z1577⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7154 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5039 u56 56) u120 120),Z917,Z917⟩,⟨Z1823,(R Z5871 u127 127),Z1823,Z1823⟩,⟨(R u114 Z2706 114),Z7625,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z296,(R Z4182 u84 84),Z296,Z296⟩,⟨Z1110,(R (R Z5221 u91 91) u127 127),Z1110,Z1110⟩,⟨Z1960,(R Z6829 u28 28),Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R Z7812 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z470,Z4739,Z470,Z470⟩,⟨Z1358,(R (R Z5463 u91 91) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z6964,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3385⟩,⟨⟨(R u80 Z689 80),(R (R Z4895 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1635 80),(R (R Z5635 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7255 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R (R Z5072 u84 84) u127 127),Z974,Z974⟩,⟨Z1845,Z6718,Z1845,Z1845⟩,⟨(R Z2767 u125 125),Z7703,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4409 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R Z515 u43 43),Z4779,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2262,Z7017,Z2262,Z2262⟩,Z3441⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5671 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7490,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z806 80),(R (R Z4976 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u114 Z1746 114),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2646,(R Z7548 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R Z188 u84 84),Z3998,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1056,(R Z5127 u84 84),Z1056,Z1056⟩,⟨(R Z1897 u45 45),(R Z6754 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2847 u56 56),(R Z7743 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4551 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,(R Z5312 u127 127),Z1177,Z1177⟩,⟨Z2052,Z6884,Z2052,Z2052⟩,(R u126 Z3302 126)⟩,⟨⟨Z586,Z4824,Z586,Z586⟩,⟨Z1553,(R (R Z5548 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2426 u43 43),Z7126,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z5002,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z5846 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z7594 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z268,(R Z4118 u127 127),Z268,Z268⟩,⟨Z1088,(R Z5174 u84 84),Z1088,Z1088⟩,⟨Z1937,(R Z6808 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2943 57),(R Z7766 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5441 u91 91),Z1235,Z1235⟩,⟨Z2149,Z6908,Z2149,Z2149⟩,Z3351⟩,⟨⟨Z657,Z4854,Z657,Z657⟩,⟨(R Z1600 u91 91),Z5596,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2488,(R Z7167 u108 108),Z2488,Z2488⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R Z5050 u127 127),Z935,Z935⟩,⟨Z1827,(R Z6063 u28 28),Z1827,Z1827⟩,⟨Z2735,Z7636,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R Z4314 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R (R Z5232 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1969,Z6834,Z1969,Z1969⟩,⟨(R u57 Z3033 57),(R Z7823 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,(R (R Z4748 u56 56) u120 120),Z481,Z481⟩,⟨Z1439,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1439,Z1439⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6982 u28 28),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3412⟩,⟨⟨Z705,(R (R (R Z4902 u56 56) u120 120) u127 127),Z705,Z705⟩,⟨(R u80 Z1640 80),(R Z5646 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2550 121),Z7276,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R Z5095 u84 84) u91 91),Z982,Z982⟩,⟨Z1851,(R Z6727 u108 108),Z1851,Z1851⟩,⟨Z2772,Z7713,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),(R Z4419 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5266,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u107 Z523 107),(R Z4799 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1484,Z5511,Z1484,Z1484⟩,⟨(R u109 Z2336 109),Z7042,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3447⟩,⟨⟨(R u71 Z751 71),(R (R Z4934 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5692 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7499,Z2613,Z2613⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z810 80),Z4980,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u114 Z1752 114),(R (R Z5771 u56 56) u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2651,(R Z7568 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4038 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1064,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1064,Z1064⟩,⟨Z1903,(R Z6760 u108 108),Z1903,Z1903⟩,⟨Z2851,(R Z7749 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4579 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1203,(R Z5421 u91 91),Z1203,Z1203⟩,⟨Z2067,Z6889,Z2067,Z2067⟩,Z3318⟩,⟨⟨Z620,Z4834,Z620,Z620⟩,⟨Z1560,Z5570,Z1560,Z1560⟩,⟨(R u109 Z2431 109),(R (R Z7133 u28 28) u108 108),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z866 26),(R Z5011 u127 127),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1799 107),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2676,Z7603,Z2676,Z2676⟩⟩,⟨⟨Z287,(R Z4150 u84 84),Z287,Z287⟩,⟨(R Z1097 u30 30),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1945,Z6813,Z1945,Z1945⟩,⟨(R u57 Z2947 57),Z7780,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4723 u56 56) u120 120),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 Z1248 57),(R Z5447 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u58 58),Z6923,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3357⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4863,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5605 u56 56) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7217 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R (R Z5055 u56 56) u120 120) u127 127),Z943,Z943⟩,⟨Z1831,(R Z6411 u28 28),Z1831,Z1831⟩,⟨Z2745,(R Z7689 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z314 7),(R Z4330 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,Z5240,Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R Z6839 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,(R Z7828 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z489 u90 90),(R Z4758 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5490 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2254,(R Z6993 u28 28),Z2254,Z2254⟩,Z3420⟩,⟨⟨(R u7 Z722 7),(R Z4909 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1644 80),(R Z5652 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u114 Z2590 114),(R Z7322 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z992 u28 28),(R Z5102 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1860,Z6735,Z1860,Z1860⟩,⟨(R (R Z2795 u50 50) u56 56),Z7725,(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4443,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6861,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3182 62)⟩,⟨⟨Z550,(R Z4803 u91 91),Z550,Z550⟩,⟨(R Z1495 u125 125),Z5519,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z7084,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3454⟩,⟨⟨(R u80 Z790 80),(R Z4955 u91 91),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2621,(R Z7512 u28 28),Z2621,Z2621⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z4988 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1757 114),(R (R Z5780 u56 56) u120 120),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2657,(R Z7584 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4062 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R Z5141 u84 84),Z1074,Z1074⟩,⟨(R u109 Z1914 109),Z6795,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7753 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4587 u127 127),Z387,Z387⟩,⟨(R Z1208 u56 56),(R Z5429 u91 91),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2079 u120 120),Z6893,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3323⟩,⟨⟨(R u109 Z629 109),Z4839,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1566,(R (R Z5581 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2455,Z7145,Z2455,Z2455⟩,Z3525⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R Z887 u50 50),(R (R Z5018 u56 56) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1818,(R (R Z5866 u56 56) u120 120),Z1818,Z1818⟩,⟨(R (R Z2692 u50 50) u56 56),Z7613,(R (R Z2692 u50 50) u56 56),(R (R Z2692 u50 50) u56 56)⟩⟩,⟨⟨Z292,(R Z4176 u84 84),Z292,Z292⟩,⟨Z1105,(R Z5209 u91 91),Z1105,Z1105⟩,⟨Z1953,Z6818,Z1953,Z1953⟩,⟨(R u121 Z2962 121),Z7800,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5453 u91 91) u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z6931,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3375⟩,⟨⟨(R u80 Z680 80),(R Z4867 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5613,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z7244 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5063 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1835,(R (R Z6555 u28 28) u108 108),Z1835,Z1835⟩,⟨Z2758,(R (R Z7693 u28 28) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4366 u91 91) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R Z5246 u127 127),Z1126,Z1126⟩,⟨(R u7 Z1984 7),(R Z6843 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7845 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4771,Z493,Z493⟩,⟨Z1461,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1461,Z1461⟩,⟨Z2258,(R Z6999 u28 28),Z2258,Z2258⟩,Z3427⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4917 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1651 80),Z5665,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u114 Z2599 114),Z7365,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3619⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1032,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨Z1867,Z6740,Z1867,Z1867⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7733 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4462,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u80 Z573 80),(R (R Z4812 u91 91) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1499 u125 125),(R (R Z5529 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2364 62),(R Z7097 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3489⟩,⟨⟨(R u80 Z797 80),(R Z4964 u91 91),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1735 u50 50),(R (R Z5714 u56 56) u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2635,Z7521,Z2635,Z2635⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z802 80),Z4969,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u114 Z1741 114),(R (R Z5747 u56 56) u120 120),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2643,Z7532,Z2643,Z2643⟩⟩,⟨⟨Z166,Z3974,Z166,Z166⟩,⟨Z1051,(R Z5123 u84 84),Z1051,Z1051⟩,⟨(R Z1893 u45 45),Z6745,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2838,(R Z7740 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),Z4514,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5309 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,Z6877,Z2035,Z2035⟩,(R Z3233 u64 64)⟩,⟨⟨Z580,Z4819,Z580,Z580⟩,⟨(R u126 Z1542 126),(R (R Z5539 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2409,Z7105,Z2409,Z2409⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1788,Z1788⟩,⟨Z2662,(R Z7591 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4110 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1080,(R Z5153 u84 84),Z1080,Z1080⟩,⟨Z1931,Z6804,Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z7762 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4671 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5436 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,Z3337⟩,⟨⟨(R u109 Z644 109),(R Z4848 u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1579,Z5588,Z1579,Z1579⟩,⟨(R (R Z2478 u16 16) u64 64),Z7155,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,Z5040,Z919,Z919⟩,⟨Z1824,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1824,Z1824⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7628 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z297,(R (R Z4187 u84 84) u127 127),Z297,Z297⟩,⟨Z1112,Z5222,Z1112,Z1112⟩,⟨Z1962,Z6830,Z1962,Z1962⟩,⟨(R u57 Z3022 57),(R Z7813 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,Z4741,Z473,Z473⟩,⟨(R Z1363 u28 28),(R Z5466 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2235 107),Z6969,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3386⟩,⟨⟨(R u80 Z690 80),(R (R Z4898 u56 56) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1637,Z5636,Z1637,Z1637⟩,⟨(R u121 Z2544 121),(R Z7261 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z976,(R (R Z5088 u84 84) u91 91),Z976,Z976⟩,⟨Z1847,Z6720,Z1847,Z1847⟩,⟨(R Z2769 u125 125),Z7705,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4411 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5258,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R Z517 u43 43),(R (R Z4781 u56 56) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1475,(R (R Z5508 u91 91) u127 127),Z1475,Z1475⟩,⟨(R Z2264 u43 43),(R Z7018 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3443⟩,⟨⟨(R u71 Z746 71),Z4925,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5689,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7491 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z807 80),Z4977,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1749,(R Z5752 u127 127),Z1749,Z1749⟩,⟨Z2647,(R Z7557 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z189,Z4002,Z189,Z189⟩,⟨Z1058,(R Z5128 u84 84),Z1058,Z1058⟩,⟨(R u109 Z1899 109),Z6755,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2848 u56 56),(R (R Z7744 u28 28) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4562,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5418 u91 91),Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z6885,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u80 Z589 80),(R Z4825 u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1554,Z5549,Z1554,Z1554⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z7129 u28 28),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z5005,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),(R (R Z5847 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2666,(R Z7595 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z269,(R Z4119 u127 127),Z269,Z269⟩,⟨Z1089,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1089,Z1089⟩,⟨Z1939,Z6809,Z1939,Z1939⟩,⟨(R u57 Z2944 57),(R Z7768 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4710 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5442 u91 91) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2151,Z6910,Z2151,Z2151⟩,Z3352⟩,⟨⟨Z659,(R (R Z4856 u56 56) u120 120),Z659,Z659⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5597 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u80 Z2489 80),(R Z7168 u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R (R Z5051 u56 56) u120 120),Z938,Z938⟩,⟨Z1828,Z6095,Z1828,Z1828⟩,⟨Z2740,(R Z7643 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z306 7),(R Z4315 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,Z5233,Z1116,Z1116⟩,⟨(R Z1971 u110 110),(R Z6835 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3046 121),Z7824,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,Z4749,Z484,Z484⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5471 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z6985,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3413⟩,⟨⟨(R u7 Z716 7),(R (R Z4906 u84 84) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,(R (R Z5647 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u121 Z2551 121),(R Z7283 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R (R Z5097 u84 84) u91 91),Z983,Z983⟩,⟨Z1854,Z6729,Z1854,Z1854⟩,⟨(R u62 Z2780 62),(R Z7714 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4427,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5267 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6856,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z540 u91 91),(R Z4800 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1485,Z5514,Z1485,Z1485⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7043 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u80 Z785 80),(R Z4952 u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1695 65),(R (R Z5699 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2616,Z7500,Z2616,Z2616⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4981,Z811,Z811⟩,⟨(R u114 Z1754 114),Z5772,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2652,(R Z7578 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z194,(R (R Z4039 u56 56) u120 120),Z194,Z194⟩,⟨Z1067,(R Z5136 u84 84),Z1067,Z1067⟩,⟨(R u109 Z1905 109),Z6772,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2863,(R (R Z7750 u28 28) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4580 u56 56) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1205 u56 56),(R Z5424 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2074,Z6890,Z2074,Z2074⟩,Z3319⟩,⟨⟨(R Z621 u45 45),(R (R Z4835 u56 56) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1563,(R Z5571 u127 127),Z1563,Z1563⟩,⟨(R u109 (R u107 Z2438 107) 109),(R Z7135 u28 28),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z869 26),Z5014,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u107 Z1805 107),(R Z5852 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,Z7605,Z2686,Z2686⟩⟩,⟨⟨Z289,(R Z4162 u84 84),Z289,Z289⟩,⟨(R Z1098 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1948,(R Z6814 u108 108),Z1948,Z1948⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7787 u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4724 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u121 Z1279 121),(R Z5450 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u58 58),Z6925,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3359⟩,⟨⟨(R Z677 u30 30),Z4864,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5607 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2507,Z7220,Z2507,Z2507⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5056 u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1832,(R Z6495 u28 28),Z1832,Z1832⟩,⟨Z2746,(R Z7690 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,Z5243,Z1123,Z1123⟩,⟨(R Z1976 u110 110),(R Z6840 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7830,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4761 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2255,(R Z6995 u28 28),Z2255,Z2255⟩,Z3422⟩,⟨⟨(R u7 Z723 7),(R Z4910 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1646 80),Z5653,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u114 Z2592 114),Z7338,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z994 u28 28),(R Z5105 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1863,Z6737,Z1863,Z1863⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7728 u108 108),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4458 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5275,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6863,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3191 62)⟩,⟨⟨Z555,(R Z4806 u91 91),Z555,Z555⟩,⟨(R Z1496 u125 125),(R Z5520 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7085 u28 28),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3455⟩,⟨⟨(R u80 Z791 80),(R Z4956 u91 91),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1712,(R Z5707 u127 127),Z1712,Z1712⟩,⟨Z2623,Z7515,Z2623,Z2623⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1758 114),(R Z5782 u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2658,Z7586,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1075,Z1075⟩,⟨Z1920,(R Z6796 u28 28),Z1920,Z1920⟩,⟨(R Z2874 u120 120),(R Z7754 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4662 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5430 u91 91) u127 127),Z1210,Z1210⟩,⟨(R Z2080 u120 120),Z6894,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3326⟩,⟨⟨Z631,Z4842,Z631,Z631⟩,⟨Z1569,(R Z5583 u127 127),Z1569,Z1569⟩,⟨Z2459,Z7146,Z2459,Z2459⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z897 114),Z5019,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1819,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1819,Z1819⟩,⟨(R u114 Z2694 114),(R Z7614 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z293,(R (R (R Z4178 u56 56) u84 84) u120 120),Z293,Z293⟩,⟨Z1106,(R Z5210 u91 91),Z1106,Z1106⟩,⟨Z1954,(R Z6819 u28 28),Z1954,Z1954⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7801,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4730 u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5454 u91 91),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6949 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3380⟩,⟨⟨(R u80 Z681 80),(R (R Z4886 u56 56) u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5614 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7248 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u91 91),(R Z5069 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1836,(R Z6563 u28 28),Z1836,Z1836⟩,⟨Z2761,(R Z7695 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),Z4371,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,Z5248,Z1127,Z1127⟩,⟨(R u7 Z1986 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3102⟩,⟨⟨Z499,Z4772,Z499,Z499⟩,⟨(R Z1469 u30 30),(R (R Z5502 u91 91) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2259,Z7003,Z2259,Z2259⟩,Z3428⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1652 80),Z5668,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u114 Z2602 114),(R Z7366 u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3620⟩⟩,⟨⟨⟨Z162,Z3885,Z162,Z162⟩,⟨Z1044,(R Z5113 u84 84),Z1044,Z1044⟩,⟨(R Z1868 u108 108),Z6741,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7734 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4502 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5297 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6867,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3208 126)⟩,⟨⟨Z574,Z4813,Z574,Z574⟩,⟨(R u126 Z1530 126),Z5530,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2365 62),Z7099,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3491⟩,⟨⟨(R u80 Z798 80),(R (R Z4965 u91 91) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1736 u50 50),Z5734,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2637,(R Z7522 u28 28),Z2637,Z2637⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z803 80),Z4972,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1743,Z5748,Z1743,Z1743⟩,⟨Z2644,Z7537,Z2644,Z2644⟩⟩,⟨⟨Z182,(R Z3978 u84 84),Z182,Z182⟩,⟨Z1053,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1053,Z1053⟩,⟨Z1894,Z6746,Z1894,Z1894⟩,⟨Z2839,(R Z7741 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4542 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R Z6879 u108 108),Z2041,Z2041⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z583 80),Z4821,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u126 Z1546 126),(R Z5541 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,Z7106,Z2411,Z2411⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z4999 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),(R Z5788 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2663,(R Z7592 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z247,(R (R Z4111 u56 56) u120 120),Z247,Z247⟩,⟨Z1082,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨Z1935,Z6805,Z1935,Z1935⟩,⟨(R u57 Z2940 57),(R (R Z7764 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4698 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5438 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2140,Z6899,Z2140,Z2140⟩,Z3339⟩,⟨⟨Z646,Z4849,Z646,Z646⟩,⟨Z1581,Z5591,Z1581,Z1581⟩,⟨(R (R Z2479 u16 16) u64 64),Z7158,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R Z5041 u127 127),Z922,Z922⟩,⟨Z1825,(R Z5991 u28 28),Z1825,Z1825⟩,⟨Z2719,Z7632,Z2719,Z2719⟩⟩,⟨⟨Z298,(R (R Z4243 u56 56) u120 120),Z298,Z298⟩,⟨Z1113,Z5224,Z1113,Z1113⟩,⟨Z1963,Z6831,Z1963,Z1963⟩,⟨(R u57 Z3029 57),(R Z7819 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z477,Z4746,Z477,Z477⟩,⟨(R Z1364 u28 28),(R Z5468 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z6972 u28 28),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3388⟩,⟨⟨(R u80 Z692 80),(R Z4900 u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1638 80),(R Z5637 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2547 121),Z7273,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,(R (R Z5089 u84 84) u91 91),Z977,Z977⟩,⟨Z1848,Z6722,Z1848,Z1848⟩,⟨(R Z2770 u125 125),Z7707,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4414,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5261,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z6852 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R Z518 u43 43),Z4782,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1476,Z5509,Z1476,Z1476⟩,⟨(R Z2266 u43 43),Z7019,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3445⟩,⟨⟨(R u71 Z748 71),Z4926,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R Z5690 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7494,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z808 80),(R Z4978 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u114 Z1750 114),Z5769,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2648,(R Z7562 u108 108),Z2648,Z2648⟩⟩,⟨⟨(R Z190 u84 84),Z4010,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1060,(R Z5131 u84 84),Z1060,Z1060⟩,⟨Z1900,Z6757,Z1900,Z1900⟩,⟨(R Z2849 u56 56),(R Z7746 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4570,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1183,(R Z5419 u91 91),Z1183,Z1183⟩,⟨(R Z2054 u56 56),Z6887,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z596 u108 108),Z4828,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1557,(R Z5550 u127 127),Z1557,Z1557⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z7130 u28 28),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z5008,Z859,Z859⟩,⟨(R u107 Z1796 107),(R Z5849 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2674,(R Z7596 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z270,(R (R Z4131 u84 84) u91 91),Z270,Z270⟩,⟨Z1092,(R (R Z5177 u84 84) u127 127),Z1092,Z1092⟩,⟨Z1940,Z6810,Z1940,Z1940⟩,⟨(R u57 Z2945 57),Z7777,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4711 u56 56) u120 120),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5443 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2157 u58 58),Z6919,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3353⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4857,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5598,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u80 Z2490 80),Z7179,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R Z5053 u127 127),Z940,Z940⟩,⟨Z1829,(R Z6131 u28 28),Z1829,Z1829⟩,⟨Z2741,(R (R Z7648 u28 28) u108 108),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z309 7),(R Z4319 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R Z5234 u127 127),Z1118,Z1118⟩,⟨(R Z1972 u110 110),Z6837,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7825,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4750 u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5472 u91 91) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6990,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3415⟩,⟨⟨(R u7 Z719 7),(R Z4907 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1642 80),(R (R Z5650 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u114 Z2587 114),(R Z7287 u108 108),(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z986,Z986⟩,⟨Z1856,Z6731,Z1856,Z1856⟩,⟨(R u62 Z2781 62),Z7716,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4430,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z6858,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z546,(R Z4801 u91 91),Z546,Z546⟩,⟨Z1487,Z5516,Z1487,Z1487⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7044,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3451⟩,⟨⟨(R u80 Z787 80),(R Z4953 u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1698 65),(R (R Z5702 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z7502 u28 28),Z2619,Z2619⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1755 114),(R Z5773 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2655,Z7579,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z5137 u84 84) u127 127),Z1070,Z1070⟩,⟨(R u109 Z1908 109),(R Z6775 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2864,(R Z7751 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4582,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1206 u56 56),(R Z5426 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2077 u120 120),(R Z6891 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3321⟩,⟨⟨(R Z624 u45 45),(R Z4837 u127 127),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1564,(R (R Z5578 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z7136 u28 28),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z875 26),Z5016,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1808 107),(R (R Z5863 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2689 u50 50) u56 56),Z7607,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨Z290,(R Z4170 u84 84),Z290,Z290⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1950,Z6816,Z1950,Z1950⟩,⟨(R u121 Z2955 121),Z7798,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 Z1280 121),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),Z6926,(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,Z3372⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4865 u56 56) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z7223 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z5059 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,(R Z6535 u28 28),Z1833,Z1833⟩,⟨Z2748,(R Z7691 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R (R Z5244 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7843 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4764 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5492 u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2256,(R Z6996 u28 28),Z2256,Z2256⟩,Z3424⟩,⟨⟨(R u7 Z725 7),(R Z4911 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1649 80),Z5656,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u114 Z2596 114),Z7346,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3617⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z996 u28 28),(R Z5108 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1865 u108 108),(R Z6738 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2806 126),(R Z7729 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4459 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5294,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z561,(R Z4809 u91 91),Z561,Z561⟩,⟨(R Z1497 u125 125),Z5522,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2360 62),Z7090,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3456⟩,⟨⟨(R u80 Z795 80),(R Z4959 u91 91),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨Z2632,(R Z7518 u108 108),Z2632,Z2632⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4990 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R (R Z5783 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2659,(R Z7588 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4079,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5146 u84 84),Z1076,Z1076⟩,⟨Z1924,Z6799,Z1924,Z1924⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7757 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4663 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5431 u91 91),Z1222,Z1222⟩,⟨(R Z2081 u120 120),Z6895,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3327⟩,⟨⟨(R u109 Z632 109),Z4845,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1572,(R (R Z5584 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2465,Z7147,Z2465,Z2465⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z909 114),(R Z5020 u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1820,(R (R Z5869 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u114 Z2695 114),Z7616,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z294,(R (R (R Z4179 u56 56) u84 84) u120 120),Z294,Z294⟩,⟨Z1107,(R Z5215 u91 91),Z1107,Z1107⟩,⟨Z1956,Z6822,Z1956,Z1956⟩,⟨Z3018,(R Z7808 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z462,Z4734,Z462,Z462⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5457 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2232 107),Z6960,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3382⟩,⟨⟨Z683,Z4887,Z683,Z683⟩,⟨Z1633,Z5615,Z1633,Z1633⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7252 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R (R Z5070 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨Z1837,(R Z6675 u108 108),Z1837,Z1837⟩,⟨Z2764,(R Z7696 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),Z4380,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,Z5251,Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z6846 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3106⟩,⟨⟨Z505,Z4774,Z505,Z505⟩,⟨(R Z1470 u30 30),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2260,(R Z7005 u108 108),Z2260,Z2260⟩,Z3430⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4919 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1654,(R (R Z5669 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u114 Z2605 114),(R Z7379 u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3632⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,⟨Z1046,(R (R Z5114 u84 84) u127 127),Z1046,Z1046⟩,⟨(R Z1869 u108 108),Z6742,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2818 126),(R Z7736 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4504 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z575,Z4814,Z575,Z575⟩,⟨(R u126 Z1535 126),(R Z5531 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2367 62),Z7100,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3493⟩,⟨⟨(R u80 Z799 80),Z4966,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1737 u50 50),(R (R Z5735 u56 56) u120 120),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2638,(R Z7526 u28 28),Z2638,Z2638⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37070 ok37070)
