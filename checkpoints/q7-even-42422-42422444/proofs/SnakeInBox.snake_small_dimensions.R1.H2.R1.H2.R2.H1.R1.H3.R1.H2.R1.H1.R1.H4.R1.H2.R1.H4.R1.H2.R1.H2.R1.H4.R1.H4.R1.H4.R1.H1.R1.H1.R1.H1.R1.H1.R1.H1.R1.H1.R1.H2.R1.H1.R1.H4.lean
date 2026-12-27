import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 1044949469739221024) (lf 57349)) (node (lf 94569074278532) (lf 774704903586414620) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766020744) (lf 13690830900) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 136904835916005) (lf 6124949611188743929864) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42333143965709) (lf 125353654517800) (lf 8781695136252470034526) (lf 42333143965709)) (node (lf 130304007577765) (lf 119857237147676) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513254010252525584) (lf 704566) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2040055) (lf 936849886690279432) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 9060401206) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 112157300195368) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967257) (lf 123158187999296) (lf 8120967257) (lf 8120967257)) (node (lf 3260681) (lf 6493929535256949604372) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 14227767307) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 954857684774584364) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062288) (lf 15033172054) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3506557) (lf 909828290805055524) (lf 1335443)) (node (lf 126455515504774) (lf 1035913683047710748) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928820162635) (lf 1008926169741606964) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 8559955857719852957704) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 1008900883859898412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 864785690750451752) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 15435874358) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812229816) (lf 7969660049559096819724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954848892909928580) (lf 864793387331960843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 1026943867054456872) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 112157300277324) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 6493992585651732906004) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 9150566939844758159404) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 59930430972003) (lf 1026940568922259546) (lf 59930430972003) (lf 59930430972003)) (node (lf 3260753) (lf 972878684648833046) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 837755296490422283) (lf 891813892429758502) (lf 11074084997)) (node (lf 58827831877675) (lf 8043618171436002656284) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 918836583665713206) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007715) (lf 747672307484590088) (lf 1007715) (lf 1007715))) (node (node (lf 1695879) (lf 112155286732811) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 123151745187880) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 9150539925943575281722) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17249001663) (lf 8781343810401557757964) (lf 17249001663) (lf 17249001663))) (node (node (lf 5972877333) (lf 918839882200645639) (lf 5972877333) (lf 5972877333)) (node (lf 11732417495893935505438) (lf 954857684640104492) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 9150621000632472748108) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 7969786154746709934100) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293661) (lf 125353386131556) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 116553870131252) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 136354475212896) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473755) (lf 6494019610548032061466) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 1035913685262712860) (lf 1044936280431722544) (lf 1368199)) (node (lf 59926403964941) (lf 954848888681562140) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 1035940071326974006) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 8191093033839028895752) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 126453166161972) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 1008908577555300392) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470535) (lf 136351925076026) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018049) (lf 8191120057635816423436) (lf 17249018049) (lf 17249018049))) (node (node (lf 102815008792731) (lf 1026932874287022156) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 8264979109117012951084) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690051105) (lf 123159530176596) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 855766396733489174) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 774704900767809564) (lf 15235080355) (lf 15235080355)) (node (lf 15638143175) (lf 1116994970222805044) (lf 15638143175) (lf 15638143175)) (node (lf 131407143526599) (lf 101165137092630) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 999889283538255904) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 7305658340891777351716) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 8486276978811053899804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1008922871206674484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 7969624018563054534664) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 327691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1008892085552283676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 14630469686) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528440295513) (lf 7674737322161552801800) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5704425491) (lf 119856096297014) (lf 5704425491) (lf 5704425491)) (node (lf 2031801) (lf 1008922871206674472) (lf 2031801) (lf 2031801)) (node (lf 16711950553) (lf 12885770304) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875768844) (lf 119852807929867) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161584323) (lf 954857686116761644) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 15301640278) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 6494019608349008805910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 9060139019) (lf 8191291207615796346916) (lf 872488965)) (node (lf 57727112241189) (lf 837755296490635292) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140421) (lf 1117012562409111604) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 6124994647185017716744) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 11543085067) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1008900880973791272) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 16643981366) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 6272568601973985820684) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 954865384912748602) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 1117015860944044072) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489179290) (lf 8412697194487219961932) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375389) (lf 8191093040436098662420) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 119855827992666) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 123156845821996) (lf 14295802051) (lf 14295802051)) (node (lf 55531981545509) (lf 14630600794) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424597) (lf 7305793441184017317910) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 954848891969896476) (lf 999900283486847014) (lf 13221601413)) (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697860) (lf 1026922976333217846) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811059) (lf 891787497707929608) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 5771788295) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 102258474139688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530389) (lf 1116994970223034426) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577847487) (lf 6125057699778824273932) (lf 16577847487) (lf 16577847487))) (node (node (lf 2214764553) (lf 981890277923356683) (lf 2214764553) (lf 2214764553)) (node (lf 12953575599) (lf 1026915279751774252) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 981901273039814740) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 8560181044298291658772) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 15435874315) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 125351036895284) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074083391570215076) (lf 136354743648356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277151) (lf 7305676349792728727578) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740061023700435124228) (lf 10470121500) (lf 909834889216999492) (lf 9740061023700435124228)) (node (lf 11068262641749675245580) (lf 954848890023739420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 116554004594742) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 7305658325498614562824) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 425995) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 1116994970222805032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 9150503900445091135552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 909828289194442764) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 13690830859) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695665) (lf 102266124582956) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555800609) (lf 126458065109076) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440955) (lf 1044917583901622294) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 918820090991149084) (lf 1351717) (lf 1351717)) (node (lf 14027366537) (lf 981890277923356724) (lf 14027366537) (lf 14027366537)) (node (lf 9076870068535266394310) (lf 16443179040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309929) (lf 972868784883023904) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 8560036937906308562980) (lf 1335429)) (node (lf 56628003282983) (lf 85765531271196) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416439491) (lf 1117009263874179124) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288176133265261609034) (lf 666607513789169672) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112710479126669) (lf 837764092583575563) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 9150611967044938924060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556881) (lf 123152416636982) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988130267224) (lf 8560226073697495678984) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5704491029) (lf 125353386082358) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 123151745466408) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 8265096220299510841420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 747678904554356756) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 125353386082390) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 1008900880974135340) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 868438) (lf 7181459523) (lf 7181459523)) (node (lf 3162443) (lf 7969759134248457289750) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 774704907143184412) (lf 828755801064947750) (lf 1409392645)) (node (lf 26940786647049) (lf 85767678771228) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 1117015860944044084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 7010438362724686807048) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 9060139060) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 11543085096) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 8043699252721969889338) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 6125012663782550487052) (lf 2105589) (lf 2105589))) (node (node (lf 47832446984211) (lf 981886982408585274) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685107357) (lf 15435874344) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 8412724216084984234060) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 7969741118750436147220) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 1026943867054456843) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 125355869110316) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 1026943867457142880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359063) (lf 8560226081394077073430) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7231862348606289805445) (lf 85767678558219) (lf 8191327237512327004198) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 105563585773596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062963875027648652) (lf 105558888153142) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007267) (lf 1044909887320227848) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 119855827861556) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 123151745204264) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098997070630109332) (lf 8412724206189379584058) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140753999085758) (lf 8560027917512914272268) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1261056276323024916) (lf 1116998269764829248) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 864796144299262110) (lf 918828887084285996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 14227783764) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 6125012669280108625942) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 868363) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 136347495350324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 675614719150833672) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 8781415875692177211418) (lf 3408225) (lf 3408225)))) (node (node (node (lf 221195) (lf 9060139048) (lf 972888582535184458) (lf 221195)) (node (lf 97318390292645) (lf 1008892084881113116) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 116555346772022) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 8560036922513145774088) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 102258474139659) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1008911876090232872) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882133) (lf 1008911876090413120) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 7453376395475658784780) (lf 3326211) (lf 3326211))) (node (node (lf 8043492070650799079562) (lf 116557561380948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231151792) (lf 105564659515436) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106389051217826615441096736) (lf 1008926169741606998) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244351) (lf 6493992586751244533782) (lf 3244351) (lf 3244351))) (node (node (lf 55528357437477) (lf 1026906483658653724) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143185) (lf 12885426228) (lf 15638143185) (lf 15638143185)) (node (lf 9076870068535266164902) (lf 134702523793446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457387) (lf 107764488110112) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 7305703376888051138596) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 85767678754844) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981896882577490058) (lf 126450683002932) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941613) (lf 828743704423596040) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 94567328825388) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 125351439925302) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185273) (lf 5534689831825006821388) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 1105974) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957843482) (lf 136347495612456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 9150539935839179931724) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 936830091722489876) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 1106006) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1116987273641639980) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8486511200076538052698) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 882806692101259286) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 85770967105564) (lf 7969786164642314584102) (lf 4630683653)) (node (lf 10920940888539839889416) (lf 10469425180) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912724082829) (lf 15435874356) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 8191029983444245594120) (lf 1007735) (lf 1007735))) (node (node (lf 1433739) (lf 102258474123275) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 105557411659816) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 8265096210403906191418) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 7305604284502109274124) (lf 2007229) (lf 2007229))) (node (node (lf 10134634630) (lf 102263641948218) (lf 10134634630) (lf 10134634630)) (node (lf 1564735) (lf 94561624293420) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 9150593979034708475980) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 7453250299084138692628) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 15033491552) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 136350985551916) (lf 15369674949) (lf 15369674949)) (node (lf 130307497681061) (lf 126458870415456) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539287) (lf 972862187813208090) (lf 3539287) (lf 3539287)))) (node (node (node (lf 319495) (lf 981870490002604060) (lf 1044936280029069354) (lf 319495)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 112155958018102) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 828752500516749320) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 123154631229492) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 442408) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 125356808634426) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105593) (lf 828755799320117260) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 112159246434380) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 1026915279751790636) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070879) (lf 981901274113589332) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 738672804677025814) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 16643981319) (lf 12013838499) (lf 12013838499)) (node (lf 13356277897) (lf 1026922976333217844) (lf 13356277897) (lf 13356277897)) (node (lf 108203214782563847118798886) (lf 134702523645972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 792723697592205344) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1269899) (lf 9328836648) (lf 1071984267011932264) (lf 1269899)) (node (lf 130303739125925) (lf 10469687324) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 123151745466422) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 112155286749195) (lf 12013707411) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 954875276826345512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901719) (lf 981890278997311552) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 675621310113693716) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 1026937272333533268) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 8412634126500250615852) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1117012562409111638) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 7674584207470803320854) (lf 3440961) (lf 3440961))) (node (node (lf 55528894275589) (lf 774704901438930972) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044953874766020804) (lf 981896874993221684) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 57731273498665) (lf 134705745166440) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359091) (lf 122058139484192) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 999917870841004064) (lf 286725)) (node (lf 125355869642914) (lf 8043555121041219354652) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874766004360) (lf 1117004865827602484) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15638257893) (lf 6272523563778688778248) (lf 15638257893) (lf 15638257893))) (node (node (lf 42333143932933) (lf 126452897726504) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577741) (lf 9150566931048665137180) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791076880) (lf 136347495612470) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130791) (lf 972878683709308936) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 9328836662) (lf 12013756563) (lf 12013756563)) (node (lf 1573049) (lf 13690830888) (lf 1573049) (lf 1573049)) (node (lf 15101272277) (lf 9150593972437638709312) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875818004) (lf 14228217940) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6644392003) (lf 8043735273822407524396) (lf 6644392003) (lf 6644392003)) (node (lf 140752589668568) (lf 1117015860944044118) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178821) (lf 7305658333195195957270) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1044936279626416164) (lf 1597587)) (node (lf 1035923583015338118) (lf 85769020932124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1026940568519524404) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 5682272789415183171592) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980976582794) (lf 1026915282100977708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 918828887084204072) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 1117019159478976566) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 5682272791614206427148) (lf 1007723) (lf 1007723))) (node (node (lf 116558702747794) (lf 918836583665713163) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 1035951066443415592) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 13690912844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 828752501322055700) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 1026940570868416602) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 8412724198492798189612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139264581) (lf 125358956118106) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342673) (lf 999900282413105174) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 837755301926486044) (lf 909828290939273254) (lf 13221568645)) (node (lf 58827831894059) (lf 8412553052910864777244) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 954865381221548086) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007699) (lf 792708304429383688) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 116557292929076) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 125351036878888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726246480931749908) (lf 1008908577555529786) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248936159) (lf 101164465258508) (lf 17248936159) (lf 17248936159))) (node (node (lf 2214780937) (lf 954868683179196480) (lf 2214780937) (lf 2214780937)) (node (lf 106115691405487) (lf 94563771777068) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 13691076684) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522857) (lf 8560081965106489327636) (lf 3522857) (lf 3522857))) (node (node (lf 6509830161) (lf 15301927012) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311429) (lf 5771804724) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229124) (lf 126459138850916) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490139) (lf 828755800259641370) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 1035913685531148316) (lf 891817192172601406) (lf 1630343)) (node (lf 26941055082509) (lf 8043735265026314502172) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 112157300195382) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8560027915313891016712) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940557) (lf 9060565044) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 1026922976333217832) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 8043699256020504772672) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 7453277316283856453644) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407194837147) (lf 1026932871938015243) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 8412553061706957799468) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018385) (lf 9150593983432754987092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 891795194289324054) (lf 3522871) (lf 3522871))) (node (node (lf 12013887651) (lf 85765396955164) (lf 12013887651) (lf 12013887651)) (node (lf 14564253833) (lf 918839882200645684) (lf 14564253833) (lf 14564253833)) (node (lf 131407143526567) (lf 972859991139221526) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 1044925280483049504) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7674593222366639472676) (lf 1106053)) (node (lf 125355869642884) (lf 774704904928591900) (lf 125355869642884) (lf 125355869642884)) (node (lf 113813212455107) (lf 1026937269984591924) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930565173323) (lf 8559919828922833928200) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 81000834017446539126980612) (lf 1138728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 123155772080156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206735) (lf 1117012562409111606) (lf 15101206735) (lf 15101206735)) (node (lf 13872496543863466164312) (lf 8191246156226359771144) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29139004465171) (lf 123154362794038) (lf 29139004465171) (lf 29139004465171)) (node (lf 16644571321) (lf 1026937269984591912) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 1116998268758081600) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260685) (lf 6493947549655459119124) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 119856096297046) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 116559775957036) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1117018059967332438) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 828755799991205910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 85771235426332) (lf 8560226089090658467876) (lf 1409359877)) (node (lf 26940786663433) (lf 864776894657511452) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1026943867054456884) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 6272568599774962565128) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1026915279751708712) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 9150449853951027707962) (lf 14698569923) (lf 14698569923)) (node (lf 1007709) (lf 6493929530858903093260) (lf 1007709) (lf 1007709))) (node (node (lf 5838659603) (lf 102263641784378) (lf 5838659603) (lf 5838659603)) (node (lf 846779546229620890) (lf 125351439925288) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410617757850) (lf 981896876067078220) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391773) (lf 8560027921910960783380) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 14630871130) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 9150593961442522431532) (lf 15369543875) (lf 15369543875)) (node (lf 59930430971941) (lf 1117012562409242714) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473749) (lf 7674737329858134196246) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 954848888546885643) (lf 1044936279760633894) (lf 11074183301)) (node (lf 102815948431523) (lf 864776896133988380) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 102261695397942) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 936823494652723208) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 9060401204) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 112155286749224) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 8412697184591615311930) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577716415) (lf 828752500785184780) (lf 16577716415) (lf 16577716415))) (node (node (lf 5972959253) (lf 1008911876090232843) (lf 5972959253) (lf 5972959253)) (node (lf 12953575583) (lf 94565113954348) (lf 12953575583) (lf 12953575583)) (node (lf 12913153249393756454942) (lf 1026937269984608340) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 8560226080294565445652) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 15436177510) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512300269574) (lf 126450682740788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074085041038983332) (lf 15435907174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 1116978478555529244) (lf 936856486981271620) (lf 79174032212100)) (node (lf 11068532859376786292772) (lf 116558702215196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448519) (lf 1008922871206674486) (lf 14027448519) (lf 14027448519)) (node (lf 958517) (lf 7674593206973476683784) (lf 958517) (lf 958517))) (node (node (lf 936845489248239752) (lf 1138740) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1387172460461703204) (lf 918839882200645672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511405016791359471638) (lf 954868679890862144) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 936849886958714892) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 13691347020) (lf 120409073901723) (lf 120409073901723)) (node (lf 869299194305118384) (lf 9150422824656682041388) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332555735073) (lf 14227947604) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473723) (lf 1071939182068498454) (lf 3473723) (lf 3473723))) (node (node (lf 29140078338083) (lf 954848888546983964) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638143173) (lf 1008911876090232884) (lf 15638143173) (lf 15638143173)) (node (lf 9076870068535266394278) (lf 12349038624) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 1044926379994693664) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 828755800930730020) (lf 1597573)) (node (lf 56628540153895) (lf 837755296490618908) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 119852807929908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 6051198663690790535176) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552868493) (lf 918828891043889196) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 126454307012636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206673) (lf 15033172022) (lf 15101206673) (lf 15101206673)) (node (lf 136905775456441) (lf 8191327221019652587528) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704425477) (lf 125351036895243) (lf 5704425477) (lf 5704425477)) (node (lf 32439015923739) (lf 125351037157416) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 8412670172889455689804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 792714901499150356) (lf 3211535) (lf 3211535))) (node (node (lf 86321998758028) (lf 125351037157387) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 1026915279752052780) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 136347495776342) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 828759098526138390) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 85770967089180) (lf 828759099599880230) (lf 2483134469)) (node (lf 57727649128485) (lf 981870486713974812) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114897932) (lf 125351439925300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 7305586267904576503816) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 3624304651) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1116987273641295912) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 112162668904506) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105581) (lf 6272586616372495335436) (lf 2105581) (lf 2105581))) (node (node (lf 47832447049751) (lf 981886979388424203) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 868392) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 8486511192379956658252) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 8560036929110215540756) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 9150611975841031946284) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076771388835266596) (lf 125359358771296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408215) (lf 8191327228716233981974) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 85771235803164) (lf 8560289140584953397286) (lf 1105927)) (node (lf 837765199746654346) (lf 7822338307344378200092) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 981890277923356726) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 6125057697579801018376) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 119852807651339) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 125351036895272) (lf 105564995944592) (lf 105564995944592)) (node (lf 9002984002601856041108) (lf 123157785346106) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753998954686) (lf 828753600296828940) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1261056275651919880) (lf 1116998270033264704) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581121) (lf 954857684640120876) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 1117009263874195540) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 6272586621870053474326) (lf 3375413) (lf 3375413))) (node (node (lf 6644129827) (lf 1138794) (lf 6644129827) (lf 6644129827)) (node (lf 14027382981) (lf 102260353220660) (lf 14027382981) (lf 14027382981)) (node (lf 57731273252903) (lf 134702523547656) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 855785094605422618) (lf 3440993) (lf 3440993)))) (node (node (node (lf 352267) (lf 105562176487464) (lf 1044949475108126800) (lf 352267)) (node (lf 97318390292621) (lf 1026906483659030556) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 14227767350) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 6494019600652427411464) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 102263909990454) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680279) (lf 1026926274868150312) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401685) (lf 12885606464) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 7969903243938975268876) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 981901276059746388) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231119024) (lf 9150449846254446313516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517664) (lf 1026940568519524438) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 828752501456273430) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 85769020833820) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335753) (lf 1116998268757737524) (lf 14564335753) (lf 14564335753)) (node (lf 9076870067985174806694) (lf 101166479220778) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539307) (lf 108863999754272) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 7969786163542802956324) (lf 1204363)) (node (lf 95668720124038) (lf 981870486713958428) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982089117834) (lf 7114244148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742821) (lf 7010429355525432049672) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 981879285827190828) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 94561490010152) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 15301640246) (lf 6107603027) (lf 6107603027)) (node (lf 136904835801273) (lf 6051198665889813790732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 117108525670547) (lf 442379) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104749883086422042) (lf 1008926169741606952) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 981896874993303628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3408153) (lf 972858889278324756) (lf 3408153) (lf 3408153))) (node (node (lf 103364630315148) (lf 704523) (lf 103364630315148) (lf 103364630315148)) (node (lf 55530505150531) (lf 8265123224305089069100) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 1008926170412744794) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 891813891356016662) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 85765531074571) (lf 8560081975002093977638) (lf 4630814725)) (node (lf 10920940892388331913224) (lf 1116978477548355612) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130305886871749) (lf 868404) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 8559964864919107715080) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 102263909990452) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 112155286732840) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 8412670162993851039802) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941693) (lf 7453178237092054122508) (lf 1941693) (lf 1941693))) (node (node (lf 10604437638) (lf 12483354682) (lf 10604437638) (lf 10604437638)) (node (lf 35738356244535) (lf 837764092583641132) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1026932872340865100) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 7969759133148945661972) (lf 3162407) (lf 3162407))) (node (node (lf 6509830175) (lf 15033171979) (lf 6509830175) (lf 6509830175)) (node (lf 14295801989) (lf 102258474139700) (lf 14295801989) (lf 14295801989)) (node (lf 130307766132933) (lf 9150621011627589025888) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359067) (lf 828752501724708890) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 1008892084880637963) (lf 8781541985277836836906) (lf 581639)) (node (lf 26941055131685) (lf 8412634117704157593628) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 981896874993221686) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7305649318299359805448) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 125351036878859) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 136347495350312) (lf 3557187603) (lf 3557187603)) (node (lf 65427317923927) (lf 9150611983537613340730) (lf 65427317923927) (lf 65427317923927)) (node (lf 2105569) (lf 7305676342096147333132) (lf 2105569) (lf 2105569))) (node (node (lf 50031738724379) (lf 981896878013235276) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 94565113970732) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 119860995244116) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506485) (lf 747680004065984534) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 16644104312) (lf 15235063971) (lf 15235063971)) (node (lf 14564335815) (lf 1035930175722176564) (lf 14564335815) (lf 14564335815)) (node (lf 108203214782563847118569510) (lf 101165002874900) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375461) (lf 101166075904032) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1400971) (lf 119855827861544) (lf 8560289158177139441734) (lf 1400971)) (node (lf 130303739125901) (lf 1116978477548617756) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 125351037157430) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7969786148149640167432) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 116557292929078) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 981896874993221672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 119859653066816) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 6051207677487115059220) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 1026937269984591883) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 918828889097732140) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 1026943867054456918) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 7969732112650693017622) (lf 3473729) (lf 3473729))) (node (node (lf 88255274378863047984037892) (lf 6862963500321660567580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 972891882010476680) (lf 1008918473160097844) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66527500754985) (lf 127555697860712) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391859) (lf 127555697704992) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 6494001601647080685604) (lf 548869)) (node (lf 1026915284114751620) (lf 8264916049926136627228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 116554004594740) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 6493884492663606050824) (lf 16712016103) (lf 16712016103))) (node (node (lf 42334217805837) (lf 327687) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 8412724189696705167388) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791060496) (lf 1008926169741606966) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2023655) (lf 1044936277747367944) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 119855827861558) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 1117004865827602472) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 125357211287616) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 7969669061156398088212) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875817996) (lf 119852807929863) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13356277955) (lf 8265096202707324796972) (lf 13356277955) (lf 13356277955)) (node (lf 140752589668560) (lf 1035953265466703958) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195205) (lf 7969741119849947774998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1071957877390688292) (lf 1597603)) (node (lf 26940786663461) (lf 10469408796) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688581) (lf 119853881704500) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 675614713043927048) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 1026915279751708683) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 954857684640038952) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 868406) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 6051207673089068548108) (lf 1007707) (lf 1007707))) (node (node (lf 116558232961156) (lf 954865384644313146) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221098) (lf 123152416636968) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060489244874) (lf 1117004865827684428) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277083) (lf 7305649324896429572116) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1026940568519524363) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565910645915652) (lf 8486511174787770613804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731139264549) (lf 9150612001129799385178) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375445) (lf 1044936278686892054) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 936849888703545382) (lf 10000375941)) (node (lf 58827831861283) (lf 837755299711893532) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323533) (lf 102260353220662) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007667) (lf 101164196823048) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 116553870114827) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 426024) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400518164) (lf 1026922976333447226) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248805055) (lf 909804095509102604) (lf 17248805055) (lf 17248805055))) (node (node (lf 5972959255) (lf 954868679756480523) (lf 5972959255) (lf 5972959255)) (node (lf 106115691405471) (lf 981879282806980652) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001999) (lf 1117004865827848268) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162411) (lf 972878684514615316) (lf 3162411) (lf 3162411))) (node (node (lf 6510092321) (lf 15301640203) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 119852807667764) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229092) (lf 15301689444) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539291) (lf 7010528444612839030810) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 85770967531548) (lf 972881985465417790) (lf 1122313)) (node (lf 59926672416805) (lf 8265096193911231774748) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 13690830902) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 6494001586253917896712) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 9329000500) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 102261695397928) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 8265060184905422045248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7969786150348663422988) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 112159246598220) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 8486340038001930223660) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018337) (lf 1026937270387376212) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 972859988789952534) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 85765531172892) (lf 15235113123) (lf 15235113123)) (node (lf 14564335813) (lf 954868679756480564) (lf 14564335813) (lf 14564335813)) (node (lf 135805726941383) (lf 765696606900404250) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 792724797103849504) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 7969741127546529169444) (lf 1138821)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 116555346772020) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 5534689829625983565832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 136348502523944) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 1026906484061798428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206733) (lf 1026943867054456886) (lf 15101206733) (lf 15101206733)) (node (lf 1693419988264583272) (lf 8560181037701221892104) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 123151745204235) (lf 46732801122323) (lf 46732801122323)) (node (lf 16644571321) (lf 116555346772008) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 136352327729216) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 7969687075554907602964) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 123154362794070) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 15435874390) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 7305676347593705472022) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 774704906874748956) (lf 8191327236412815376420) (lf 2483101701)) (node (lf 57727649128487) (lf 918820090991263772) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 123152416636980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307430383788) (lf 6493929528659879837704) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187979) (lf 1116987274648551468) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1035922479140667432) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7822338323837052616762) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 7305586270103599759372) (lf 893021) (lf 893021))) (node (node (lf 5838725143) (lf 102260353220619) (lf 5838725143) (lf 5838725143)) (node (lf 12953559227) (lf 15301640232) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 119860458373196) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 6494001592850987663380) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 1117012563415990362) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8486529189186280128556) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 136354072559706) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 7969885235038023893014) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 954848892238331932) (lf 1071957877524906022) (lf 13221666949)) (node (lf 102816082649251) (lf 8412580074508629049372) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062963875027697804) (lf 12482723894) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395718072385586) (lf 972852292208558088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140957193) (lf 5771788299) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 116553870131240) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 981886980462428218) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040845503) (lf 7453223273088327909388) (lf 16040845503) (lf 16040845503))) (node (node (lf 5972860937) (lf 1035933476472012864) (lf 5972860937) (lf 5972860937)) (node (lf 12819325103) (lf 11543150636) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195727) (lf 1035944469373567060) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211569) (lf 8191327227616722354196) (lf 3211569) (lf 3211569))) (node (node (lf 6644080675) (lf 1117019160485757030) (lf 6644080675) (lf 6644080675)) (node (lf 12027736546106338197510) (lf 7113982004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 136354877866086) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 7674611231267590848538) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138699) (lf 9060122664) (lf 1071965575314260038) (lf 1138699)) (node (lf 11068532857727317475340) (lf 9150539909450900865052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 1026937269984591926) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 7969741112153366380552) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 136348502523956) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 954868679756480552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 116561118134336) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 1044936278015803404) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 116557292945492) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933595545776) (lf 8412580083304722071596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332287299617) (lf 1117009263874359380) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 6125057705276382412822) (lf 3506491) (lf 3506491))) (node (node (lf 55528894275619) (lf 85767678656540) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564237449) (lf 1026926274868150324) (lf 14564237449) (lf 14564237449)) (node (lf 8781695141208057757862) (lf 792723702625468452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391851) (lf 909820588183601184) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7969759141945038684196) (lf 1204359)) (node (lf 56628540203047) (lf 918820090991247388) (lf 56628540203047) (lf 56628540203047)) (node (lf 927853687049044106) (lf 123151745466420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261412394) (lf 6124985639985762959368) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293049477) (lf 918828887084204043) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 10469851164) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 1117015860944044086) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775325369) (lf 8560289124092278980616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5704687637) (lf 126452897726518) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751532957909034) (lf 7114244136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 954875278302806092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 101165002129428) (lf 3260687) (lf 3260687))) (node (node (lf 103364630364308) (lf 126452897726550) (lf 103364630364308) (lf 103364630364308)) (node (lf 15235375299) (lf 94565114232876) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 16643981398) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 7969786155846221561878) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 85765396856843) (lf 7305703377987562766374) (lf 4630618117)) (node (lf 57727112224777) (lf 1008892084880850972) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 15301640244) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 7674521149379438624776) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 9328574516) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 3624304680) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076869) (lf 954865381355978810) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 86871553228934) (lf 1026922976333217803) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 136347495776296) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1008918473831350348) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 6494019607249497178132) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 123154362876000) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 11543593004) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304034852) (lf 9150612004428334268512) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424599) (lf 8560262110191096102934) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 981870489734168604) (lf 7969786166841337839658) (lf 73735)) (node (lf 837764100167843978) (lf 918820091662532636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 12885426230) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 6272631650169745866760) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 119856096297012) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 126450682740776) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 9150593969139103825978) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753462083774) (lf 7453232280287582666764) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1261056276323024904) (lf 954875280248963148) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356162593) (lf 94563771793452) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 8265123246295321624660) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 828747003898052630) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 136348502524010) (lf 11208532131) (lf 11208532131)) (node (lf 14564253893) (lf 981886979388424244) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 738667312957390860) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 999900282681540634) (lf 3490145) (lf 3490145)))) (node (node (node (lf 614411) (lf 116557292929064) (lf 1044953873154637912) (lf 614411)) (node (lf 130304007577771) (lf 1035913683047989276) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 1117009263874179126) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7969759126551875895304) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 105562176487478) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 105560230330408) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1116998268757917760) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795))) (node (node (lf 8043618171440365453450) (lf 981901273039798283) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620096901296) (lf 7822338316140471222316) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12986944728738332016672) (lf 119853881704534) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375425) (lf 7305649325995941199894) (lf 3375425) (lf 3375425))) (node (node (lf 29140078338053) (lf 10469310492) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638077577) (lf 954875276826345524) (lf 15638077577) (lf 15638077577)) (node (lf 1908841) (lf 101166881873968) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 114361557975072) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 8560081973902582349860) (lf 1335435)) (node (lf 1035923583015338118) (lf 1008892084880834588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 704564) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 7305577260705321746440) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 981879286095626284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 94561624227880) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1117018059967332406) (lf 5704933395) (lf 5704933395)) (node (lf 9445854497302812360920) (lf 6272559594774731063308) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 117108525670533) (lf 1138742) (lf 117108525670533) (lf 117108525670533)) (node (lf 105016045559963) (lf 119853881704488) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 1008918473160179788) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 1044916484389994516) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 1138774) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 981879283881033772) (lf 55531042021443) (lf 55531042021443)) (node (lf 1035953273856082082) (lf 123159932829786) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 909828289865531414) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 85771235541020) (lf 855785095410728998) (lf 9463472261)) (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 136347495776308) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7969687068957837836296) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 105562176487476) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 5771788328) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 954865382698156090) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864851644) (lf 7969687071156861091852) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 2214780949) (lf 12482723851) (lf 2214780949) (lf 2214780949)) (node (lf 35738356211759) (lf 864785690750517292) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820701) (lf 125358016593996) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 828759098391920660) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 1117015860944044039) (lf 4362346525) (lf 4362346525)) (node (lf 15369543813) (lf 105557411676212) (lf 15369543813) (lf 15369543813)) (node (lf 130307766132901) (lf 15033253984) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391835) (lf 6272640667264605274138) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 1026906483658555403) (lf 7969903260431649685546) (lf 1122439)) (node (lf 26941055131661) (lf 918820093004709916) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1008918473160097846) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7674584199774221926408) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 125353654517812) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 954865381221548072) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 12483117114) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105537) (lf 7453250294686092181516) (lf 2105537) (lf 2105537))) (node (node (lf 85231410240267290920763402) (lf 981896874993221643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421881) (lf 11543167020) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 9150566961834990714964) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 765694402843901974) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 16643981323) (lf 11476983971) (lf 11476983971)) (node (lf 15638077639) (lf 102261695397940) (lf 15638077639) (lf 15638077639)) (node (lf 131407277777095) (lf 972858891627593748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391845) (lf 936838887815544864) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1663115) (lf 123154362794024) (lf 8781650087062056714310) (lf 1663115)) (node (lf 103915728511141) (lf 8265123215508996046876) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 126450683002934) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 8560081958509419560968) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 116553870131211) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1008918473160097832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 9150566950839874437184) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 6124994653782087483412) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 112161729380396) (lf 5570601027) (lf 5570601027)) (node (lf 141302345441489) (lf 1035951066443415638) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506497) (lf 8560027923010472411158) (lf 3506497) (lf 3506497))) (node (node (lf 125905692565667) (lf 7527046286976412385308) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476048404616) (lf 1026932871938015284) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 66527500738601) (lf 5534653800828964536328) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424627) (lf 972886377069330464) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548899) (lf 3408249) (lf 828753601907441700) (lf 548899)) (node (lf 125355399856260) (lf 8412490002516081475612) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 981901273039798324) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016101) (lf 7453115184498247565320) (lf 16712016101) (lf 16712016101))) (node (node (lf 80999653353768227677749252) (lf 1105960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 8486511165991677591580) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 119853881704502) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 7969849198544423469064) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 119852807667723) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 116554004594728) (lf 16644571321) (lf 16644571321)) (node (lf 16711885013) (lf 126456722931776) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 8559964871516177481748) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 119855827861590) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 8412670155297269645356) (lf 13624713411) (lf 13624713411)) (node (lf 140752589619408) (lf 125351439925334) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227973) (lf 8560036930209727168534) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 9060122635) (lf 7969849213937586257956) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1116978477548339228) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 14630469684) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 6051207670890045292552) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 94565113888779) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 981879282806915112) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 136347495776310) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 6124994649384040972300) (lf 1007675) (lf 1007675))) (node (node (lf 116558702747780) (lf 954865381221548043) (lf 116558702747780) (lf 116558702747780)) (node (lf 855787295844221082) (lf 15033172008) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489244826) (lf 8265123241897275113548) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326235) (lf 7969732111551181389844) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 1035947770123173978) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 1008900881645305900) (lf 13758931139) (lf 13758931139)) (node (lf 59930162520101) (lf 126458467762266) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391829) (lf 7969849206241004863510) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 918820090991050763) (lf 972878685722574886) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 102265050841116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1008908577555300406) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 855758700152094728) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 116557561364532) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 136347495333928) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 12482953274) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577847519) (lf 972854491231813644) (lf 16577847519) (lf 16577847519))) (node (node (lf 5972877321) (lf 105562176667712) (lf 5972877321) (lf 5972877321)) (node (lf 12953575611) (lf 1008900880973856812) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 136353133035596) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244331) (lf 1044936278552674324) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919820304) (lf 15436144742) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 123151745204276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003056068993060733092) (lf 1117018059967381604) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162463) (lf 7231889373497756303386) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2751537157) (lf 10469212171) (lf 1044939579503476798) (lf 2751537157)) (node (lf 59926403915789) (lf 8412670146501176623132) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 1117004865827602486) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 828753600028393480) (lf 958565) (lf 958565))) (node (node (lf 14026940553) (lf 1105972) (lf 14026940553) (lf 14026940553)) (node (lf 102266595197074) (lf 12482723880) (lf 102266595197074) (lf 102266595197074)) (node (lf 103367511432038939215151174) (lf 112163071557696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 882806691430170636) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 112157300195339) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 837764095804915756) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332689952801) (lf 125358553464916) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 999881586956828694) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 864776894657396764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077637) (lf 105558888153140) (lf 15638077637) (lf 15638077637)) (node (lf 135805726941351) (lf 12348989472) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457383) (lf 101166210138144) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 8191102056431446442020) (lf 1204357)) (node (lf 56627600613411) (lf 9150359765465805717532) (lf 56627600613411) (lf 56627600613411)) (node (lf 120410282221763) (lf 14227767348) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 5682263782215928414216) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 94567060127788) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 125354795368476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 1035951066443415606) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264583256) (lf 7969930263337716285448) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3557007381) (lf 123154631229494) (lf 3557007381) (lf 3557007381)) (node (lf 1531963) (lf 14227767336) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 8043735291414593568844) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 738671705165398036) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 123154631229526) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 981879282807259180) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1117019159478976598) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 7453250300183650320406) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 774704900767711243) (lf 8560289139485441769508) (lf 4630585349)) (node (lf 57727112241161) (lf 954848888547098652) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 15033172020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 94565113888808) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 918836584336949306) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1711434936395595868) (lf 8559964867118130970636) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5838921751) (lf 102263910219834) (lf 5838921751) (lf 5838921751)) (node (lf 12685107373) (lf 1117018059967332392) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9150566957436944203852) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 828753600833699860) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 1026943869403299936) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 1026915280154820652) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 8486529217773582450784) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539285) (lf 7969930271034297679894) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 85770967367708) (lf 8560226090190170095654) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8486367050803601473564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 1116994970222805046) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 999873890375434248) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 9328836660) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 5771804712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070630109380) (lf 119859250413626) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140753999085790) (lf 7969732107153134878732) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 5972959241) (lf 12885426187) (lf 5972959241) (lf 5972959241)) (node (lf 12819325087) (lf 1116987273641361452) (lf 12819325087) (lf 12819325087)) (node (lf 15101321435) (lf 116555346788436) (lf 15101321435) (lf 15101321435)) (node (lf 3260721) (lf 8560262109091584475156) (lf 3260721) (lf 3260721))) (node (node (lf 3422871587) (lf 1106026) (lf 3422871587) (lf 3422871587)) (node (lf 15503777987) (lf 442420) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 16643981418) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375457) (lf 8191120065332397817882) (lf 3375457) (lf 3375457)))) (node (node (node (lf 106507) (lf 9328558120) (lf 936859785516154954) (lf 106507)) (node (lf 11068532859376786243596) (lf 981870486714236956) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 1035944469373550646) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 8191102041038283653128) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 102263641554998) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 105558888153128) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348821) (lf 9150539929242110165056) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 116554004594699) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231151800) (lf 864785693569187884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 136353669906516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 6272631657866327261206) (lf 3522875) (lf 3522875))) (node (node (lf 29140078370853) (lf 1008892084880736284) (lf 29140078370853) (lf 29140078370853)) (node (lf 15637979273) (lf 1035933474257109044) (lf 15637979273) (lf 15637979273)) (node (lf 9076843046387410583718) (lf 101166076616740) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441003) (lf 101166881308704) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 828759099465662500) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 954848888547082268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982156300426) (lf 125351037157428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288167125515646877738) (lf 6493920521460625080328) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112710479093893) (lf 954857688062918700) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 1116978477548781596) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1035953265466703926) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 8781650052977196253192) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801187861) (lf 9060565046) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 704552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 116561923440716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 855765297221861396) (lf 3293455) (lf 3293455))) (node (node (lf 103364630364300) (lf 7114244107) (lf 103364630364300) (lf 103364630364300)) (node (lf 8338874188302428700867) (lf 11543429164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 8412724223781565628506) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 855785094336987158) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 85771235524636) (lf 7674638259462424887334) (lf 2483200005)) (node (lf 57727649128457) (lf 1026906483658768412) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 1117018059967332404) (lf 130306155323595) (lf 130306155323595)) (node (lf 974965) (lf 7969669054559328321544) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 102263641554996) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 102258474123304) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 8043735281518988918842) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 7010456379322219577356) (lf 2007277) (lf 2007277))) (node (node (lf 86871553228934) (lf 1035930177937129530) (lf 86871553228934) (lf 86871553228934)) (node (lf 12684992669) (lf 16643981352) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 123158993305676) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 828755799856988180) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 123154631311456) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 1116987273641803820) (lf 13758931077) (lf 13758931077)) (node (lf 128108474425509) (lf 1035951066711900256) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490135) (lf 765696601867157530) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 981870486713761803) (lf 855785095679164458) (lf 188423)) (node (lf 837765199679471754) (lf 8043699236229295472668) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465223) (lf 1116998268757737526) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 123154362794036) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 7113981992) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070629994644) (lf 1026922976736215098) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 135255903944894) (lf 8560036924712169029644) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1261056276323008520) (lf 954875276826345483) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 175926223028272) (lf 1008900880973873196) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 8412697198885266473044) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 7969687076654419230742) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 136348770959466) (lf 11476967587) (lf 11476967587)) (node (lf 15637995717) (lf 1008908577555300404) (lf 15637995717) (lf 15637995717)) (node (lf 61029808136231) (lf 792710508485935116) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 747687700647411744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155211) (lf 9060401192) (lf 1044957171689521246) (lf 1155211)) (node (lf 95119232770189) (lf 85769021210652) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 119852807929910) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 828759097586614280) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 112155286749191) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 12885426216) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 8265123235300205346880) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 1008922873824018516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 8043699245025388494892) (lf 1597507) (lf 1597507)) (node (lf 12986944727638820388896) (lf 14630469718) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408193) (lf 7453223278585886048278) (lf 3408193) (lf 3408193))) (node (node (lf 55528894341157) (lf 774704901304713244) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143113) (lf 112155958018100) (lf 15638143113) (lf 15638143113)) (node (lf 66527500755045) (lf 134704671424600) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 118759604551712) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 891813892295540772) (lf 1597579)) (node (lf 126455045701766) (lf 1026906483658752028) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 136347495612468) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 7969660047360073564168) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 1008900883591462956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 837764092583575592) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 126450951569462) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 6493920523659648335884) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85771907383428) (lf 136348502523958) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 14630469672) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1026932871938097228) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 6125057704176870785044) (lf 3522841) (lf 3522841))) (node (node (lf 2214846491) (lf 136348502523990) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 119858310889516) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 936849887629803542) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 837755301658050588) (lf 882806693175001126) (lf 10000343173)) (node (lf 58826892337187) (lf 837755298369716252) (lf 58826892337187) (lf 58826892337187)) (node (lf 130305886871693) (lf 16643981364) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 738665108095631368) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 105557411659787) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 119852807651368) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 116560715481146) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001695) (lf 8559982881516640485388) (lf 17249001695) (lf 17249001695))) (node (node (lf 1543675913) (lf 12483387450) (lf 1543675913) (lf 1543675913)) (node (lf 35738356211743) (lf 918828887084269612) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 126457528238156) (lf 6241755165) (lf 6241755165)) (node (lf 3408169) (lf 7010555462912068419604) (lf 3408169) (lf 3408169))) (node (node (lf 6509830173) (lf 1117015860944044043) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 112155286749236) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 1117015860944126048) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440987) (lf 828753601236353050) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 1026906486276390940) (lf 972878686393663536) (lf 1237127)) (node (lf 24741897609229) (lf 112160655638556) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1026932871938015286) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7969732104954111623176) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 126452897726516) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 102260353220648) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1116994970223198266) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018081) (lf 7969759128750899150860) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 1008918473160097803) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421873) (lf 1116987273641377836) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690051153) (lf 8412724220483030745172) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359031) (lf 101165136347158) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 16644137080) (lf 12013854883) (lf 12013854883)) (node (lf 14027382921) (lf 12482723892) (lf 14027382921) (lf 14027382921)) (node (lf 131407277777063) (lf 134702523662358) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424613) (lf 972867685371379744) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155085) (lf 125353386082344) (lf 8560289168072744091736) (lf 1155085)) (node (lf 97318390243469) (lf 8412697168098940895260) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 7114244150) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 891813890416492552) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 116557561364534) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1026932871938015272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901717) (lf 8412724209487914467392) (lf 8120901717) (lf 8120901717)) (node (lf 3227913) (lf 6272568606372032331796) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 116557561544788) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 9150503889449974857772) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564909264) (lf 123152416637014) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522881) (lf 6494001593950499291158) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565637) (lf 7822194192156302082076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874094915720) (lf 112157300195380) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1621361843598311464) (lf 6051162634893771505672) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3506547) (lf 972891874627551264) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p33034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440e03d9102a1f701ec87d50fd80f643f2877c66d21dd439602590e4882701f420940a580ee0292050c0770141171633785c4882b01f420a441980fa106210fc061043d0876030821c84430184110425780f6095a127c07b049d094603d825084a701ec12950a980f642a212ac07b04a91a76336869c89a319c4268409f80ee027a04ec0770139028e03b80a2826f017c09b45c38cde170a2e5c66f0b95171e33785c68b9319bc2e444d78ce2135a269c67109a5133e33884ce89ab19c426a469f8cda1a7a350c66d0d41424e03c909282e301e40b8416f80f205ba0bac07902e9088e0308222a3671b6c35e51b18c4e1af28a5c05f229546be3ac874b8fee1d2a8d6c62b06660a2a8d5d16b17b946a6315828a85830a6406c83550581427637183d186664272161c29905850dce03183d086d70dcc35a836aa34f01bc06882630066021a8d2c2912347038416851a183e6429a874c1d5056e453a855c04121d11c5603d90aa81571c54055514d807a01748a6512981d211b406446ef8dde022a388c0ab22521c428cfc78b0df51e4e40a8792a33b01ec15380c8882f01f420b519b81c2466220dc07d0835466603082a90191465e05a80c70599465633f90aca32700a40455191816a0b428c7c0550799463637780868e331c64055518b8162030c16651898e2202aa8c3c0ab0e22204c37d80688e2f1c5c10b47fb90361fec32651858f3611fa8a1c04b023d1c4e06180bd22851ba600480ab0e261ba28c1c0f5230143062b384592181460602f81b7026d1e1e4018786a2ff075c147413980be04e2377c6ef015545f6023827703ae0802860c0ab09064304388517b86120dba8bcc687061145de07a8134a2eb14b424f85430a2945860309160848f01cc1235173857e0d6a3b3c81b0ecd439e02e803f21cd45c63d187730e1d1d263a487cb0e1945be070827f05911cf603b80e104fe1cf28b6c8090ef1288e8b58c0d0222288a8b5c10f022a29a210dc2a9043545a634691678d5e201c40d88188e831fdc3a05165816202f4035516380be03d409c468f8cca126c27f852f0d1d1bd637a87aca2c30aa48a1515fa1e615ca8aec20104fe066a3dec81b0f79202640588088f4f206c3d3515b8cd604f417647658cd60b6417646f986ae1be43b2515985b20baa0dac46f019104d602f81b502691d164098744a2ab06d409d46ff90061bfa09dc05f0275452641287648e13205438450ad8c9a1abc85687f88f1f19348a487da8e7b011c04e473b833e05f405580890ddf1c4440987068dcf1cec39e86e70dde1bec3c7915500d11e36401878c8e9b021c1608709102a1d32035c03f00d5455e03e846901911d463778750a2ab00141e6515383e62d328a8c2b5229f018410d47258fea1c92390c8150e411e2e409878a8e272054389417380f205ca8a6c0df00d5452e07a8134a29320943fc420b80f6082a866c07d21991fb640d87eca28f0aac07082cc8e2f1cf405586ef0e2d082e15882528407080c008820a82ef01e407e8176a28b018415a914383aa086a8a0c013227f00941004817902e1aba89ec07902ed1d8e33883b3099d1bde37b8762a24344843b241e183be0784331513b866a440289cc76321fe1bdc3dc513784263e1289ac66d0a0e181434e42e9820e07a4174468f897e1eb434786f58dea203a899c6710d7944c629c81bf0ae544be0488450a25b056c0c1510fa21e1d92895c8070eab206c3aa46f390121bcc3bc8356a2531b9c3cd84808eeb433c01346f98df21dd2893c1c506b11d7e412875ea24b1e9c40d87d0a24707041ac47578eae0d643798778a24320943a9511f85da434635790d10ead4476332868ea237126487f5119825e0bf288bc2d704260bea3fec7fd0c991ea640587a88f771eec4128728a22b1a04368471d8dea1c72889c7a5222320943dd510f904a2012886c7a50f6320943d8510b864e0ca41718250a2131cb4883c80b0ead441601080230b39440e0f282b304a144060488196a1ff19fc27b812f09d1194632890b4a1fb0ac412750fb855e094287cc627077e112287bc68b21eb15bc879c80910161f4a878c66f099d43be36c869e83b307640eb832aa1db0c9c195807b03ae0ac412850eb868e0c9a874c05d21cf039403550e581f2047a85fc38d217d438e03e8471071a106a870cd3d1a8e17dc69f50df823e008410350dd865e0caa86dc0b1016a156a86cc6dd21af0ccc35e50d58176030401350d38d5e1f7c868c80b1039433e0ec81db0cc54336239841aa197018c34e868307a143265dc832f19c1431e02e806a8f8f204c3e350c581ea0482861c66d0d021a82860c8130f3542fe03e8471082515ee2bd86bca17b19e4280868ea17718ac32990b9866e1af285bc653216b0cd435e50b38a621a94203861d2163144c857c6af0f7642b64128816a1570acc12950a983ba093a853c6650d1a16c4852c8070fbb206c3ee50a384d64286357874b0fee207a84fc653213b18ac35e509b8d4a14c42038518a13314b428a50978916124c06450958cca19dc27c868ea12704140b850918cba19642f785e9056e086a847d08f1ac213c46c0508f89ea13ec6a8508d8cca19e4347508b894e12a401350898cca1a3c31f82eaa10f187c59950858d4e0b7419d8314844707741578222a10714b43528543093e144a345c6650d15) (ReplayFast.packedGroup 6 0x3400e8200a5b302dc00d8136a36b1a9c03d8079063637948da52d7866601dc006807b003a436496ad1f305214b4e3f4876aa5a320043f085aea59f003400e8206a59b487c30946f78dee1a32965c6a70fad4b264e9861f11554ae635392b8a58b19e496252c78ece1d8295dc75d25754b1617e911d0def1bdc40852c385b2447a960c6f5097d4afe2039070a57b02e405682cca46f48dc3ff5261a4c212f295dc8110d193b1e0bf8ec6a573187c120881722920c520f1c1e303ca198a95bc6b50d620b8c95ac66303ca0caa959c0b109294ac60748494a55f08dc82552ad83620c840b752ab88761af2954c2a705990c4e35383130ff54a9e852868ca54b16342d952a38cca4a868b3908c86030c0c35042f985f218fc180529f8a2210223a4c25d0e914a7602581248e93021c3a48246a5371c943858088a533069c078815ca52f126c85952958faa2072949c07b05620322948c44524cd4a3e081913ca51b072c12f8246a5171b6c3674465858e0ccc3158093051d0f3623285cf07994a260d780fd81fa04da943c1b106420ac41a842d38506038405042cb85a602cc16552858136066a941cc3f25032b142fe8c34a4fb49f41ba527f86720dba93ed1c90b0d49ee2c585b0a4f3126427784bea4ef1b8435e412781ee05ba091c127001e048a93ac3b309ad49ce26792718cba170a937c4a50ec549b625284cea4d7141492e526981c61252933c0e30141499634e86570b89498e16b875d05d549863d6881ca4bf14b42b9525d894a134292dc61b241d49663d387dd0b5e191c25e5257894a135292ac09b24a705a40cc52518772135a927c6e30afd493640087e90c2d492e1df85c8a4931da48838764a48f1504293523b89e248ec25f52458fa215ba921c399099d49060b48526a1e30ee4878523f85aa0bb291ec597004d48ee3d6880f223948e63df92378f5212fa91ac61f0c2d48ce24083a30f0a1e72918c807223948be33791b0a45b047426a522b8b2e165401352098a724822914c4a50a49489e19786bca40314bc900516da2da0d62912c74b0ed5488e08b8186a44313c4906521f8fd2200290ec33906b1486e8a48728a4331abc31c911ca42f205c16c9149063548568b3868aa4270b6418d521183ae0942907c07500e64812906d1672239481e903872ca4171b2c193520980e201bc0e08184a40f202488e52058b1a185a901c4750c69480624d8518a3ff003c10051fda2760cd40648077032d47ee024809ea3f3105c20d838708a147de0258206a3eb0f348cf8068a3e719bc1034ef5805e035411b80689de33bd42eb8ef0a3e30ab48f7c46f0c6947b6315844ea127147c84951eb85560b328f4c16f02e6041429251e781d20b322f2c50d0ab517862f085e50cc547968a6819287230e441c78662a3c70aac1b091de851b0a0c14651e18fd61efc28951df81d20b428eec4590f21476e3fa91d98042047a8ebc3670d7947563d18482a3a71bdc17e51d1801e431a8e7c52d0ffd47360dc8350a3970d1406451c9855606e489451c78ada11fa8e2c3790795470e23b8372a3830b6418a51bf8096047c0938021077208228ded15922420c528ddc42b011146e624c9188a36f0bac3aa877706ad0a1e14382850d7946d68a4881686c70d8c35e50cba1960d421c2c38506e5464e8678208a31f1bfc03451898de21d4a86fc041218d432e15c86cea1330de41e6446b88d60dca146c44501410a2614686bb051119461da86270ca2170a34cc3630d311ede3db87f8904b1bdc326438b8d5e1dfc1ac438987160e24331482383521e4234cc6990609208622d8480903f1b64861481b85f61d7c3a94819807e431a40ac81d0faa15ba3a6c0d10066098c037874c8ddf01bc377471780b21c5a39dc0cf0e75204e06e84808dcf016c373480b8cda432a401c04b21bd1ff622b918e8fef01bc8c947f580960802034c05500d1185635186148c2f1a8c30b46138d46184a308c6a30c21146e352851a8a2f1a9428b45138d4a144a2d9c6670b650576038815c811701bc045415f80e2057a1e6c05b0799021e03780868797016c1e5421780b2085a10cc0590431102603a8408811301bc044408d80de0232177c66b05dd0bb633582ec85e319ac17844c18cd21302262c6690989130e33484c2897f19a425f42eb8cd60baa346c6650d190c5635383148a331a9428c45158d4a14523f8c6a521310c6e353831a86331a9c18c43178d4e0c5a348c6650d2112f633484bc8b6b199c2da45af8cce16ba2d8c6670b6101ae02f806a8fd7202c3fe47b590161ed23efc80b0fbd1f5e40d88188e57206c39546eb90061baa3c8c81323111b9640986e48f03204c3c8477f8f021dfa3b7c7810edd1d763c0875c8e871e043a147318f021cc238fc7810e3d1f563eb87d48f871f5c3e147b78fae1eda3d6c7d70f591e663eb87988e5f1f5c39747e98fee1fc23f3c7f70fcd1e5e3fb87968fc31fdc3f046f1904a1bc23e6c8250fd51dce3b987cc8f471dcc3d147898ee61e223e5c7cb0fd11ce63e587388f931fd43e447378fea1cda3c2c8150f091abe41186ae903b2084357481990321aba400c81f0d5d1ffe40e86ae8c9b200432647f98ffe1932378c7f90c99002637880088ddb1bb400446eb8dd60022372c6e50011086e030821aa2b319ac8ac51758d4a45d289ac6832269)) (q (ReplayFast.packedGroup 6 0x17411482351cd53a46030805d1d22413c113902a9d031a0487783f11d0139fe7cd8e7f02863fca995c28121b14ca643b812f10e13e7e1158227202d3a0602f805d1f3e3a040a18ff4a64f18a42e55325844e3a42991c06300c24c862c985eea63f002c00b8206a63b21f4438886d2636141c43a531b89324b5488690fe87a31b8433680c1017e02bc16683d125614b5608a92788e2f1ae496a4297852e1c5a98cc65d0cc2079a98bc32f064d4c562678124a627463c3cf5311870e104a987c51f22794c360f0914ea6170274984c3310d791d2614a8748a60f0e543315305820204da981c18b024d4c0602585c8a5ff07148b68690a5fb4bd433152fb8922161297cc33725ef065c0cd80f722794bd623a839508294bce33b867919014bc640087e90c211f063f487c08f9b1f343a945a38cce1d4c3ae86f11022168c34552eda5da043c08a8a66a5db287c0888c0aa5d74bac419811510914bae088810f11853c967928f2709be3bea96cc8070fba16ba964c7bb030946d619686bca1af1a1436750c38dc6435a235c3ff08d6100a7eac5070ec53f0e2c685ae9f4718f431f92e49e6f1aec35983709e471aec0cb8195008a028244cc593113110ce312808510021e5c21943bd866e18ac04d828e87570eac1de802693a7012405249cb892e42b2470c66b11c102ee05c801d229e20ac05d807d00f618d448e888b1396274c1099031208618348264ed98d061b8434f4eb58ffe441c1754121824224fa4c5c7a50f6213a20bfc54310dd0486090817f10561b8c28490c292ff14f408892ee82ff05fc4ef48998c06170a429c67d0b1e42b2426c3390da104860bf89df10f20482102c6190d7904864bf820510560484463884d10a504861028120909b02ec05b80791316156c426412190561a04090889892ff20ac37086810d3e150437080bb0172181431a86ce840b20ac37080bb017208142a086810d9e1a7c3028634913b01f403c8528840b0814415891d25b202ec05b889d0ab621ba44ec3350d4301dc00d800d00f2231c42142058d021b8441586a10a0e0812437c12f1f4521360ad8fd4840b20ac1028121017602dc2ad8079114220c444e815b0a863f52102c82b118e1a0445581218dc21a7c00d800d003a181c1028121109a21bc79148d585ce198a130d2950ae505fe48e92d9105622ac43c817f10d2235433280b900ee01ec00e80790a66056c16e86a71f863ad47aa82610d5e1dbc18b82f5229e3efa0bfc8ab105621e4434897f1306090430f82dd00ee006c006807b0a7a46d476c817f02423cda4bfc97f10f221a4353853d0cf2199496487d7100e13fc88e526b891a161a7a8c62f0da93c5e3fc8f098f5a12f277fc53b24193bde0fb91589d6f101c8414ea38ab61b5274cc2ed131f1d74408911c92e301dc03d828f051218a4967492f8a06133a494c5b1121f1f843ac490985ae043c176490385ae0bb2479cea31d620bd475b48e1a1a2456246ac8c713552206403875522b121be43781ef03ee2202437c86f03e2237245dc58d0b6120ae4158308916b01f403c854f0a5120ae4158879866a4b7a431c0770036003403c884290bf13f442cc49b097d210e0928198907b090430a4837820e0662415c0b9003a453c37092d910b2210c4158837021e22d241bc6e1118e043c45d886f11aa056c41b812f119d20de03c8f51042644d4470482b8036003408f80b9003a453c41e88371056141c429812f24a244d442f820710c607cc1098f6c9087006c006811f25b201ec03c8879107a210c41b82dd05da1d4c3af885305ba3bfa463c07d00f24b7243cc8c70036003408f92d900ee01e449788c70036003408f80b9003a453c05690c725b201dc03c8e99025e23cc4818f0910f1240e0df898e91e7231c42c801b001a047c93592ec918f216400d800d023e02b486392d900ee01e447988b51d320b64176875b0e5e231c2998539121249ac48748c7918e240c0df8143121e141470f49038306056c48488ff8a0e4972463c4ed028a49740c1815b12112166426885911e620f445a88ff05b20bb43ad87ad0a7a4bbc481484d909a044408788c6909b20dc08a884c90b301f403c89291dee14f42978843106e216416e82ed0a5614a43a9849710a615043d8867f025e13cc27449298036003408f92d900f601e449488c705ba0bb43a9875f12e23bfe33f812f1dfe0bf277bc01b001a047c05c801d229e02b486392d900f601e477b8843106e20ac16e82ed0ea61d6c3af87ad1e123c5c706812f10a53c5e16e8143029e3bfc17e863d097d3c267888e111df20bd41158f1706c23c4a77bc01b001a047c96c8ef700ee01e4497ce99025e24ba77bc01b001a047c05c801d229e4b649758f089d333bdc74c817d1df14bb696c80b9003a453c784c2dd00f601e497882ed0ea64bb477f812f05ea262c0ad8f089dff3bfc1888ef6a5e301e446a88cf02b604bc77b52ed85ba1d7c8a4831702b6262c88cc67f22314bae05c801d229e01f403c85290a56150424b854f05ba006c006811f25d64bb4176875b0f5a13f425f52eba5d6263a977c49909e612fa976c0ad001a431c43784fd037e3c6c7888e110d3608bc78e52eb8a7a19fc09784f3022213a488684bea5d314dc3ff52e7880e185a972c4bf25c70bb4970c75d0f5d4b7e03b8079032d4b76252852aa5b7) (ReplayFast.packedGroup 6 0x39241cc86810ba60bd417b897d263e391a34fc68121dd0f261988e3484231e1437e412b80be017489c40679216141c033812b0c0a271c443420f9c7221d2095c90b00ce1a6c095806100be00540058f81027e0494797412b80c201747334067921600540058507024a04ac033820f00c2017c1088efd02923d6a108c143027e3d2a107c06100ba0054005812500be3854714813d1c81019e48585070dc20f4434f812b0d2a19b41078067045a04ac114801500160494031805d002e08441e48e171c3a384c1b085d3040e386c99182f512290f26108805d0016005c09e83c91cae080410388298c5243621e4c05d0016005c71f932b0401084600a800b024a017c02e80171c1a38b471392eb06ce4572033c05f00ba019c71d420f802a002c092805f045e019c78381491ed104ae43e887110ee41ec43a4067802a002c092806300ba04ac0338f49027e3a32095c06100ba3ccc09f8e7080cf4ca400a800b024a017400b80672646081c0958e21025b04f4728412b827e089c795406788ae4ca400a800b024a0174029931d266a04bc096812b105223ec48a81150422083c1e48e2101ae019c374469f8d021a7a4bec91512fa26cc4ca8535093204bc744533d840e3ffe31486bc92170f4423e806300ba10043038887267a242c0058017040e15c41138ffea67b242c05f80af00c2017400580171cda207c34086d90d3a4cf4726860705a239ec1038e5f044a41f299ec05f00ba38dc994806100ba39b402f8e370016005c30382071cbe089473d83611d0e0bd445881f312214cee17a8870a673126425e490b9216221a98dc60508013a3e4e18e29028a39024e1c06100be26be0a3814f1eb5242e4d783d108fa018c02e890b08021a4c88d490b8dc21a74747890a935f0f4423e806300ba002c00b93390802270c3038207263626ba99cc8d709ee232a4e1c47d00c60174200860713854c6e0f980af017e0b4402f805d2636395c0a38f70a637018c02f805d0456389c98d8e5aa36f0b5c8db503589be3db2804d009046240d299bd18905d5271e48c8213138d4cd6458821311bd4cce11282271cf54cb648782eaa63f1b342f843d187a20c0c98f4fff80be0174749cf7b1cbe050c7ef49af8016005c10385711d263ffc27b887d11ae07cc4d7457180c2017c02e932c87a31a042b8806100be0174370869d07a2242c996ce6d20ff3e140a18fe8a0a3018402f805d20a238a40a68efca0a3018402e814702823852749c06100be0174749490b8c0e3ffc0058017040e018402f84f7121621f446b89af025e07cc7b64fff8016005c103806100be017443b88cb132207cc749ce53028e3db21e8c6e10ae21a0434e83d11d1f1814996931c9c7325f410988fa87a31b842b8805f00ba002c00b8e391c6e3a3c994868107a21a7473d82252666397a71cc5711c72017c7d781431ffd38e63708e390ae2030405e805f1d26156c34083d10d3a3e54115887710fa21c4436903710ea12941f384ce9d271b84749902d8d021a72749c00b002e181c103932907a208ac113901a9c7315c4030805f0016005c4cc8e391d263ecc8289329045e089c83f902d2667181c1034e938ae226647498e3900be053c7b353318d064cbe302869ca65b13dc993c90b1366084c43e4e938ae226640a38e3980c6017c02e8e931c72137c7454e4f80ba0714727531f8ae2207a98ec9951202084c43b531b89be266288dc05f22364c6c0a3814f1ebd4c6e88d805f1f42050c7fb511ba236017c02e92859d0605147175139a21a44e470c805f00ba474e09e8e2ea273017c886911b80ba3912886d10d02860524781510d9e2a420609f8f5ea0fb21f40e28872a0f721b481bc53526354006800907b0ba241f2800c5d30bae420273ec2251cf93c0600580170c4e18ac1044e81866e4a1271ac16903291ee63aa82ec8aeb26340e289468ae33a0434d84ed0a0e38d41f2857110ee21f443a8535263915c671a86d906060f442ba89790ae115d63dc86d90aea25e61a38925865a0dc23dcc0150016049402f805d131a25dc48588d7022a04bc7808e0d046e3c1a2bac6d912f224943e88755037e1ee42ba91590a6a23bc98d892a92f300540058125200206fc3dc811512f140060f4806100ba400411382291c411ee645888cb118622dc419812f05ba19fc24c833521fe0dc43dc833923a5249636c892506e20ce481b88b11196230c45b812f05ba19fc24c913905f940de2ba85350add402e203842e924b0054005812500ba005c199833504024bac80545758db225b447d8925037e19fc09782dd22b221243a983350ebe0bf419c83d106e115c600a800b024a3d2c7d88571118625dc4bc91590eb61f542ba497983d207bc0f98897264e25e2805cf211e5608dc70950019e663c7c1198f2c8ae315c408a88d68ae314d42b887d30f6a0454458911b11953ec64928115116d3d2e030805d1e3a3c441178e109d233d0c70b822f1e5938d6031805d1c6a0ff24a1c977038a250a71ac3991c6a21dc43e887510e24ca433f853509323a26274910d097938d6748805f002a002c80585c11c6a3ec40929001027a3d2a71ac6812646018c030805f00ba40dc7448e351cd6174c4ca812f122940de33680bf015e018411b822f206e0b4486c82cca0174c7c748c06100ba3a449968e5da01608bc72e532d80c2))) (q (q (ReplayFast.packedGroup 6 0x4fae24780c8a7d3045417653df80324f7a9f3c66d0dbe1af29f2c4f51a951a3e08a868ea40b186c90253e388fa09f29f0c161032d4f7e060841aa7bb0e5420d53db8db6435a9ecc6dd0d9d4ed6351858f0cea1fec9da53d7893235da9eac6850b2617ca961c6a70cd64b0a9e9c7ad0fc54f4623a82b327994f3e34285f2a79b095c012841aa79713ec2788d7ea7930b5c8c48902a78f0ed444c53c589e230729e1d11d2783201c9b3c7550f4e4d9a9dfc64b097d4b9627692e4a77b4b8425f53bb83d20e642e453b9842e1a42903d20726ed4ede3ab8902a6eb0d1c9ba53b5900e1a329d9c7d70ffe201c883873b0d194ec63008593275d26ce30089b2a75f1a0c2f453ad8ea60baa9d5c2f7100d444e24d9201222612f28d0c5fd234148ee24c923a8f9f44443e753a98026081a9d3c64f0d794e9600b80bf04ad4e8e1638292a6eb1b749ba52778cda49da879d0f30d214e86909912122b14e7e3f587ef0c2d4e760eb85c8a73718142f55399817e009a9cbc48d272b14242bf523b822e48ea9c9c3b50b9148ee33b923a876f0edc22853918eba0bb20e8c1d121194e3e3d7875d12054e3643e908ca71745b4846538983fe17229c3ca99022e35ba9c2d10705d94e0e332866918214e068838902a6ff13bc6c9537d900e1a2a9bdc4c526f34b84178524d8cce49329bbc1c103054dce1f89372a6eb1b54369868522dd4dce1ed82c8a6e302cc0588257004205ba9b7c6810da54db60e08d0ca6d7075c10353698c36359a926c6a30c3649329b3c4bf0c960bb290bc6a7242d4d96404872ca49b16349265363a2ce1a425eec6a70d462f729b0c4fb09de307a9afc4f524194d7661a861b18753a360e08e8c886714fc21952ff8a024bfa4c6c5f713191c5e35b87168e9303443a4481388b6204a89cc61b2271022e019808aa5ab14d496a50818292420242fc52f10bd46ee06991baa4ab0cc492a41df83be087a7b5c4551ed538d60188e34a54b186c95252798a6a49e2146c0e305191fde06687f6a1d70cb487550bd8cca42f2892c1b3224940b636c902ca12706cc84951158db24452854c2af21514d6e296853712b94d6629f895ea6af10fc13d9343a6864d440505355882e1054252838709a94d4e20b8415004a0e4c9208254a6a30044009934f84a2031c20a534d8d661b3c36a86590642149a9a5c1690a514d2635d934782d2149c330832aa68b01c40399212a66b1acc99a5343816602d412880250829483e4e8920f11d1487e23d82b30191483e335920f0d461864454880100de01cc3a5826d03de2222907c6a30c3218a44e2921f241d4d0632d8324a67f07dc13646f58dea425299ac5030afd4cae0b490eea64f07548a75323822a4bba98fc4cf0cb21a72987c5f903e2188c93d52d98552088294ac5f903e2188c39fc23924f61f7439f51f58042003c10351d783aa087a051c0e3014545be23a82b30c69457636d86d29d8f14bc7635139873e4a92896cfb91b8a18846a14fb98c3a186c69e4ec78a7a14ec52b4e4f9c9e3b1c7dc42d181ca0b42892c105261d43ee2b68482a18b00fc86250ef894a149a83ec1b3024d41ee299912ca0b7198c1c490098b36009a7b5c37b083e102271cc1dd21f5287e804822b1c71281e7b58a1f13ee07cc5034a1f83de07c450f4f6b93c227c40fb89e2834f01c407881a70dd13d9e31085ae931b19d42c592d90d1925de4c6897709ea25b24c6c4fb09e226327b0c2d721593d2e24a83fa9e93030405f86349d7b14bc24d84bc852f072414b4e8da52a15da744c52102e139f610085c89ce315f435e4e4f830205ec75e4e47854a0a7482d4e39844e406271ac181019e022270ec5c31c37197426a49c784be1bba045c263011526ce2c985c2931f2034348498b86d2475a4bec241210925363ae82f0928f19dc88e4943838215da485c68d10fb44ac1764297844a0a5a43ad2bb120521ce29788588f0b263c3b2473b8c7e0bb20e8c8070eaa240a0e7c1d1039e1bc237ec21311191b9e2c6861b0b6117c62c985c48bdb39f4738457590d607044a844c180e21cea1e8c58b0b5d0bde3aa82f0859317c432b85ec84fb18ac04d845084330e042044217900e019e3aa82ea800f07cc8ac400380ce242c001869b0c0a2464030805f000e251c439894d025e084c7c0400780c2017c0038575038a04bc9938f80800f018402f8fe71ebe04bc98e40039216141c001800704fa04fc0a1890b09da0f4423e806300ba005400583fd0732086410b81251e9621d210bc49909821e9c3e882168433005400581251e9621f210bc5350ae5001e13e8003027e050c48584ed07a211f4031805d131a141c1fe896d073214d42b991250989000e13e8067121613b41e8847d00c6017410c80030292141c1fe8943073215d433f849913161302001c0d700c6018402f8f671ed23d8c7ad822f08ae174c373800305ee085a001c007000647d210cc3d104fa035c033890b00c6018402f82c91ece3da47b18f5b045e115c2e986e704320bde15282a31ed61b347b042c980c2017c00a800b0292141c0928f071dfa08bc83e427d80ce02bc48580bf00c2017c02e801500160bdc71d8e291c4a141c092907d1c1a08b411492eb1c5a389c164827d22de066a17bc067121613b41e8847d00c6018402e8919025e251c4c685750a0e0ff47278e511c82) (ReplayFast.packedGroup 6 0x189c9ef867100fa197425385c90b86106c05a846908a2011c04e908b26160cc40ec818b09ae1a5c6e753758db2519a901c6d90d024dbc367834d240505fe6de817f29a94d0619693750dba4d02a86c4d5099e041c27694d2aa1737143118bb4aa131354338807d018e02d4205846908a20114985809d0d6a046c0c590d5256e1b0488554d59b521a9429685010cd65352a75c677285153566e28bb51a574fb431191668d330efc26a862727be197c2cb839529ce106c07b80c508d253ac0b8417f9b7a05fc20c8d2b07260e541c384d5099e041c27686990c32534ea6a86390c8a3a6234cc5c90d32170a0bfc627077e05fc20d8393072a135426785c90b86041c276869983d217d49d5417f877e189c2348451081602d49ef867100fa05fc26a84cf020e011427694d32616027408d818b256e009a0bfc3bf0c4e11a422880c7016a4e746de93df0ce201f432e86610b92170c023930b21161ad40ec832525121a640bf4067a14e201c3248066aa0f18fc9965505808a0272a81c62110394eae9d58690a4c707dc9314d2b8a6e14b469554b3902e4444a59550183e60bc29c2c1bf0305481e29c9377240e4e1439654ff8cd61cb439891070d5e191417654fd921e49ea9bbc53926ed537e0fb94dea9f707dc0f98aa8a9f304bc7b954f79742518c64554f5a9ea14c42968d38a9eb367c29b8d2ea98307dca6054f383ee07cc55954f1808a038404e54ef8bee4852a76cbfb0a623082a55d4e70cb617cca558e39056a0ca2a75c07d2812009c1c3845129d3062c26a54e786560c9c1588250a9cb539450e85331841539629685391435535633294d4a9c70b5c74c4cf78cca4832672cce319ca14c467b4ce38a5a14dc67154e189da041ca0b52158cca485239dc6650ffe441c26784d509da041c39d9428a9bf1ffca6ed1070fbe0bbca6685b2a9b70e6495354d983e2508aa6bd0a50d152e96083890296472e940f78b22a9ab50a43ff93858c7e4e12a69c6570ce6492c88e81e927552c860f78b20a9a351fc95254cf810a10c40c394cd8732041c26a54cb92520bc2a64cc310a72289a698cd310a6e14e452d523f820e48faa63c53f13dd34c6698853f15095316a628bfb0a7e2872a62c5370a722852a61c4a5009e012c26a54c18cd6498aa5fd10728c14e769ce8250a97b127c5c054bb8ec2201c17d868d041a17d416454258a5a5092379c6f30d1952e68418d52a54f186c9538fc2a96f127c6a954b5a1063012a56c52f295952ce6df8d93210636aa784cf090fc552c624d94af893235e2550c1f703e62a82a56c39f22255076a0e868aa1a7434c7e154aba29e17caa54c115097d4e762cb939ca8af01f4202880710221ef43bf920106ae0564a2b549b8eba526aa53c39f24c1529630f881ca947056411e832aa943126c930523185ae1fec918549f873e4962a4ec1f1214d526e31f82eaa93314bc29a8c20a92f14bc29d85351a4d525608a93c2a6a70084128534d89f6323275ac66b1d692c2e0f78b0aa6934d249a984752699524e11e9204a6830d1c9a05491a5c61312a47c64b05dd52363ff910728b5522e0f78b0ca91305ac1a785270cb21b4a8dcc2d72371521e29a8a34a90b0b5c33e86f0a907186c30f8b48a47b172c2e283c3247952060f98aa4a7cb4f946af547f921e0bc2a3ec33102d2149c32e866121da172421e8196a8f7197c8765479a71e49e29dec499277a240a930c66924c151de334946f103951d60fb941fa83e4232a39c1f7042f0b5c10b911ca8e3447440387dd0eaa4a9425d82f0a8b30cc40b4945890870244421546f8f5a4c8aa36d2e3264551ae0ac8182a8d304bc3d7871f02a1519e34086cea85f19d4a175465808e0292a31c1f728c30b5c175534786624d1a983c393260d25364a686aea8bf0cb493b545d89e213ec6bd545b83ee0bc25bcc61b16f12cfe30f861d167d4d460428430a69f4d3c9a89343066205a442154598a4e194c35e54578672442a931d2630d5d51563ae82ee96f75154311862116f551565d786251a752de630f861d16f1514e32c8526a69f0084011934ea8a313eca27c11727855136a26944f14a614dc532544f8a7214fc688544d8a7614d429e8a58a897011c04f5449921e0bbaa23c7e30fca1d743d6943f05dd51169e593c2a88711a42bf53c39f464f0aa20c4fb0d4619a4906543f8c96130aa1ec0e3013d1f363e68616a877240c895d12b0d1550e60f482eaa86f12b40b68526a86b07cc93d54338cb643aaa18c469082950be2fb868ca85b1d6c3ae87ad0d5e190c261542b8c422632a14c66b2419509e1c6847108294d069a086d2a84b0b5c24f90aca8471a8c2c6861b2843434c2d8541f85ae085a978c6a30b1a186c978521ba4364d12082c393020a435420d4435886a11a426784a7094a106aa0ec8070f7a420aa0dcd9b09ea35d2a0cc5430d4a0982a0bd3ab2239505603e908b099e13441c3811b004d504e2a18260a82304bc962540f883611a4228540d837e2932a05c6a51b5505fe6d48d9102fe3292a04c3c12459501e1999276a48713b4921540581ee047aa01c6650cce30daa00c33b27154ffe36c936ea7fb19dc9af53fb854e095a9fcc0210046095c063841aa79b030c06293cca48b1ef492253f78046004c09253f583324fce08382eca7e312643f553ef85ae0bba9f6d08d1949)) (q (ReplayFast.packedGroup 6 0x62c0bf84d69647503c227417f866243b40ac85f503d2189c33584ed07e21124228817f22fa1a8c1928339164652cc65482d705d61d74357910b8a5a36b2591c691100e1d543de946125fe314c8ba8c50852f0cc414b8b23094a231c99581690aae13542958107023604746be8415004a539c16a865b05da1d4c3af8dc10db2324c885833927a94e661538250a71b06cc9db4b2396464e349cc53d5a23236029ccc4d5020e48fc3358dbd0d46324c16b82ed0eba4e6435753c78b2a164c86a8634a7734fcc36b4b23a71a197424b8297247e37046de8c9327322c8a180c6d906012c8e16b86a30cd61abc429875d05d607a42e3860116454e669e38d9ca71b0a5c97e86d91b810a5e1988297094a231c9958169099e13542ab852b09da041c08d811d1afa105401294e705aa366474c52b78dba0d1c885d10b065244fe15986d09b3319dc33c8c789afb05a419892fd081e1afc36292b72732442a14bc297099e13b489f923f27190a5e6cc83310cd6125ca8a923f19ca0ce40dc86cd0ab611dc14b84ed09ae041ca8986a319260b5c33c82ed0ea61d743aa86f1102252ec2c790951af90a5e91f82972a1d33963308659064a0c9c0d9855b018e11ec9ce86b30da10a5e351866b067206e436683470ab6324c229847727724b1433c95090342483488e8ce5100e201440887550ff61d7c3bf82eb0b1e0bec1ab820d01b24f544e48296aa2b198432e83310c4e4bf492586c521da0c940d9939d2a1b031c2ad4d99a27e48fc6cc84cf09da4e36a8786a309aa041c26784ed2a1a4ee49c68756a4e70c9488186629b3344fc91f866b0cb254446cc84d7020e544c3518c9305ae19e41768e990ea61d743aa875f10221abc3bb927319ca1acc369833905fa05141ac55139afe13e4a874d998cba125c89f923f0cd613b4a8786a319264ee433c911d241a201c3aa87fb05d6163c0f485c70c0636642988d32a7e70c9415993f2aa231b741a386d2aa1f19ac69a8d9b19221a9429892a0aa1319e49c58ce524194fce33086590da60c94359939ca77319ac31f82d70eae483289fc3310c4e4ee426784d528121a6634c90f9089e0fc40c593f28d33189c34c9509249644fc20d53b98c4e0cc432e86612496170c87693b921f2113c0c583f109ad4ee633083310c4e197492590ed0b8617d40f484a7083611a4228818b09ae13b49dc82d71925535633782e30b2e198a98fc5070c0e4c7a922c543248a420a91fd23f0c3a187c5be54cf9b52187c5cf54b39b9e187c5dc54a1a942187430f8b7ea9432edc3128d44a8f748fc30e8d2ca8cf187c5ae545789da135a6eac4970c963752a22c659098e1a72a1cc1ef05d550de0ac909aa85b50e42e353f38b8651ec2e553ed8c3e2ea29efc497099d4f1e2988d36a4e7447434684ed0bea49ca9dbc0c30372442a9afc2010b8d4d3e31393c6a5fb19bc3139308a36f19e49af516b820e3a626ead3f309a91d5e642853118b90c76867820082ff05fc18e916b268236f46b585350eae282c5b7811728a207045db86d926de0ce49db8b5a8eaf37140fb8a951a1237540e086d926de0ce4652875728c145ae18e817f06624d046de8d6b22d605a49208661064e0ce48db8b9516b60b5c0ca810725c649e241bc66b0ffe2004883874b05de09b403f8836a36f37146848ca503ee46dc15f8b32a2d714d48b552ab820e06528b5d50b0cd637145da8da903ee1a943ff910728c2329218ec17f063a0e649558dbd076a48fc6b585350cd645aca16890319494aae18e8387073205fc33583311b7a0ed491f8419082a05a49a3847526864dd40cc81071ad614d4a169445240f2edc6538b35240707bca30505b8cf250a26a1c6a529410c760bf831d268236f482d81d9247e2ed48b58a951a86342404281c129fe062282dc627240635ac6eac535152a51446e7431d82fe0cc418e81690a4e197433090ed0b92189c9a4431d9b7a375420b923f08ea4dd418e4c9f8cea19e464f4dd59b7a0cc43138dd51ad6480c6e78da909f6416c20d83950b8617242fa81e927720b5c652505ba68234245da80c7194a4fb440394570eaa0994a304dd58c4e480c6de831d863a19ac6b58dcf1b5213ec352920d0ffe18fc33a910710120bac6e586911ab307a42c989cf8bea171a4c6d347269e189ca3e431d8a6a14b46ac417f8ce205fc252932b0a4e36f490394b3131a373c36c936f25fa0c74955498da8ce1294995852729660564a1b83870732542c252867100fa10146e28bb5139e07dc4c68dcb0d0a416c1e094c300924f7c6a180851ba9416e01382e320b552cea85815909aa041c54a853929fe4e1629c9384a40f05fc6de83b926824cac252852702b219c4a59923f03b24bf4903950d152d4bf636c868126de4dd418f92fca96712949a0932b0a4e05643139203152a481e6e784cf09da135408392071a11519e9958a94a7bf0764a85866b103a1e643978d43176a533c54a523f9a8618945da41d98a7214dc52e417f82fe0764202923f070e106c23a937527be36f291fc17f03b2542c338866b080a36f49ef868126ea11d46d4841b0d4a14b41c983950ffe13543319107247d4f7ea858dab0a5a4f7a0ecc1d9077e502e1c3841883b3076420b847526ea373a9efd40b0cd652ca985d461194d480e4d9920283b3076426785071b9d1a5e3da87be83b3) (q (ReplayFast.packedGroup 6 0x5fc688950f103a1f0c47c8d7c8b2305fc688866b2a1e52843ff9107240d0e8e0bf8d112a1e19aca50881d0f86358c6b68d19080e52e2086c87d021a0e8a0e5c1cb0dd61d1c12343a382fe3444a3d83a30b2213ec47b86a320b650a433b8c7691ef51ec3358c87173a0b5c90c875d11ee0baa4e7c6b30b9523de0f78b1c8e4b075c9cc459182fe356a1d1cd9b02fe355433592211ae1046627f9494821b21f42c8948b09f6126c352866b02fe3444392881d0ffe416c6a187ad0f86441c4048399097e041c0868119074623dc47cc1592a2d23de27d849b2136447434890891ab2327a372c5930b8d0e8e1cc84fb0662167c5a883a302b2548c84489cf0d210e8e47b88f909f648041bd83a30f061b940f590888e4b1a94392548b9b321a3a910c67724412dd62a086d28b231a940bf8d1116ea4eec2c8948b080e140433586a5103a1f0c841905b18d1522e5ba866b171231c416b87ff220e522c175459182fe345a0d4c1c506b5057635290b30fd6426c0d4859101df03bc0ae53bb82fe3582688d4971a21420628990810a314d0e3cb87aa939f07a44e74c638d46416a392c6190e4a19e463147258e4a189430e8b5a98c7126c33582d7223a201c3aa87a70ff60bac75e858927751c96631861f16a105760ae86ed8e4a1bb287ad0f522392dd65ba86250c3a2e225bacd150c3e2dd259fcb3f26862d2a6cfc17f181d1fc624d87f09afb34e46be8d9f213636faa95c49b2135366e35286a31b35344668885370a5a343a688cd110a623552a93d2190eba0bac322863f241954966b5861f17153b2e16b867905f51d2680b90131d9639640148748aa47197c2cb94e6a8fb14d42978d9ea6030494a8b4d7d9b3e126c6b1487da5fa189c198887d02d251f436283270652198432f82e500f614ac6be809707864c040cc53b7816e4edaa3ec62728fa4d2a43ec3b510f9535624c9260a73b356c8ba8d50a22714bc889424d852e0c920f3c01703ce09340644e7d8a5a357246cc079003a539a43ed2fd0c4e05fc36e88d9164621f404b8015024a0c1c095487da5fa189c1988b2310fa01dc04b865b0d824e74192487d8c4e2c8c73e8077012e535443e539da73a02fc126887c9cfb0cc432e8661095e17240b290ec91b3009400985951cf9235e46c88d710f905fe1dc817eaa2719943eb538d985213d4609417faa2605fa9afc681068e544488a847b0ab602dc9c6486f882e1a66239847526e905fe198817f0d321294463932b02d2155c26a852b2a46046c08e8d7d082a00942ca94e705aa338c19c951526be17d461f923f282214dc61d86a310dd50465fb9411177d545660a8c3128222f1a437c86f179d1a6634c817f2a46545461f817f27724c7c9e3923f19ed54569e3923f2a2942060ac9080aa47546c61884f7183d5456a768c311b3233da9e3c6a50d4630929dcc6790cee2f0a437c67924291a6634c93c728ae4bf436e83070c4e0cc40bf84970cba12a4a8a93c70b8604e49dc84d70bea0fc419c8449080a548ca93952517a221bc60f5525aa4a19dc3458807100a1ef43d8908309d204bc5e25527aa4e30a4a94c543183d549ea92854325fe2fa2a92d2ff17cd548e0bf8c2eaa3b133c35992709d6f30746008c271d6e30eaa8dc501185d503ea078ac4aa2f0cc40ca540f8bf630e29f9c66526c54f1e31383310cba1984253924b21da062c59153438c4a2ffa98fc5370a5a2fe295bc4f7173142062a0943298a3543c3358c51223d33a603c807b0651314632582d72a1105fe1dc817e90fb0cc414b80270e770594a73429785c60b94013417f86620a5c0bf84a5118e4cac0b48557099e13542958107023604746be8415004a539c16a865b256e338c362931f09da1cec91f887d18a2342c67486a319fb14dc88f4c51a23a19e433b8c5099c70cc41949343032d1cee19c94ba82ff544c0bf8ce30e753396194832700f6196c95b417f99c605fc2a082970662125c2548ce5067206e41a3855b026e02d484095170cd6342c67e90b319d1420691f866b2102041ca5d82d727e5420691f833109ae13b49e3951d060e066c050803d038a42029e3d23f0cd6191416b93d5281e5422671c17f06624bf43628ce50d3105fe14b866f02fe1354083811b023a546ca91868127fe4dd4a8894d506720d349e3866305aa48fca5d8ce319f2447e335911ea9770bb43aa94baaa47546c0bf873b852e48fc39d5433a866544239dc4d5020e133c276873b2a3b19ac176951d0eba441c31c88110ffe53d484693d4aa430d1c1b7551f868e45ea39dc66b0c8a192c16b93d50e765422a8ec66b05da3a6488394f52a1e1ffaa8dc17f0d33189c26a811d099e0cc434c417f82fe544e36c931ea103420472253f3a7aa4fcc3eb94bb8eee449a0bfc33102fe125c14b866b29765424a7a866b247e543c40b91110ffe441c16b82ed020e06540ac9512a9771964a88817f052e52eca8bc5012a2d52ee19893b906721404a5d551982b20652a8bd23f0cd6338c62a867919f24832a5dd4bb038a4e2a9dcc6610cb24ee2a89cdcf1b5a426c8ba8d24aa1f1a943518daaaa13322c6418c67194e150c8594cf98d4a1a8c67c54bba47e4f549f9940fa85219dc64053f38d4a1a8c6435219902248629eac5370a5a316a0bfc6592a22129c330865d052e0cc431392fd2496170c36c90ed1646) (ReplayFast.packedGroup 6 0xbcc421913928c2327c63341e58a6a199c5e88c1f26c230f433f84990d46163493090ad073e0b540f28c02931b0b540f2484385e635bc086950b108635f43338c5119c9210e1798d6f1086263464fc16903ca2c161729540931b2c1464f4843821a542c1798d6f0cce3394280898c83cb05a4a6a833111b21cec876832b064e539c71c834f0022079442181e6a14b1a2c85288baa947528c84d4be5994e2d7c6418be519151a5e33f8696aa930b3c0708196aa2f214c3a94697825e1a5aa4cd49917511a5e34b8514a9b305a425294d90a565024a9742f385e60434a8b8db282a7089c0a9551785e6545c6de533785ae4cdaa8bc2f32a2e552239dc33100421ceaaa4cba90b1a1a8ca4cc667192636746178d8103ee0b5c24f91898cfe4624a304b1b95fa14c458d51b98db24dbca84855a990b199ca4c852f03ee35c464294610cfe46e28dbc5f5236d551e33f82d72311548e04b819aaa2f05a419889bf02d2186c179866d0662551ca9184a52a2e1a0408392b505aa0bb43ac87e1236e17d4a7d88baaa8f0bcc61753e985ae4fa2aa2c7ff220e2e7ca318c88906f07dc16b8836aa870b5c33f87eaa7e30b5c33f93f0aa830cc46cf553f8a5a309aa9ed13b059954ee944813900420b94a73553989fa04543ff911f0f524efaa85d50b0c3e186c5d85537873216caa9ac58d0c2554ce2968da2a95307cca5452b5a56a539aa98c5351715434e35190d2aa5f103c14b4d41887e065a179c3311a820bca6bec5351af9355e29a852d1aad54b66ea87faa953518448788baa9271a943518b9ca73b07dc94ad32d11752fa635286a31b512eb61099294957f163c5d642f3957e1b6433693090602141c17986a50d46524c0b48da885e713b433586192a46524c0ac939d0a6a2fa440e87ff0d5e1c743d691070efe0bcc24d94a885e714d408a9323038a449c0a882ed05e631da5f4c5350cd62fa440e849b0a6a54a63d694a8a73b35f4335881d0f864e72a91c3311ab305a46ac54b98eaa1c6a55fcabf1875504e857917497cb45d43e1817e957f52e40b486d90cda043498486190d460c04276850717ca14d4334815906061a7c2fa8abf0936504aa84c6d9222a11ec9b75413983a150c8ba87bf0f861ed40bf90ff16712f965f281c528255366a6a833111b2539c19583270022005c01082b103c60d3c06484a5108553562ab840d0a5152e619883010a0e3562a09cc0b180e3014333852d2825524e1988d599ab20b946cf4d598662356234bc69709d14fae239855aa5bb11d4983841aa227121c9f54cf983de2caa629c16925b92fa65f48cf918a6308e08a84da8f57101c1cf8ebd22261eac0ac87e929260caa55fcc23168a536455f43018d020c02a5ac39f29a9529616b849f23292dee5bc8b7aa92f539c1958021292d52861c88372a92f009425781e2a847199ca11548ba7a616d2971c11525c5367e0ca8197008a04920fac2b72619043608681f51b3d04360fa8c2f03ea30ec08681f5169a14d43348169066205fc3d68195020e49e460e4eb78c0e40b20bfc6a3294904360bf92fd0db204320bfc17f03ea30bc6888c0f0cd24f1c91f881722223adaa3dc0c705663a8aa36c47b0ab53a8e36e8ea2a86f040409c542d8d0a1b429ddc69721054dfe2398416a6bf11a420b4853a22214522c8c1c504c107d60bf833110a607d437092fd26be05a42c8937f1ab33564a73537f82d20cc433082e50a5611cc20a8013024a06529afc85303ea0cc49af41f583ea181c8db53018a82481e19c93fea36f0c0c34f5089809206626cdc49f0a8643fa6bec52d1ab535660088021260135560108025095d35064df816926bd21f608a946c83eb214c61f817f10fa214c9c1923f03ea327c67284fb18761a8c42f4ce5981a2f0460286a3236d327e29b853517e907d60bf887d10a630b43518c0917f614ec9c1923f03e93146847898c937f0d1c672485382fe21f4086833102d2548c4df94a118a235bc29a866b1b9e32a46ca86a305ae13bc24c87ff10a649848838dcd073251840f486030b8d31464df8dc096a311cc20a49bf821a21f40bf923f137e2c1429a84fb13792c16847923f074626f24dfc87d021a48fc0bf93bb1a6e14ec84789bd82d20cc495594d2931b35ac6318c7291f314ec69b459182d2263429445638d461f5a1d1c5371a2d043643e817f1a2204349c18b3f074630a40bf8c07278e488460943a382fe04341d18c1110fa300c6189383093630f4a9490b2874721f4086817f27060e8c9e3817f1a22158c2c893c7167e13ec42f48f7a5422f2a42fd2a1179d164659f8bf5080e20743e194b48ac72cfc9e3817f1a22303427d842da5422f321d1c17f1a22302459f93c703eb488460a415d822a217a086c87d021a36b4a8794a10cd605fc688881d0f320e8c24d859111ee05740fa84072166158c21684b918a1136e16b911e83eb19aca5087ff220e2dfc63382d728722c120aec17f1a22543c1d1859111ee126c33594a10ffe441c40e87c302f20c3c69c89bf137a2eac8598c9528c20b5c0fa81eb223e360c26d815c91ef4dfc6df45918746126c0bf8d110cd6543ca50881d0f5a350c25f81070b2223dc335950f294220743e1849b07322d443ff9107193e214c6a088f9213535066a085930c0650b264fc49b2a112d4616b9517286e319a47bc66b2942))))) (q (q (q (ReplayFast.packedGroup 6 0x53644df855918362ffc09b853725420c1c0978de0917705a458248af83ee512495248ad89da527426847f1823a0f361d4802681e707941e680f30b1a186c351842d05aa19843f88b8f0a5a22b42809470915b199ca6f47f1879a03cc456953f0fe122b65a28b4309ea4d823f8c3cd01e60bcc5e285010fe10f36079858d0c3610b4171865f0caa0b54330833102d20794920852b0aae10141be8107023a0f34456853705da1d643ae87e910221844902942f0c5e08f419486c50d7a22bc20a9427003252aca0a8c6109da4232457c3310cc205a46a0852a915b10b40f283310cc205a492085570a560df41e681070c361a8c16a911e879b10b40f2866102d214ac07982d52772546c1e685370e92338c19c94108e93231c32d865511ce53621e6c42d03ca0cc43308169248214ac46380f30c361a8c171865f0cb6195433383cd29b2338ca1386cd295653bc47b43cda54222c211fc6110f82145a079c58d0d4610b416a866705e603cc11f874916be2e645d0867f07991d261798667085a0b54351858d03ca03cc330823f0e92186c0fb94dd22161ffa3a4cbd1183e19fc61483cd8a86127c3fd87b321fd08fe1988169137d03ce17991710b1a186c351842d0cce03cc5af8b990cfe08fca128ba0847f0bcc45788ad03ca196c32a82d50cc20cc499581690a56155ca6c837d16fe041c67e40f385e645c40f2858d0c361a8c21682e305aa1984333810d066207dca6e87ff0a5a14dc0798d7929ea322ca0482092a760c1ca7c40f3885a19840f2861b05e60b542c681f729ba1fbc17282e3021a0cc4187932b02d214ac2ab93b7080a04dc9028611047a08fc1be811d060e082407983cd1a4a19fc63343cd8caa0cc4995816906521b1435e834d0cc214ac463865b02f20c3ca6c843f2a9201743a4437d89aa066421e935481e7186c2c694dd0fde496c351866702f20bac3ac87530fc21bc445d92a506fa0e6426a84cf023a0c1c1048fbb1ee603cc02b92990e461e3437583cd005e407c1f18e58885b10b49ef8dbca93b041c88f5499aa0e16c2a09c49f0d4613e44de53df8b1a1a8c0f29363085a5262804c5992011168e33c85a299cb0e649ef4c778cf248c241bc3ad09a910b641b8501282610b463b8837021a3392a39d05b16b5339629686a519ca2e54a8594ea99cb199c3118ce4a82710b463b88370c3614b4a38861b282551c6352941ba9d6416c5aa54138cce33929c6d51922e948c62c6861b246110b641b850118ee20dc333938d1696188c29686a508594e3663b87f1106d4d865a18b390a86127c84692b5900a1ec487f47f18c3614b435287f0931f263c2d852438a6a303a5e2d38d178946260fb867905ae0bac3ac875d0fc220442d99243223931de8c481e5106e4d8ca678b8f971e1aac63b8b9ea557536c26a4c77a6c207dc63b92b50b1a4aac24b864b09aa0e64996d32d25494ad69b08c87283651ca955c667266e322263bd361020e1404a0b4b8fa6c231dca498b8f09ea50a263bcbc509ea506c63b86a3298146260f29363184d2f9633381f70ffe1f7c88382f105d6041c324953709a926360fb82d72311210e1cc84d6906f4aac17991711086056441b48438a5a1a9428690ad0cce26345f281f71732127c421498da15a191c2c6898d1b252f9629686a50a1a42b433387ff297e2f9241bc2f3255645c429686a5215a199c198832b047a20dc2c692b503ee2d7ca528b98906f42b45db8837194d4ad68b8852d0d4a0bcc85686670ffe441c95a946116bd4ad633387ff220e327a955d2b502d24aaa95ac1e505e64ad46d653f1838a04bc7af536382d24ad619883270ce2129499586cb2569429630d90a4a6c319dc33c8c76a617444428b52ab85e636b2918c5fd293945c61798c3ea15b188c30d8bb683cb07948569139821a36ca856d0ad03ca04346b3853522722ebc351866522e22e4a89cd0ad021a07946b384fb0a6a44e28b8d50b244144e66e290ed8cca1a8c30f92a1179253ac63d50ad83ca043478bc2f31b9135f68b8847e978b188c3338bc519cb07dca934bc5a78e4a845e24c9f987e518c6544c859806518c633498f8fc2263a5fdc5fd1599168e33382d70de23c5c2d1880505d616b434549bd8cf248c24c6d50f0cce210c2c694131b55210e3ff881d2a861f0c8ba8c8a83cb07946b08843131a3214351861b17f626f2642cba71afe32440fb84f1283d2fee3558d990cce163425b81f717222d5c2788499246112dea3884b5096e53424dec6670ffe48848838b9128c631e24c6c1e51ac2305424c884309e219dc616858d0c361a8c5a38667178e423495088070a7632143fd898d17f5210e1798dc083cb0434a8588430a6a199c0f284fb137a327ca9381f7292648845cb4c9f908607944de84fb0a6a199c179810d278e4a0c9b149bd89f614d44de84fb0a6a30ec42fc6a30fe3199c42f41e5908614d433382f306620794a8787f10ffe441c3ef8c9f09de364c5cc81f7254a12e41784c9f8cce14d4179950f06621fc43ff910729ee327c6a1858d0b524c2a64fc6670a6a543c3ff9107103a1eb4a7b849b097e041c64f94612a8607dc5cc4c9faa322f923f8c5350cce2d3c60f8c29187a05fc2a187ad0f861fc493c8c5182b24aaa0f2c2f31b9e0bcc42181e50a6a199c351858d0ffe441c3ef8c5103ee2e649f88b5e98a3) (ReplayFast.packedGroup 6 0xcc436d86bd0c5a228c07986db24d522ee1cb82968c1b404c812860d2041228e086885f8a0603ca3d5c58d0c211676079817f8dc605fa25bc49b27ad085e092819a82ff0cc4a8f410d82fe04343d582d52a1622ec25b859d11ee14bc10b459d8d4a30345a5852f0b391eae3d5817f1146236442f852f184d236630d86a311b22e7c297941a91b3186c33381f72a4e507c2978c88914722ec086489f825e3e8242fc61b10bd1eae0bf810d05aa2e2c30d8c0f03ee4a54a0f8bfa8b3b199c69544b7968a309210bcb8928ea31c2086c10d2a1605fc33392f317d2085c44f84b70b3a1eac6d4489f969a2e7c3d5c52f285112de5f486670b3a07dc25b94288b3b2fa4613852f2419085e9798b8b181e07dc10b8c7283cf356c2988d1682ff05fc0f382d50cc242b433380f3115a543c44f88a30b3a2edc6d58ca70a5e498a2ced0ad113e228ca87858d0b3a22bc3d5459d9af212642ce48a3aa1e354c5c68d6d18ea357424f88a2913f543c3338c29182230f460f8bd1115e14bc2c6919483cf227c0f348d783ee5202456c54f2481214e42988168e931a0c3a44697893e1a5a44fc3cd01e51d2636f8509265d0f3636f850924d505fe086817f079a079c39dc73b0a5e14c468c473b9aba14ec69743cd82fe0f3439d852f1add1cee0868dac879b0434079873b066223643368681292e1d2419880f30db619b4340889f068e0f32451c58d0fe12286198834f02c20c9a3f8c66713191eae3338dcf1772365464f8ca90b1a551a2cec6671916551ca7b43cd81e609b6284830082ff05fc198826d03ce0f345c68bb70f562dfa1e6c26d02fe079c45786a516f6199c198859d0b1a0f3435787ff0eba1fc43d58c848fe322bc3528d532a8631d22cecd6d294e35121e6c26d02fe079c1988c110f56300a136c17f16f604340f3950f1aba35e4a5a8d2e83cf0cc4079862d27cd05fe086817f03ce1a043f888af021a1a04a8790ad0ce6199c1368bb716be16347b0426d8cce0434340950f215a1abc3ae881722221fc407986db066223640fb826d02b2058428a85190a8210142ce839911420f34a31891e91430d3419282b30da9167633388010fc249849528d6c84db03cc36d833111b20c9ca73834d069e1b2c00b88ac83cf043407986db0e760cc446c81e702fe167435288a1215a09b45c69477173109b635290ad0cce205c88888010e9622bc07986db03ee09b40ac85150a8212342c2426d821a03cc36d833111b20c9ca73832b2202525c1a6834f002e08f494986b705e609b42a9807f0d9e11d422648a1866203cc336950b11b21cec08694970e92198c2c488a11146126ca5e48a382b21a9436d8667102e444428a8541272d2286352866703ee20043f091b70b6116760bf810d299e36a435186672a8905fe2ce817e83cf26fc1a3951106e2058419286d10aa638e4153910304a2005c01281d703ce0bcc257841b0122227c35b844c8b3b1a0461f417f914230fc5a6833101e61b6c33688d90e760434a4b8749113e0d34331816102b2542c333859d18763074607817f093e350c3e18519073210141e6459d802e006402e806311461672457c49b296d22b6179858491471424246931a91430434613489fa4e61b423f8c6811b591d260b086db06621964257801907120e4c1e68491869a44fc19243cd8db60bcc22580910b0a154c06442f389221224064410d81e61b6c19888d902d2153c19394e729124d2ca2c834d002e4d2488094d5019103ce079810d227107963e0909a821b03cc179810d03ca371c1e684f51b0d0f3608682f301e607946e38baf193230cc67c941e83cb0434a8581e5079a1a8c079953306fa3622216c2d7115a416a1bec66527f907960f28671079a1a8c079810d066212940b493632482231c29582d50cb6155c1be8107085a0bb43ae88110e92447c29b87f129b242f462f47f1a17a24423a4c1e5118e19c4079810d0c3e2de445194d8885b07949b183cd01e604345a485010e9243b429b8bfc879b043478b80f385e610b433082e305ca03cc1e68c2d1b7e2e9c64881f703ca26dc4da941f09da13443f884ce879b03cc21682e505c60b5433081e511c613b426884cf020e04741cc88d7115e227c45083cc91af0794216866111c613b4268811d099e03cc17183a911ad238e47388e511c607942c6861b01e610b4330866713aa2d5c5cd9413172127568c48c9291cf10b407988e511c60b545e38679184216343518667223a201c3fd849f1829239647181e501e610b416a8661066205a4920852b0aae36641be81071d3210b40b482f303ca198429580f305aa1d24a8a833919c5238e1798dc101e710b417282e30cc20bcc07981e511c613b426884cf023a14044eb89d50799238e0f280f3085a238c47288e7160a14b45a2cc8728ea2e72582c42d01e6079447188e511ce0b54086950b11ef199c90c875d05d607dca49947291cf0b54330833102d24904295847306fa041c74c86770cf231fa472c8e301e60bcc5db842d215a079433088e52a1e36ac2968be491cb03cc1798bb703ee275485689d703ca10b4171865b0caa1984086833102d2490429594d9137e155c1be8d45023a14dc18382091bde2f92471c0f3085a2d2c31182f3187a2f340f282e50cb61954330866711c64f1c612852d2541238e61e88e311ca2f3419881692482)) (q (ReplayFast.packedGroup 6 0x19cc88e88050ebe0bf4403875522b5069e3398685223a203c3ea88050ebe201c36e86650a8a0ce436488770ade15cc06d85db034e1a943de87670ce62404477849f21060b648e087fb0c1e245a0d3c6a50f621d7c3de87670eaa199402982d705f60bf443d8995126e127c84191750eca45648e084e7039e0e0422e8037053a069a43dc14300c6017474585d71d2d176e48289a705ae176c17d48778ce6193c03186ad0a5a14dc35e8905134e256c16b82fb0c4e18ac80089a91346226c2fa939c8a8b1b7436a86851e91085634289b909ea15144ca42058dba1a1410a402b85f226e44ed820500551f9e08b89028bb319649a0852489a72e9426945458cb20304057806300ba13b44bb876312b23d2c1cc83b928562642102c5010a8219cc10287e710ee04bc41c85d90a8921de480884f05ae15123f3c6730cb602f400a817121d621dc16c87e70a8a213a3f3c543025e2412102c673223a201c3b386dd0a821f9c10289010a862412102c5410dba19cc342911d100e1d9c19a87e7025e261c2968205125608561a38214840b19cc32786a7040a33da43bc92b0a8624c23f3c6850cb2490429381591e921b5419c89990dee04bc47746f785b20c5a2a2c501204913ae0df8ef880570be44ed86730d0a00ac480899505ae21dc98e85fb0dee0bfa015c6dd0d0a150417c89b913b613d4015891505ae4b1419c82159e921b52015c9b90a8e276c27a82f90cca0d4c339805f00ba151488e8805101e1d7c3d887d509d6246416b82ff258a17541098215137a1a9c3558dd11d320d0401587710dfe01a40a480d70aed176636e864f0cb2191416c88ef065a490441c8539040a0df22a2c9b90a8a150c2a3854109c21764031805f00c23e0c48285db842621ea2ecc06300be017471980611f061b74342864f0cb2030405f805300321494293924b268218d420a93a5083a10ec21b843f1e023e347238fa91f563ab47ba802f01ae271a17cc8cb13724a844ed85410dba13d4339911d101a20143f3875f0bb64a4c458868511be19cc17f82f90c920ce436a862f254a17622edc6730d0a237c458854109ca498c27a911d100a1d7c40687e70bb60ce41a388b705ba0bea2edc6dd0daa18bc2ed92a58bf621b2950c8b11196018c030805f25264a840978f82a54326e44ed92931162232c27a8673223a20143af92a10c96138c17f52a1919619cc4ed89b909ea22c495a911ca52722c4342926b91be498e109886c93b71a044ed486b9372017c00a800b10d6047c0df810f1df1492e05e8015236a1af419a816ea48b0c2409552358a7a1312096c13f0259485e35382d90de148363aa86a705b2375437851ff87d613528fcd2c10d1547c63148e1b0b9147b61dc926ca3a70e6423e83fca0271b7480951cb813647b23d5c61b0f5546ee30d9534a32b1b8c2c24fc38c363f0a068c6272495022e068808aa2731b6489c4d798c5235e28c4c66b28053d863358f60a2e30b1c16280c8a2db14c43ff50158db6405289fd32305b24b8a89cc6810d9e0ae49b7510d8a06160a885c6850c661b42881d1f10da9440608b8764a1db15542c2507ba0f64356884876489231b4415984910652040c0b85055a2da1a32812c10f1d3140862068524a03f0d2c1a480c89e6f1b6c1a486d1055a3cda80ac54f0b09404e19695209f3f070429c85729e2f373c30e8d469dff3d14741813f1f413b9604793a29dbf01dc03e844e9d9f01e403e852a9c9b037c0504e39a63e53b21d8c5950762170a2f3c5e70cc537be19a819a9bc318746ddc53706f936ae25284a9227935e62cb81fd0b89354e0cd819701ee4a72135c24104d5351695b8baa9a87443472291d31c3135061df84509a5f096c1ab4d2b8a5a491267ec3b1094e135267cc07900f60caa67ac6b50335318603e8c6099d733ac82a8ee504be406a675cceb04b6098c76f4ceb9d9e097480a4ce38b1e090491a4b8182ce2e0264fc2a704a5322e01a91ba990f075c12a4c85836244f2638c02123fd31861c38026987b30f478d8e1f02863c1261ecc331c6e05247b24c33827a04fc7264be597ca2d3a45dc6610cbe22ea616c66b270530a615a821c984312b40b38c21184b2d442954c218a4a149c20a816721a9306e45794af1ab930560b18526981b07148b94b45968a39647cf9006980707bc8ac4bff8202198a5f2cbe1048230f25cec66527692d165a28b9c979b059c2954b458462089473349d5968a27525e2ce8520c208ac8254bb7a116009c08d84d0974f026c2264ba18cd6485a5ced0331f3e39da5cdc2e707112e66026812481f303e407d866296ff2dfc819822f1ced2ca659482131b752e3e064808f25f12e06256852696ff08b411b8e66969319942788efe86870d0c8e549d593aa33ba5a2c4ff16892c165a48b0496f312ac20a4b5f855a1b425a5c1f729952d262788d76931b13fc4c64b4589f233aa582c4f91a91102e205844c93af35bc2798d9493ab13cc67a440ba3f2102c86649b78bfa2ac24dac4ff09f22e02488c4ff1221263627c8d4e922313e46a848f7886e1af22c0d26f0b01214e24d852f10a5239e08680f3091a03cc36d84ed0b0d228e330940902d2228a2c0c3b3091a1d8c25385870d661124866858091b308f446c48e582d214aa471c659099d2366202861691471984463952f0a550436079810d0ce2) (q (ReplayFast.packedGroup 6 0x78c12741b790ee1b8c46f814b0a06161c2c181b71879237e37188df112523b6239931091bf1b8c43b88df221a050c2bc81b7029e3c1246fd10d0af206dc70f88d1828a38320dbc579036e134425481369187078c87e44c7898e1334026817910ee5014026817d02f2047c07a88bd917a053c0a28e22917b38f40a18f56898f131c28184d0898f21dc0c0817d02f21b8c26385832126383c0a78f0c916f0b7418b48b1969a1d945b4489b836605ba44bc1b70275224e2818586911f01cc0388eb2911b00940118b9a90ef1b8c43b487b87d2161a43bc3e907da161a435c041040e080431485c290cb2a1c0e28a4e855f1b7c2c341dd83ba0abc8a74861807e0492238c471071a0dca42ac2351c29213e1c38b509093015c02c82fe907f153c2934839856e08823dcc1150f7120ce2a694430a49209e27f853d19ed019e033863b2931019e033868c8ef3045c37ec53d27851bb62a1925e8bb719ac4de45d588aa1202130c53904c115d608384d0872b1974293852b072a2d422a3c4730825138684584ce89b3013c63044b9887249a21bfc541240e0d6217ccb33042b187458141d3849203ca0e7c055230d069e0f0821e8257115c26f91c4822701ec15780c8817f11741c083ca80a70de425c83a080573abc6fe822f1d4d000e00189988033050c7bd4003805626e4031805f12320064029866b05ae02fc00186d9205a207c2a086d3042a000c4dc85db0ace04bc19c80030cfe018c030805f00ba3eb471b8f851bc60bf47d784e10ec2478c3fd86051f2a17541158882817f26e448c84f7025e02fa084d04705ea419205fc01900be0c247d04053803224644dc806100be13dc0978f851f420c24816860524d5006648c867f005626e405f80bd00a613b409580030db215042a385430da60ce40978019104e234426c8507118619a429a8499034e0d4445b85750d4e0b743b087fb0ece1e9c93c933902260444084837f062e0c540af81d30dd9069e01589b92a2222f40d383c9038a1bf417c4019825e1b6401580030a821b4c19c89b90a8619fc16b82fd0ec21d543b387a725aa13642838973120600ac36c80030a821b4c975801907923ec200cc339018202fc05e8019061e1bdc1a88159066a066429481cf24ed0d063b281bba5c249e2095c50b09da246409581bb11da26e40979095100a1ec4015867f0ebe15d42a090ff0c964b1419c8671101e1f541a086bb0ee31b748bd45758dba1b4ca888339116e0b7417e43418dba46d435e88b7066a0b7441992c52262070e19c8b7483772464285812b0dba04bc0dd81c300c2017c02e8309111a38bc1138f80838704bc4358671066a1af40e1805f0016005c1848f730b7a081a0e1c06100be0174184888d1c5e3e041178fa48377246416b850b02561b7409784ed005626e484a92c5100e201419c87550f621b4c2a090ff1baa1334922412b825e13b44dc806100be0174183812b034e3d7c7178f81020e133416b81c50376070c7cc8951005e42549628575100e0a8c3aa834105de1dc4113918e8dfb13dc031805d0eee1de43be87a710121f5484a88ed0a0e1a6c46185352672474c2bb45db80c6017c7b284e51ff915d633b87848a8b041c92b44e7877218a444c44d9802a002c2838124842b137426c85651ec502be0b48661064d00ae340802b015e00ac4cf84f7137100ae01584e70a8a085400185750bb5183e32d865902d24904198920a8aeb247c4dc805f0ae9176e27382150006267a10ac4e7042a1a044cf4575860e4fc210ac68109ce00ac34289cd0cb20c1448f89b90a8626b42a080bf017a018c030805f0bb63e6c82082f5042a0d4492085751fe5176e030805f09ca1bf47c045458d022542273c02b09ce22f4343867311ea0c1c16b916b0255139e33989b9223a20443bf86870056018402f805d038a449c1ad83071c8a3f9c7af822b26750be68918832842b018c02f8f9709ca418a102c5370fad069e02f88bd27e222c2057c501137100ae01582f913b6193c4dc80c1017a1b7410a81a70ab61b2c10285452496196c87586730d0a447440787d5100e1fb43aa86650c9e1964057800b0a56101486c809d0bb614e42b9860f0fae139c48b861f111d139e27389028c1f1a9c35189388bb720fc430886519c620b22a2c6dd034e1b2c4dc867313b60be410a911d017a03042ad8205100e151435d865b0cb2030405f80bd0032005400b84150a5605bc192825104ea0dc22a2c6bb0c321994339865b0cb202fc05e8015002e18ac128832502de14ac21d891905ae24ec74c86a7020e1f5c26a85350a722122102c9190c9e0cd436e86bd0ce61a1488e88070eaa196c32c82050a5623940ac893b0c321d9c3aa86650cb21a9c3b292130fae041c29a85370a8a176c4b282411125176e31385db28ea09044e045db912e0ecc26a45458d0e19cc32c862b0c5225544b2896121c24aaa102c3350182006429090eb12761d940838199039f10fc20a41a78ce6276c4dc82f90d0a085488e88070ece1b740158659040a069c29381591e921b5419c86f71275069e339911d100e1ef4057800b034e0ccc19a809d039e240448288ef10720a760ad9174839f19cc88e880f0faa0a742b980bd002a44f440287b105ae3a640e7833909ce2154427849f21fd139e030805f02f60604479429d8a5a14e442a41cf85ae) (ReplayFast.packedGroup 6 0x43ea6fbc50b1bed175620f85d49caf11e41b94bc5978a408c82582271d092f165e2822f045239625e2d007046a399a5bfcb7f1789394e67c8e4f9fae08bc71f4cf9846a08a47204b49893648e42894af18a6a14e44f549e795e207140df89e695e32bc40de89ee933b3a444ce8e2104563cca4d5c10302dd2676756822d1c2917b62f689ab1d3626742f689ab1d36395a4efcab915422bca4d5c5ed046608d41148e64933b08b47294991866a048a4b5c117287e447a49fc3d30b85247633c9336915719dc5a4437d8a6e1a8c1be48698a7650a239ac49909e212fa37ec117132102e605c88ea8327189c0c9463fa11a443c84242cf9c9e1cd2133c10f29a508261dc9271125d064e1df8ede8173277c4ce819313be1bf405c8266832701dc03c810703263bda05cc8c7135602e40568077001a01ec00e80790a6614c4434896b123e064c70288df1dbe22ac16783bf099a0824675426793be1bf446389ab0d4a099c3ae8811211a2472133c0b9015a006c006807b00f21d9417882ed127e07a416a863f19f20cac86e82cf066222ac67b811f04ce39ca37ec0770036003403c81251306064c27f81150dfa21a24cec4f913393bde08788689d5f140c9284ead845e08dc7964cf9865a33e2753c66725e13a8631590b89d3f196c32f85e89d3b0ccc19681209d3708bc11b823520093a3624f85149c0b0cdc96f4e039c063a346ff825b1c093a3612e825f1cad3a2e29c8e8c816f02e405b812106a139ce03b807b1d3a3a6c12d8e9e9cab01ec03c8e7293bf395474589de9d2f01ec03c832f06513a2e03d80790bea1a7c8db882b1ce70cb41944e559caa17d434f89de9cab0c0c1a3882a9c07380c72a82631ce539d6313923c9cc7141c93a42e7804a008c1734e4d8c4e170a4b9c59312e5392e30e86a30cd6127c20395430fde184270dc3bf1c360342723c6a30c3a14fc3eb4e3d8c3652a2719cfc3254e1f9431f93909c630a4414993a52339388ea6b8fc29c3f1ab449bc5fd126d383e29c853514cd26b619b89ac9c1b10342a685249bfb18ac162917105e610342264dd18c520f149c44ce381c2027a615c59703fa03425cdc629077e026c13e91cb086a2dd459183f107612dd604d832f166305a40cb410b85b6042c1764b218a721f5a560c39f1f852a1e8558374949f11d429247178caa1ae400e807b001a01dc67c87170241276e3108066939b19e495d9460938f475438249c1958230ac0f88b46937b53ec5908ba29373192417549ada2e20dc24aad167285d1e3e31189548f071e0c1d244438f1e16ba029c3ff0802014c22191fa9353186c86949a78cf241524d1ca6d022a289a4cfc5fd1b11014e07180df080100e601c8052847f18742038531047d266616c831b84820c6a4cad04b1f4a0bd483349918a7a447a4c3c6a30b1a3d824bbc671217125ce0ee85f292cb0e4c28e841a92c303e4013495b868e0db24acc52b20fa1492426c62f109925560fb806692a349649be493b8496437249cd1071ded24de0f980668b8b18a42e24931877e133a2f6c9310bda398a498c9310456089c80e4931a02208c481d40d581aa036406e8e4a9257159c0e340ab80aa035414a80aa923f1aec0cb4919804a007400b80110662093248bd3752392445248ac6770a8643da01ec03d1c9924065b18b3b03e62a7a477c04d099d22f631385ca881f03dc07d8526872f103c1cb40cd819a01a243bc63508f61b4a418c2b304ad1be6842833b0df11d3e3a7902320c20894825474f8e9e08cc11490328e9f405c11690068e9b1b7480f86d28e8b19a429e87d68e6b3a84786817d1e351c1e0118136814f06dc0538b368e032cbc56381f7156511060f781f1186d06de0db84411659131e2638bc903de2d62263c1f303e22ce2220c5f7166106de2fd85fd1b85029e6e485f91b99021e37183530aba19c40678877098e06dc266858711de20b4053811b066a1af43838019010e0d8448291a70e9a1c2c11882330e6e071c0d08918810f033c43b81b7099a23bc26380a7023619c437183350d7a1c1c00c80330b0e11041a9855d06e20ee41f387010c5a0964043870b0e6e071c0d181a11c611c060a187008e0f1b8c03f88df066a170438383710502080a383c6e31202160a053c877036e133447784c706a61574338873504b2430c31480a7100600620cec1c70e6e1d3a053c0cf0066021c383870b0e8a1cdc0e3819d014e068c0cf81a1117a03dc093830f251a20c40a78f9106423e9a418ce31255a38aa39ac877036e13344778735122a0062416d285029e050c7d047358dc606dc266858707ce15741a980cf10ee131c0db84cd0dc6161c2c188ef0e6a00cc416825f01d220c40a18145255239d2418c701255238aa380c353029e3ed47d0823506c201a47d387010346245a416c0cf105a20c404391c90e161cdc0e381a3034238c40a78fa68e6b23bc37181b7099a161c263887706a615744828735122a00643a68231046624661f38e3a922b46fc0db4735819e21dc0db84cd11de013426383530aba06840e387350e12469c8ed8018920b24140a781431f29241648a8e2c803324140a780188e9b033c8d3874d0e16029c48bc737038d24560a28e7a920b397c0a28e26920306cc2a78347227923d607c811e91e7433c8fb48ef8dc606dc26691830b05237e19a8196849f)))) (q (q (ReplayFast.packedGroup 6 0x343419d8ce090d70104103859310d54bae36d86d0962313c427d8b1089072a5430e8a5e88b7116c24152e38db6160a970c047040d4b1629b94c6a20344046b352c1a11e37046ca84ef1add2e863108ba09fd3051c7f45269a4d2297c29c8d36a43f11d420a407b80f6487a411c07110454aee0d8831f13552206440868aa56f0d1c7c3c32d0649016602b80591f0d258602e803f12c12b465688adb09f62b3276dc07300de3b6a95ac6dd068e1752959c09b0c562c8a856d0ad1766187c6e352af83e6001c2fc94fca55b48a420a8fab26a94aae19b8a98a55312a408f52a59262197406849a98cce26a2950c33b29754a7e33c890aa53719949d9529589f621ca935c6750bf61a322f8c6030be1449e6b5861d1a2d070e3e88777038a449c0e1857281a7034c935529394a2043c5f8528d8c3a3002942ccb30c4233620c1c15b022e060a49fc3dd127d49f60ad95170ec949ae21184550ddd268e4d18111021e3042524ccd50a722922934c5370a7e2a2a78ec53514393c4e78e8e11046e3c4a7b4cf1d025a3da2931c2d9246943561f98450830743540c14a47948e045c5ef525fa7021cb292ccc9b0c363292925cd050c363422151c099023d0a7e151829f2061491e6e0936d1531491697a8524a47b2a3c61a8d67289e372291cc159248d04d607f8134a46f0d4436b515b8c42456a732c0db1cc92d262978b4884d7187c13540ab80e602aa610c02118413b9619a8ee491cf167c473410d8b3e04322c0c5030b01477606191dca44714f4911445d84564aba10cc45d043148863718582a33701dc8cd40cd8052033225cc4690971044e0308112a0cb1b6c832488f80de223a0bbc1af02ed12461a684908cd319a491052358c364a5290cc66b2a4d482e3329218a40f1a0c9cd4c21801e30828fdc61f273947de3359542a3c7188c99f51dd869251ea619c141186526fe19689bea3ab1564a4451d38a7a51428e6c6e325f5041629181049c5f1484717477580961dd28e4c11f0246013493643658b0e1acc224435f86be0d9435e42b3856648423e3c54b0f8e1cca2bfc5050dbe15fa8e2c11d023640228dfc627091a46de1da8448a2630ad411050f38d22201c3ee88090cca534ca66901092a314dc1cf84fb12a115be28090f32261144e2b7851308fa101422451af8676463a8d3c0f30c564c227d6c12f1f5946764038767116d464e33a8cf6a2bf457c4a350e983ae20c2200c68327624c8487485f0870b100c1c284009db3181476c518f85ba44628c3c50509a1040607a810109a145ee982914b09a145ae371833524fa3a4242cc49b10b2314428a51698b2603428adc53b293d448e31592269fff19bc7ff489f89f2227a37ac53d02221bd439a510fa986464a850c1172469060e08b853d030509be042853f214209ba2cdc1ef03e230d2131c59b04ad096e131825b1d510e461738390a1ff04bc17f4e95825e3a5287ec2d905dd43eea3f927aa1ef3f9c7c081431ccd079620381e50c21438608784daa1a719a491b50cb8cf243063329168a13b07cc84e495b8dba0cb44ad50b98d4e0b743fd448188ae120284ec66b10021abc3f0875d0b6126e631181f70fba1d542d8c9b90b61055602b805502a9426629a866b2a7141f608a8b86a0cf126433b91f89c13050c0a28e088bbf177c41c50658d0a154c31886cea0c30ed445e4f898dba0dba131c07f04b63dbc1318f88a0ab0ad48e650538dc646d2827c6850da540ee86586d288bf117c94f502f818a4aca815c197008a065280ec04b008e0662808c7ff0c8216ba807c61325a60c52802c5c30b2a2c8a7f2c0f702e13f66022943c9faf011404f4e95821e0544a5c89029cdf154460a4e6b8c9e4272730c02504a9397627d92149c8739747308e43044e3f92730c231044a390272ecfd91c7e08ac7eb4e4f806a033c0be929b02bd33e674a8cf91c9e39842b38e5c9cc3403c1178e6099f333e411a82291cde159c7354e959d2a3f8c817856720553a568028e95044e3fac2b390529d2b39442b38e94a00b4c948275001868e54227fec39f1ecd3ed632090a69f6318f431c853d246d3ebe19b81949f5b1a440a8871d101d3eae0118013023d3ea67d48111022a28927d4ca6b021e303a7d3ca99021e30fa781c48d08a13bfe69686211b4538be0d993ea9c3306cc89e414d9dfe3864781814d1c5d38660a381411c313a46371833506dd20b64168e909f370b5c8124f99a35e0baa7cac6290b913e3632c90f09f07041c3c24f758bfa2c421f2c4d107ca135225ec499073e14ec25e4f6385ae1ee440390949cfb18ac0794d63a8fa39f46b14f5781c602727a5c3312265214e352866910a52e9e3158ba68e73048c6a145d5866a0dc20fdc0db23b901a60178068839300bc2ea402d844e0724016806903f61ce438140438086431a2f3c457213106d607481b48bc7178c2f34f1b834a43020dac2ad03693c3615686349e03078c12b41cf81ae073a5ffc13701fe2ffa77cc05d01ca032277bc02d00d3035c0344ead81ba120a4b2c47312c90b0692486f6833b0b041aa81a303393aae19b808f033533363518ccc9d3713fc9f24e919fee39140a38f5e84bf051c0a6814f1df1096e748825f04b63aaa748cea504ba3dc2739ce7313fe04544fb4e73821e04445a04ccd8d4a1a9c66645d581ae4c4c2ea4e6588ae) (ReplayFast.packedGroup 6 0x43f2707cd671c1e50146d94e0f9c1e14f454254058d0e13ec91e540381c246da83ac30920e94ff619b93f18136065a9f1c6e30ba94f7e08b890aa22721e4889922084ab078c12a53d78ab24ffc0d890eea78719c485a53b78a724302729c4f51ca515d624b8574a5934b2428c53b38c5e46ee12091ba9d2b06fc27b8e94a75b0e64083945690ef21dc36851c9881e4722994c32f2265402634290090cc541be120920480f701ec368506b85064ad271fc019028f38fc7ef81471eb138fe00c8e3ea0d347ac1b74eeb85b247ea774c46f08953b9e8929328884f109c7748423083e3b9a774d06908563ba2213ceeb20de109c8355329a6521b4a9cec0b7203d4e5e2a79015086e48a29bec5550c6a1b529bcc879012211148ca8553203e4d8e1848e90a68f0c241ba5329a452321298fd13d11bd4c762a9855526270d245c7530f8aaa424297dc309236d42be33590ae9d3f05a46298e9f26a94a86481928b820e3a02939c39924a737542ed522b8a0a0c028fec2d9254124562968914a3d31c5410586d68ae30cdc2b851a5a34a0a2a8e2d289032945c61a386dd2a2251b43685093a12605c417292729c93488472485551efd018e2a780628007000c9b1516b80064c7a03dc00300f52b560018ad4a2bf000c989515780064bea3bac0030ee944a600191c4a227000c8b5500980064022858c00322ad136600184d8836b000c0da4dfd800637f24d6c0031359425e001922a8e9b000c3a649178006245a270c00309c10936001824ca123000c8b8501f8006407a45dc003117531860018c608687000c1a14bb780062eda179c00305e52e3e0018b8e9147000c451508b8006444a14bc003052d39d60018e748757000c1d55051800647f27bfc0032251032600180c89ecf000c84b40278006009a7a4c00321153c2600190909d1f4de49914e7b837a0d6a729c54322bd392636d85869c13448c4734b798a9e20fc5bc85289bc718946dd487f916a21fa4a8c241201d243e8f4852891f7000c8ca81b5236d232e31590d886af0d5c11e82bb0779221e001868520ca1d32441c62b280d21fe001854f22724ffc1a582f3232918f629d839f12a218ec31e8f091ecd21c68ad937c8aef4f8c2bb486d83e6162c16b948527591ede487930e8bb3095c41882b10da115c6315809b05210eb627d93f2815f0cc405788e4862b0cc4929420f85ca047a060c54f251502f67fe93d30979018e2ec951080c3153c971405f80064d1c920824b25f50176342904f0d9e0ce431783150c92184a015c6a52161005e1d684ce802b0c840b9400b81d24662001c06100be01740018e8f0006382400a800b110d0056031805d028a051c26f8e4880174edc47d939d00164e5c02f805d002a08941138f491c5a0d8488a4015802e017c02e80191eb1002e47d86050055000e47d802b0c0a4edc47d93970006002c00a88cb0ae238249108541055e00ac02f860707ce4c5424b80bd10da21c4441932910fe19ac16b867f0b1613a46f187b6817b4e5c107802b000623ec9db939d055e0f9c93692210d26005c06080bd1cf60ce47a492ea9197000c107939709ae23ec01583e7055d083e015939711f6005400581251196414470484f30c0a083a704c00311f61d2498e48cb80160054092939700be017461e402ba72e4edc47d86e1002a002c34e86830056049410793b311964c7408a8f7e805723ec9cb93b70dc21a7432c8003002e018402f805d002a002c26784d1023e0cd49f382af110e17b4729828d010e382401553b3a72e017c02e8015001612c4279812518794e5e9cb88fa802f4edc47d86e1002d0e861bc83a09f5b13e47d653a385ae041c48551f98c72190c8fc533d8932434a8f9c1e9283d43d62a090f4a36f1b8c19a83749fd70c241b54e878612404a00bc00b002e3fac1004e7ba76e018402f8e7b236e41fa73dd3b700ba3a1c72f8361276639ea8dbc2270456409c1b0901a91f723ec001511b8c4e46da7f5d3b70666002c00b91f326793f8e3378f858c52430a796c10f1215270e7968e17044e3c824b6c53f218123ee184911b0a064e8a107c20f12da270c47d4f7f80c2414479849c380c2017c0978f8500c2017c02e812f138638a2482ce43120a053c0a28019044a38a2701c2271efd33ae7018ceb028e096a729c06100ba39467298fe31ca2089c7f553b786064e729dac62912ed3d960978f64a10b0b5c43e4d2f867634bc84253b380c2017411882251cd945b6352916ca53f0b5c94f53b1866e026c3158292a74b1b6ca1649518c42254242cc52f10b14e7602f805d002a002c9ce911b0a06000a084c1091f414e8e02f805d002a002c9cec1251a854e6e2668b98a72f14240015391846239b2844c04d2111093e3318323049d3a7e2ab90ee95ab407c7c445ef8cea19e456a41f58cbe196c33085ef03ea3a7a9c4c897270745549ff4e1d8c4e0efc70e5381876a39329b7c1e920c14db630383b90a0e547434e49cf8c0e273c303869d0cae171a878c6590a0e43c29b1c67101f2132c3ba536183361aec22849c1937a27029a5c6b10d720dd29a4d3d906a13aee03780751d754cfe1978324a677101ca565337857e2ee2997c07300de01d476e53258a06135a98fd08b09a94bae975855a8f071e443c14f1b81b63c6a98dc6db22154c4e33192fb895a12ac01352f19952)) (q (ReplayFast.packedGroup 6 0x8b431585a1269e418470e8d4b281e31f4a3e45a183ea08b41d9847d25e616842d584ed24de0f944a1c943151614cc6ce494389ea14e453c45ab8cca3c2488e86ab100e1d542d5891d192636f461782d70b1a54b248ec52d0a722a0451c8a2510cb495c08381d08b5736cc6828e8b151d168697983b30cca1aa49ae924b10ca13b47ba87630c3616842d58497123a3292432c6ad0d524474403880f0eaa1f546ea88650c3616842ed8ca490cb36cc4a18a8e845b1a1c0fa85f5092a36441dc8d790c52139c2e5821f1a0e503ca41830710ca477c0f48fe71fde08b49348b270a0248626dccdb90bee3dd26c8d12d03ea11f49348f090d120f967ba951b07ca1a8c4c3c5011b790f9627683e5192636f46c084db130e041c24f925d1b390f9627a8c811b22136c4c38107092e0f927bac5011b653c263328f090c7219e462a8c931d1628e2784ccf7223a1a8c4078d091b7a2a543ea894283eb07d424685e319734d3c2a645e38bc621ae4358a6b0a723582435c5350a7a2a2a2f1cf750bc517a69e58d6a8bc748f4a7041f58bea21ac25b8d790c5207d4a41940f25e635342f18aed290e52722f1d4d9285107d633786850b2624fc2f481f526423c242f1486b8d0e0c142fa8495289a477ca6d8d79229e17d465c85fb0e9e2dfc1f4886b287e503aa6dd44d225a537225bd373225a4bcca6d84ed00c2274c25b8bfb1aa2303c6b58d5b093e261a25bc4f1096e307464089871b21536e9b9912d29b5538e61784fb181d5386a6c8cf70cf22fec5e78c9323a628e2a6ecf7529b9537e33b867918f5537697994db99ee53663518ca51ad652d461d54d78bf632826dccd8d09ea36e2a6acd230c3a3642a69c5fd164d0a8e1d9862b0ec649d493784a709520a8c591543d85ae3132956d22908d24ab29b9d4871a2e14fc535523d8d0e4d7491e92c58b56186ca0f8ca4a1a711c4a1e4d1387661142471c2c926e617ac1e988e2992f19e433a8c9683eb19540fa4bd398762f9c5e98b4312fa2f0a533c6a70d462b9252dca5b14cd31f633a8c7c94cf344c533426796f6099a637cc8f09f631ba7dcd0d30a7214fc62e4afd9f7231ac29c8a2e93d34b1457e853913d1296e29e853b14b52d66a698b590c362d6aa69c61f0c463262a68c39f086553360258026a91f13e466150d3945a14dc51a4a8983b22a22577c1170ffe434c883948e95db2bbc29e8aec95e32c0429f89f293df27bc5788b0884cf53344f28267156953362fe84c724322f22201c0a308052fee5fd8c6c98fb19dc33c8c7c87630efc1d854918a7a045ca4852458cae4912a1fcd691b7250fca288a92a997512492e54c78c5644caa60d4c114be14c454054c18a7e14cc69654bd8a9e52f2a5fcc3b169a2fc431f8bdea97b4aec8ae5093865a1b8c3428347137e018ca8886d10366424aa5dcc651b763202659ccdd247e2f7c659853720b5316e29f853318b552e653f853114b534a62998d28a96f03cc6de8d0119262ea431f8cd299bb1a9c3518cdca96b19e482d94e30d46045c54a54878a7a14ec52f49ef8a7a14d44f74fb98a7a521a31fc2410c7d21a616b86790d461de474c8a8f020e3a0469e8fb910d12fae33c82d7022a13fc74c4be397d614dc5f154af81865432a56c6a70d462d9aa55d0cd0d9d491632e854f248a0302a54c3371ffd529e2a980c8a887395c8e186ce9c9b0ebc726454da81e510c2fd8d8d1ad2153454954a583d24862a4fcb0f293b17ec6b45499a1220ccc1b85497a51a30eaa44c0470096066a6a6caf50bf6353278ecf1d142e14e4604486593ce17ec4324d0795ee17ec6835483a90217ec17c54819b96187469f547f877e3932a38c1e928e151f60f494e0a82f189c8308e1d041207a4083941b282d0ec62fa86271c3a22f408d83b091f31b8c85a43a391f20e8c6b048f98a6a23e2a3dcc011876101c61354738a7634b257cc0fb17312bd658784f1162d2bbe57c853f13d52bb629d89e895d72bd45758aed11562bbaa38c5c70cba133aa21d443197332e45875443a85a17eca1fcd690a6a36e2a16cb270a6a2c3a843d087156132e65938ac528a227d224ac0b3018e1252588cb11287d0d8e1ae83628b87510c58745518aa216121d8c5f5076219bc05c85c30cba195ca164385816a0e1265accb509ea32e2938c61d187521960de8864878b0f1484b4e839d063d140a48ff69a970efc938893091571a8c45549d389f213fc6a5440393a600f42014d4d89fe13e46a650d3822e434aa36c3a9176d51ae29b8cf6840b1884102546383ee3f6a689c53f1a25517600780a0a8131a9ca045459a1de11cca245457866a058ca27d02b0142237aa24c4a512b1510e29a853b15f94f961dd8403007e135a7bacf75287e17f49f2543f960e13d45844f75a8ba13c427d8f74a87b45341fe54318cba44a426852e185164b84147542fa90630ea531ce4722da298a477c8ef09a1046629d8118a85b1dd426a542ba78a13e460254258a7a0462887c4a5221d3c7629e8f1c8f0b04447d8457589f2425440388050eaa19943c2857522b2169490b4e538a5a394a916c3bb2459506e28084f91b0149f624f923a84df1894137523b8a6649f22a6c53d247510462a685251c1a46542089430935b11ec4d654158c6618c4064510f8ce2443aa09c53502315046a359316a8131a8c66b5405820e) (q (ReplayFast.packedGroup 6 0x140c7578f8d27ca23d21d2c3650d0e4a0c9a78a691876303c9a7928d0d4619a21b2c3e50bea0e940db800906ca140c97994c123da10b21b2c503076649bc1fc90e306c910b69e586ab0d5a10b2217d4b90a7e34a21f2c1b7074a140c00486870bea0f9405382091d5e0ee499a8fab23860fe21f2c1b725e617d41d2850300124f94217848727960f9489682a32a15121e28186711d5e164c7c688f48867438c22443e5939633da1d2c3a5293e17eca3e81171a9a07421d2c3a5269e4dcc21983e514d63d8c53c43e5874a4d3c21983e51ad6449c3518fa909b50f961d28687061210cc16b81231f521f9c6ed875b0f5a1cd41f2443398e6509451c43e587ca1bf2217c06117d10f969a794d4874b0e949e582d70d5a1aaca2685fd13ea14f458743a5a7960f942fe8b33161e1a8c2c683a5162d0f966b38a8f022e1f9c3ad87ad0e6a36221d2c4f10932168a133cc9b1ace3d8c6c441f5916e2f620f5c6dd068e413a0dbc0090cca07d40f58267074a06dc61d86a3251a459c5e7951b211906de00481f503d6099c0db83a5877217d49a7862721f2434c22841b783ea07ac13383b9074a520c2fa83e5036e50fc276926d17d106de1dc941f036e07a430c85ca87cb51f41d2c1f503d6099c273923f077217d437281e908664862133c1f503d632e41338c2f03ea30ec9468bcf0cf25104607426783ea07ac65c8266856b324c27d8c7284cf423c2a681f503d619949798267283e44740f488070be21864a6c87d684cf31cc51c8c65194a320408b861d0d464cf20fac86b24d2178c1d992f3123a16b46178f9b151507ae343928321ea341c96293cb036f416c90586a30eba02e64848a948013002405c81b7091a1684a6041b7817200240fa85f524d2178c1d9891d1a2a30bc5d481e903ee41846d940b9801202e415a940f001202e42d0848d03ea11f42fa81b707720e920dbc009036e02e605c940f03d613b400481f508fa17d413383b924da0e943138d4a874b2fa4332923f287e20745ae8a3918ca32946448799010a402a133c1eb017236e20f5c0b9001207d42fa81eb04ce31f4a0b426783ea02e4004847d247e48f433a82670d462fa46e58dbc84cf464c91e41ebaa16318c2fb8d2b0d46371205cc0b92a3602e461d86a304ce4ee40fa934f2a1633da05cc1f504ce4d3ca858009017213b49378e1d17d225aa05cc1f504ce4d3ca8580090766123c243868508fa02e497985ab0dba407c3a6910b0a82422c2ac8be903d5099e133951b03ea00241338c3b0d4648fc23e866518022d3451283a5010a150440e92ad0f3251ec217426784ce07d491f80090bea0f94219c4ed077249b45f4943f1c390f960fa82670d1248fc1f2800884cf07d491f8685001217d413383b9294a1b92133c1f5247e11f4784826719ba0cb4707426783ea48fc82d826680130024435848d26e50dee2998d0e80130024246837b29c60dec61d86a303ea2d345e7861f25450e963328815185d0dee004848d03ea0dec1d285f50bd22bbc9b788e286f7002424681f506f60e942fa85e918c62bbc82d85f703d2418464d43a58bea1aa4a85906103d22bba1bdc009091a07d49a7950b29c107ae332905b102a324a085cbc709f62f02004c1f5096e167c91f810b00122fea085c6a3131a5362004d2f3247e11f43328817103a1abc3af879915fe1d7482d82d728c2136c424803716221f9c0858d1717162604042843303d610bc1bd80090f120e9225bc4b703ea48fc23e857b0bd31a8c2f494d89a2b16b448e941f185d2bbe5778d6b1b7a514454a4aef95de28345358a8b1472187c27d94b495df199468a86af0eba51843328c9318e613ec5774d15aa4a4fb430f811709f607445ae4bf58a5a2962534ca69142e14ec50a4a698a7a14fc5fa4a5d9a2a29a429d8a5c9a2b14f429f8d14a87f1994357905b05ae1d74276947105d54c6e08b873497f7303c334c66918392c4653584f114f12bfe3d68bcf18e628e408b8735190127c66468539146d25ae82d84ed1622136a4a1c9f10a7e2bfa2f1c4ed24de250a2d6cc931c3a24722bdd3730cca178c2d68b4d180230d42bd8c0e8b5b1994357875d103a1eb416b9461289a07dc2d68a0d12d62e2a2f1cc9b0cca2d745fd8a3929a23192216c42d287e34f22bdd4d1144907d605c81f50666178c24986e309164c6c3378629203e4ac42bd9103a2060dc22fdc9f50bf62a4aa3ed4d715b151366b386fd151d4c6e2f181f50d0e02e498d442d85ae19942fe8b3313ea2c0c2c6853f085950fe29f8a8ea797326c2fe8ad8a1c313e460e49cb89f2438453c442d939610b2990c4f919014c6e05392b18916124c80f88870aaa4c6c7b345e383ea178c925c6290cde436291ecc392902318a2f1c5e321eb3dd42fe8fef964e3a2e27a8b169c3b324c6c8c4f5190134ae82d8c9a8bc7178c33881f511964bcc2f1847d24d236446178c1d1a56372e87a92ac9a57309ca3d8d2a9b2349a48968d070bee3644631cdcb18c632826c8c1f524d24bcc19986851b22383e36e83472a2211b495883709b23337467b4d079b66362461a8a8f1d2a326a588c10724e9238e70785fd162108b6236846f269107d62fa81f5045a06dc3148208836f06dc15ac6db0a0602e42fa92e30aaa3d9c319910b056a238c164865d07a624ba2d0c48d0a9e4ab2116c1f50bea) (ReplayFast.packedGroup 6 0x89417f437d80121a2c40387ed0c3624dc68a837c90e321c468a8c008af72baca16857b161d2bae0048b2d123b247456249df801219e434588070fba1d544ef8aeb1a092fb630f8b6c97c7047408d909696c7084c5f7463f801219e434588110efe03cc31f8b6315c630346684ba784fa31845d34bd583e612cc48489ea967b19e434588110efe1a1c185896b1ff650047fb83f71c8a2cf450389c116db14e49f94b3d92d62cf450c8abd046239ea59ec12f1f5a3d7c08381392512455444b925701fe4c5c7fc8bd50a862f5a086c67900121a2c403810d0d0e142c579410d8c3604346024af38d0e0c2c44f8cff2512458c8f24aa18eaa0b5ca9649df93be2bcc5b6920317d9277e3738aa113be07c459e4aeb801219e434588070fda2024351861b1a2a43045f18cb91c7a2baa6a4d3e917112da65f8929312051e6607986a30cf20024a5b879915de187c6318b689a6b187ca9293e916992e8e30e8ce68967186c84688050d4619e416b84b3285118fe31f833b25fe2e8a695d4c50fad345630d8d149a5318746324d15a14a163471181e907322362687c08f01912f4e29b90ca821b1fb43b38009214a1634711915b03d20e645fb88d9021a2f4a25bc4b719d933fe44f91631d052e7624c8b9c9973186c3518665123a2f8c3ff4c6386764bfa625c503125e4c9493684a7020e1064481907117ee101c609496b837a25aa590c61f16412fd660b890914e52a4e004810d123a2f4a52bcbf514ad294652881c5151507ee0fd8a92984307ec54a45a9983a507c1cc85a924a5267e4cf81bd281a33fa5fdc66b1c8d2fe6335921697d70d1c9ce405f913a017a31ec4fb0c79116e06e845a951b18e4546491589ea245253fc0db14fd24ae06d892a972b2d9c73a48698cb621a257cc6e30b0d132e2658af8802b06c400a4b6f804630825b3c5951c992d6e0388eba906f129c41b45138a5a144a5a8c66b24192556335895496231a8c9664aff8cce404231bc6371f612bbe29a8e5c8923030c24844018c0210020f2c61d03c92b3e3139004951b1aa47da41fb8cf23e6a0cec1a503f5036606c819c951319aca424a7f88ae471a495c1a51255238635388e0849b33a41264a4d80121a44402875f0f1e29345b748d98ae223648e54a4d821a2d6c5ca91af16cd272e19d8b66933f29340e28a8492d7071450e491d8d22201c3aa87dd0d4616349398fc29087210c7e148e58a662fe2471c679287502660098099009a2c8a45bd449082a03140939458915700246668d1127e521a633094bd107d21961c483c7809a0f1a419c63115a9014604b8050904f0bcc2c244b38cca163495384b30de12056649853518e51e666768c731ad62e2c31f8cbe8f1329842998d488f0b02440cd47458a5a14e453f43cf879e36c235ac53321951a264fc853916ad19a66ab8d5e8bf72d4c3a289f88bef002486545f1a7e643042808d9883b30764544853f1a6917a60048691100e1f74404866527e64044a0445e3868e21da2edcdef01ee237a133c2671869172e64d85a51b1116b628185ab8612444a2d2c5030202227a2d1cdc51ace21a461a4599856a2f1ca4a8c6a8aeb1a9c3518c4a87f319943c28826879f14e454643a7948614e466843978b320f3c1d384ab072d0e96058945684131acc35a828a836f14bca3940098cca00241d2820907f206dc6498ca524b2326c28086a30b1a4bcc5e7911d19ee52ec40388050a5a0ecc9068c89189a2dd407941b787f20824004941b036e4d74896950b25160742243c107033506de10483a5283606dc1d984870d462fa44328c3a890f0e940db83b30cf20824a0d911d100e1d541fc8cf725020744a0f8dd5020e176c92b85a52a6636ca0dbc6790412506c88e8807074a0024332837d03a2041c0db87d717d23a7c66e41b7836e08241be941b0aea0fe424381d1020e19e488e88050ebe202410483a5001219946808d37235e45b46698e9f1b3906de104941b06fa07440838009074a19c40db8be919ba1b7407991b520d60c520dbc2090cf2506c0db8cf68aeb360429b8d22836f0fe40db84878a6e121a0dbc3f9041206da1fcc20900120e941d883f9192632946328c810d4637821fcc009074a0ee4104941b076217d41fc8c3b185e307460086a3251a36ea1fcc1d1283e041c0f484d50cba171a1becc3b185e30741be8c0084130e9400485f50a061604979820907f2168c6528bcf193631943518c81264215d467b8c4d0a623224252926d265623941d48b508b470e94281820902021a1c2198309113d082634383a50b02140c2fa83b9041224bc9368101061218642538be90832168c6528c6526424afc64445a3a4da227c6918d77183a14c4a1f45a1913e33ca2a6d08f0af614d42a6457b8cca42345f5880718764d742b144b7896e2fc22a6cbeb185d12de7b18cf2874b1a1c25b83a527962fac94144b7a5e612dc9a78911223a201c40287550ebe15346398b0f1aa2303ca30812f05ae08a417f454d8a9a2fac08cc11918c9153661d8c1d251a22ac60044b7a93e51f45f5940e890f2c0c2fe8d3c8867267c58b43f98a061864896848d076649bc21983f88203040409c442d8a0649b493784a51066532c1d4841487cb13fc63943a59ace17f458743658cf22b3a0dbd4d31b6500261b2940f06ca06dc00486870bea4a0c2c983a50cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc06e8155042908ee33c868d100a1d7c16e833b05fa05144d34215a85613fc27c86790d1a20443bf88050ebe201c3aa82d728c2240c0a0814b05fe0d6c1128b0682ab00bc27c867900121a34403875509da05540fd8eaf042a041c48188ce842b0ee4757892f023a197427081fd1f2907ee2769251174a546a0aac02f09f20024343830702f213b408680b98b0219e4004815503f6305c16e80b883f744b433c80090d1a201c3de810102aa305c5fb88c9119a163405c92a7214e192c17082df073200ec1cd892f24da1bac2538c130e461064203909b25323e720aac67905ae02e46c4410d8a0213e433c868d100e1d543ee84ed2a3635ec481810710850376017868713aa00bc28084f90d0e0c1c1338cf081731a3440386a30cca163495387fb07321532017c02f194a037401780090cf21a2c4038755017230ea06ec10d01ba002433c868b10221dfc402875f100e1d9c3aa802f18764fa40fd81551a92480c58641fba8c200240fd83f92406272a0fdcaaf1a5e2b920aac0090cf21a2c4038755005e30eca3081e902aa240c0838e1b021a202433283c9247e07ec9018bb483f72c048b68b1c82ab043400486790d16201c3aa802f187629345959203175d04360178c3b001219e434588070eaa00bc9f48d6b001219e434588070eaa15ec00486790d16201c3aa80dd1206041c9f492a1100a1d7c404802f0cca0434896815507f2035419d8cd71a7645b474f8da082ab002433c868b100e1d549508687061600bc9f4810d225a20243328b2b160245b458e84a521e614dc58a85a5164904366b280d5161903760178d0881ab07cca30402f81aa00bc62a8bcf00122b645ae869110221dfc4068741057e45cc0f7823b02924eaa06ac00901ba03540178bcf0d2220443bf880f0e3a28e456c81bd1cf6043c9d5823102ad035606a86290cde0cdc0178009021a46cc0aa86ad0b322f3ca098c7282ab1a4440386a30cca20543eb410d81aa18a433780dd066e00bc8d980090d22203c3ea810d0d5a18746498c65038a0efc2bb410d979e002434888070eaa1a8c33287d7021a31945cd83bf1926313429687650a8a3222086c53719250356004802f15b22f3c06a8c9a81bb00bc62a40d58b1a186c0f9898e805f085400486790d16201c3aa86a301ba00bc69a81fa805f00bc15180dd05961a1c185850320be16942d48b16805f0a8c10a810d00121a1c18584b31fee142c34384b306163fdc7fd86790d16203c38e815510221dfc1ad938b067e0cf4403872b06fa12c42cf83b907e20fdc1f08ff11fea03547228ff3005e115c1bc878286fb26ec904886685470854004837c84cf140c08085a081bb0024086821501ba1a1c18586790d16201c3aa82671f52240c6078a250dea3072133c50307720a8c2d141fb84ce3ea448140dd8d0e0c2c33c868b100e1d545b484b31fee3fec33c868b100e1d545b4859f10221dfc0fd83eb07e20fdc1f0861d1fe23fd47228ff306b600bc1bc80dd08ae48ca259c1bd14a107ee33c868b100e1d5435184b3120607ec7d444b3944a2db461741fb8d46139c1dc81fb0b1e19e43328aa087f319e4a3086f3044a3b2a10ac215001219e434588070eaa0fe425984b68b530afc5cb44b7801219e434588070eaa1a8c69a90cb297e303c198852f1ab2309a259d3e9161e480c5c543f987f2172c08643f9842a0fe4343850b15e630721fcc215001219e434588070eaa1a8c25b93e90f324a8489383a3285108562d4821507f21a1c185810d001219e434588070eaa12cc2e582cb169a0afc281905e8b9719bc19b8629236516a610a810d001219e434588070eaa12cc562457ba8c2240c0f481070af508561fc810d001219e434588110efe201c3aa86a3042a16a461781c5280245cc5ef8b4d17364a345e98c008b53002433c868b100e1d54a30890303d2041c70d857b01e652dc6318cb28af70ee48f842158d462c9c5629461120607a40838e1b042a2f4c58143f9821a0fe400486790d16201c3aa8bf10967240c0838eae87f32bdc08680090cf21a2c403875517e2480c5b883f91746240ca3083bf020e07a48f843f997e2340408680090cf21a2c40387550d46416c48194610a6e041c0f48e1b19cd04361fc810d001219e434588070eaa2a3c4848c3487f315ec004810d0cf21a2c40387550fba1b9c5ea861b0d46099e60783f91449043608684b304cd043608684b30d0e0c2c2e544b3801219e434588070fba1b9c30d84b303e224dc2bd868b100e1fb45a68871181d15ee0048687061615ec08645a3801219e434588070eaa1694625457b8cf21a2c40387dd1f861d5435185a50b5112ce004891d161e12cc562454d892e24ba148c29127f60a4a086c68700120c2c086854d0cf21a2c40387550af6048c5b485a3133e4bb478a45a38246186c49b896b1f523c522bdc009021a0df468386870616153433c868b100e1f74351861b0dce3f0c49b8399167915364f38ffb1fee18241fb83f107d60f842e68e451fea3fc47f98069233e179a1bec6790d16201c3aa8b68821b277c2bd837d0a9a542c31f8937021915362a685a3181e4da449b437d8af6277c00486790d1620143af88070ece1f741be80f30c7e2a4c3739231235e24021bec0090cf21a2c408877f100a1d7c403875506fa36cc6c48c35038a04bc16b946106b6) (ReplayFast.packedGroup 6 0x480ca1c8fb90c8a430258ec6750cf2323a497d2571639110e00483b90a0624bc93692f3298219745f48f950885339e48182ed277e31ca52fcd290c3a0b5c8128a5e99cb30ec6078c2f179e1a8c5054cd79802309c66b93431d790f26404916d100e1a8c72383c90fad336e3de8c39184e30745e7947b0b1e127c84090b917bd335e91f8b4d28f64d42668c5550191332e0d980c8998742845064cb9a8ce329265bd5311751317e62f8b3693ab27545994cb5a29a0fd42254cb187da32c24cfc71504a6082c8f480c3133d32ce3139392975f2ebc6a24cb18d76453486a4ca3a29a42ac14740a38146161a637c46f08da1b52631ce2f2681318650f8e69044a39e262fd3371a19316e0978c7298974b049f9431b85ba0c6a58dd2d90ba9213612092b9109a2c4257dc8790dba465495884930916272a2fbcafb16350ad691f8009199a34442fb82b524292a4e54993f297df2fbc59641e383c61762621c6dd0692442a549ca932181309669f86211b8517de66e85f684cf12949228266982b22d4958901487370e6c0e54c0d8a02523a1b2c67706c930261628c079ece161a602c7a50ebe0bfa5fac62118c92fbe3108b0297cf137417f44ff89fe320c33d8ca289ff19f433f8d8e8283050427f4bd590e654925e9cab10c4a2c0a5d7c50109f22e4257dc52d0a6e2bea320c68d2182201c35286410d4e29043ee8cb71ffa32c25d1c34b02dd1d1636e80c3018a0d2c9be43f98e8a0fe254bca970a7236fa412c825235d2e6e179844c9713373c30d8dc89707283c29c8baa96ef4c1c2274b71952214e46da4b69893600aa59ed1390c6928ce5198d4694c7298c6e342b7843a30a415b4b218d4e1a8c66f4b198e2a082c36849a9873e26a258ac3bb24ad2c1e8aa88970da52bfe0b981b103661b4a579c55918292bae7eb8fd9016a0fea52ecdb30c4234da224cb23008a3d5c04e8449016a4f721bdca5d1d8e201c404837a95830fbc2674a4d8c762932501ca030a7a14cc5c14215842a1122550ccb509e213ec6614a938cea19e46374a8587321352501c9ff0a5e280a541ccd30a6a32fa53ed4e71fca29c6061825114e129ee73780c894e30c940d8832a93af24444eb49e79ce215e421b8524825b279c0968e2087cf0f9c2c34a6d8a5e14f45374a65a512225c8774a6399b609045d940a183360284058913c94b3432c2e54a5394a6372252ac013004a01f48af841694a718846a341e783ce35742998a6c947729ec0978a3a8c6f47e431b4a518a72349a526c667284116d62da927b073e34fa1fdc37307f5290635286a7199528f669b84fb1a2d28ce1cf8d6e945b3a147fd81431f49285627c85011a39282e33c8aee93fb0aa498649f99d26089c83f49e79ed205240a18f0693bf384c1128e1493ab186c596447988f24f62096c12d1c7523964728ada84b704bc12d49cba03e440a2e7c5cf0ba2174c83645cfa082173c826421b843645441b849a7934e4ccc72f822b2035269e81c939120191c9663e921484e309c4392499f818e4baa4b5c46d0b052476313913291cb04bc58c48cf825e32520f3c53d0a5e2a0a0dbc1b703cd232668d853314a913fe27f8e1a90e312a477348698a6e14c429f8a7c89ff064c1df862719fa2c8c023916b1856027405a80e3083643e21bdc4ff06f6294a19fc33f0a7e2392421c8430a7e14c4501484393fa14cc5bb480d901a14fc2988a40901b32c42998a3c8fbf1f7c50d852f142d1f7e29e8533180d02e625280b9070e14aa3ccc5330a6229623c1d3b10ae20a9c78047578766495a31bc63724291d0633b84f524290a8e15185988e47316c516853114651c763c789f8856f0adc36846f588e21122379c93715a11ad63518d2927e519a69ea87568c7f310c6238c490c7a31022e5d34d18d916be30d861d18bd169650581171711168e4f98117161916863468599900e20243ee8afe8af71a9c86545778c8e130a2a6c6a72181151630f93f289ff187453144b785ae4f7a259c7df1581110e91f90c0854319a46ab852f1b2d072e92d87ab240a0a840e543f99b2e14cc54243c98a6e29f21bec61f16990de694690c0867f28542988a1a867b3e7c91c937685c3460436942df944a14cc6134133867e04cc17e42a38732495a133c68510d2198a11dc53f2195085623883fa83f7153c9ed41558d4616342d78ce50de10536351858d088505061df9256821b1a8c59040b9894a3094877402f805e02e408684f918fd043601784ff09f202e433c84ed00121a1c6a781010d1a201c3aa84ed060e30ec48181070282135c0a683ef1f4902e601780b92641037633c86a3218102e605c8911005d02e601780dd09f2140405c810d001208ec0aa86790d1a201c3aa82a282ab19e435184ed00122e44661861f077203cc860926d14e214cc6b8410d817200bc28084f9001233c433c8eaf020e1a34403875512062f9a05cc009005e13b408684f9042a05e434383070171043601780090219037606e802f001207ec27c84ff0cf230140aa8a6083f707ec01784f901ba19e427680090d1a201c3aa826705473abc08389031839099e00482158cf21a3440387550d462fd430d92a70732135c93681071206286435a8c1283f700bc28084ff01ba19e400481fb14ca055460441fb805e19e4004868d100e1d540fd810c82ab0b5c79640dd8012)) (q (ReplayFast.packedGroup 6 0x12ce3328aed21961ffc6528acb09662b321b6cac50d0e0d1c72a806306da18bc58f8ad916062c5c599858d1c9515365f78ac312862b4c31e86790a9a2b8a151c11910860a8c3e092f30d1a201c0f9875522b24a1449b47c1908615ec1518bdd18761f0421693b9067e43023e0cbe70f8219e45df89a917811f06860857b8c423002216c6dd08590a8e42180a30d0e04644ad8063054644b431787c103e615ec3048c468af70d1c72a857a8f830cfc61d858d183a309ca3d849f0c221f0484048438232028c61a863d29be1b743468807108644b4a0490c1085a10ba421c7550cca296c58692cb14850db619986dd0daa154c2aa909106d918f6343834712b6395403182a30c5e34f464d8d891b463714725858f1b8615ee832930f03d50a8e1a38e550dba4e9436a87450aa64242133c78f156108ee1208bd68147028c08c823b16f6099c49b89e90f1e2aa454e8aa30cf221d431e868d154e041c1518aa484cf2b14a628b4d03e2293211dc0a302322c4c5bd8955047631744b6867104ce1e3c421857a92db2bb43c7857b953e15ec54e423b82322dec589896d156e2ad455d89e30d4e08ea4b6c9550d0a04645bd8b130d0e028c36e8b4d03e225b43388267184e2bfc5ef8a2502b60c247dd496d94d229324aac11916f62c4c051896d191e1e3c54f8aad15462784353853f12a9323e4b68c5d82322dec49b80a292db04645bd8b1318ba17bc55b8abb13c61a9c4b64c5d8d0e046430480a3169a07c4623c3092045305616b82d915912c4e3438c14954f1e3c86086a5154d028e08c80a329be2cb461a8b7b191e2ec2051c119186a2dec34386dd182a50240518c47162650245bd8c2119b1311e52d842f0ce2099a610d0cb098e2382051c119192e028c4a190c0982b0cb41a38063137e256c8c581710042003c01193990499256e184895a9627430433b8b1281470464343860902322ec469e8c9b151e07bc0428cf11da213b40514a43948632ec66284f107c92fee2c6861b131d2fe64038805164b0e645a84a7b83e62382208c879082229ea586d28522022a3a580d12d21812a365928b010c7a2c32526ca8d149a43024dbc9b717612f9e70f8a688bb70cd41b6c30906d90d0e1f383430bb52f8e1739306976b07bc80b4ba98db61b3c8f7858492d725ac2c34ba599ba4fca0b6c16d01712e7e35386a319792df624c8bf896d3048c3518a231bb90dee332868d06f6430257dc503180d22de32e8be309a920a6a65925d24da0e1c45b45db990a15d6a2e82b487cf0cd4a2743799e563d0c1188e20856b176c98f417f87d60f9a08cc02f249605fc1bc8119056a002457d80f30aea20a433493f309da546c94d810724a120a60bf837915f603cc2ba8119056a002441483b90c0617c4936925718fa2da42768f8296d3310429b8c4695f71a1c1bc81190b5a00ba438c65910e1291e33487d693331b749e14829977e2eec59c8bc717861a9c6f142b59a52329208cc17f18e604645e7417f948e0de40bf82b5001219e491f80f314ce430439acb270a6e2c0a2e1d23f14ce170c860417f86f205fc276802f22f2444a0bfc66f02fe18a42ce417f86f200bc00486790d16201c3aa82b50d0e2b145998ba5066a1d9c0ca8159156226640bf8ae6896f0c246a142b5801212dc15a873509da19e49d1925090133e545f191f08e6b0de439a802f096e002433788290cf21a2c4048cf101e652b491f866517524ba45be473586f200bc39a82b5856a291e314866f21b200ba2ced0c3005d0ad657d8a470b3a19e415a4a4795f60de401784b700121a1c5238cf109da16aa523c3350012291c27692210a8248fc3328bb516fa2e2c5cf81b7080e2da2523c679148e1a2a57dc4b700122bec5f3908f19e12f9e57d859d247e19e400494ad17162bbc5d44afb86f200bc19a854f15f516761bc802f0d0e1672523c8070f4e1ef45da8b7d1716110c5cf44b7896e291ca8d8c010cf212dc5238c3b251a30ec351946b185d291e1bc802f0e6b1a1c2d644b7801230ec94686a30cf23004607853b2181110ea958c5110e50f9608b8fa327821a2a1bcc37900124dcc2218c73179e28e408b92f307ca1a2c40387550f4e339a221c37926e600242218d6b224e0372241c76117cd110e33c800908861a34403875509061f9ca4b444397f600bc3378f85096e30ec017837926e62fec2218679001219949e2868b100e1e9c60a8c390b1e307466d84990e6a018c85c8a46982b180c60a839919ad12de1bc93730886002425b444388862a525fdc37900122fec67284b78cf212da5fdc67900122a5454586a315dd297e9dc90c08d6b045c94d44d3822e474c94d86a31921110e00480dc87932e2c3f38a0c86f31ad4004844307720de430184ed24da36441e443798cf2297c1dc86b509da49b422180090d1a201c3aa837909a619e434688070eaa480c91f8843292643021bcc679077213b49368009298a30ec9e3837894bf1ad427683b90c06110c00485ef0d1a201c5628bfb0eaa0ee40048c5d09a73e5432e84d28d6b110c0048a5f1f721ad46524a5f8cf233f461086a314be49a49f94cfda98a30ec351928d27e52fee56589e517f62b5a301c6030dc931763aa8679247e27a456289032182041c35286a3125d0f263328c5d163a3244346861d079133c633c912b2405323e34688070eaa) (q (ReplayFast.packedGroup 6 0x186c351868718d61bcc51740a984b20c3c2c6861b0d4617f420e866709a619e416b868d214e4a9c403880503f207b41ce87ed0ff61d7c92d849b093a212437581cb0e8e1e5420480a908c2091c30944d38b1a186c3518afd0d6a28d427d85fb131d12ee1e486fc82170f242d1861b0d46188c2d186a30c360f2425d810b0cf23c7486044bb8b4628444fb8c7713c50f261d6832d0bfa1b8c1a38ce907920eb403184bb0b3e1e3c2fb88fa89770eb42d1861b0d464ee403187df21810f2673595110aaa154ca4c43ad8b46186c35183c910da0eb433c871d276e38f425d8b08875b21b41e485a30c361a8c3438afd075a134c63586f38de62db2269c61b09a50eb657e8a35075a28ba436c3c90dfb168c30d86a31e3a432c508810b82162db45e343c98b460f2437e886d097638f4587486d8c361a8c4368937159921b629e86b48dfb0f242d186fd0e3b29ac25dc6790c361a8c865887509764a9a37eca2905b248d42fdc1f313c90f261e483330bfa1b8c84f8e6b0c56168c30d86a325ae24bc2a78e0d239a1d321e4c5a30c361a8c1e485fb0c47188c3c7871d0cf20b5c9db86fd17091c765ab91d316a5188e30d86a30e3a19e416b91fb140a2bbc4ff45fb8b460f2430d86a310da3c7486586228793168c30d86a30b3e22ac3c785f70d22201c3aa83c90bf522ae37185fd0242168c2c6861b0b3e17dc34888ab100e153c3f691cd110e1d144878405081a184480f8f508b47238c2d18671119617f22d1cc3b194a19e44e6887503e6168a497c7df14bd238e2cf8c3b2a161e3c49b8aae8b4b32942d288e291f7280c5c583e5141922ae3ef8691181e309c403849b0f4e3ea425f46239672042c5dd8bc70c461a9c5b6486d93ee284c5088a17143a188c3538a0a8f031e048c24843908614b42998a8a9087367429c8a809067101c59947c1804605c238bc9cd17e917f63e085fd0e2e2c0a3e0c7c10c7207a44e6863903d22fd4033480d8af629323e0c71718011e661a9802e8e2f002438b474f85b250f238bc7170a7e188431c81e914991c5e0048a250c7207a44ed44c3873e130a334c68d254e16345fc460d8c4216862d0860d275a4fca31cc059005d168633285a10c7618e49684641a4e22ff231bc1170c6d18fe3108a3c8af715ec61a463da31e2f7a306d29b0c72191448545f7936a274c3c7942a8be3045474745ef8db643b22e1c86914ad166635591f88aa314b43cc454d8dc6154200bc4a7002d114e878936c86db19ac9e443438d4a4782164c0ad29310a9629992c8819f21e472440bb8cd621b205bc19f1c9d028e8e4925c80b3002405180b706da01642a682c7017618c42f740bb8dba046400480a3066a02dc1b683470a9a1a1c02c82a5019e0d84366834b017623ec2cc42a586c20b1c366834b066a05e41a9850d113a17bc0da883308a6182483b8ffb20e606942b387c71255016608c800901460cd405b836d068e016416486dd019e0d0c15285ef20ca44b468885c30c8117be1a3834b066a407c03c8077123e38c21a1c6dd023200240518335016e0db41a380590592033c1b0834b0d0e18246fc83430b31033e4bb8283019e065a2ccd12d00121a1c3048dfb1a222a4a1a1c2b5050623e2164c1190012028c05b836d068e01641528339066a1b743438971203e44b41a1906521ae4dfc23b859906120b2410681dd0bde19dc33c83652772537c63f81f30c190b269e782c90cba44a48ff94308bdf1a34402875f0bde38e476586688bdf33342f84599823200240518335016e25c41b6834700b20a9480f834320ca44b468885990b8719e41b293b929be29ec31f4599823200240518335016e25c41b6834700b20a9480f834320ca34448968640868701641b68347023200240518ccd225a1a1c304913125f60c243a78342854b0cd4772808f123e033e0cd80f7190901661b68347069602dc08c800901460cd436e868716de04dc2a682c700b2435c2ab92df203d01661b0825902f2182489880bb00b23fec6fc9023209641e47d29091216a0a940d0845304ea0a0c82c8eed00e600cc067918c8a9b002405184b38d0e10b636e8335268d0e967b3901486db00242b180a2816f046400480a30d0e2dec05b836d0c5a26642b1834b068e1b341d2842d0b8622ac33c8ad0874b0ad4259919486db02dc08c800901461b7434383a50c5a266485a87170ac61b342a6836c8ac70cd434387708a9b0c2447d442d8c5a26646888ccd16f6002421686790c7e3084672442d9a222dec32040b7885a046400480a30c5a266405b8d110d0e15341a38ccd16f6312a05bc68702320024051842d0c5a02dc2a6c3350dba176c368918b232e193c8d98ea2868717dc2f790c0816f0d1c05b834b056a12cc8ca85530612500c1a144b381c6499c1f3800f190910b608c800901461b74343862d133242d432780c106db0c249608df6854729649f940dda8a64f62051c119014603745f782a317de2b144f4836d15ae1a8c1b290c086db2fbc4f486790d1a201c1b6867910ea432c2cc81070d4a1a8c1cc892e86db27a4332856315190a8e4f4811915a6432c3518b2a81bb046489680a301ba24dc08c80a318761a8ca62912d14bd037608c912d1a62326c06e8dc48147028c08c82a317de1534562836d14ce12cc21683650d1a43044038805101a2bc42c68b25254d) (ReplayFast.packedGroup 6 0x89c79941cd805e342c653833b19bd04160e683830b7e472c0fe81ff066e3a049f880f7020a102c98a41cd839a1c74740833727e203dc04d862909a6121c3a3816905210e0e1c181cd80fa07321c1cb67066e1e5474080f727e107361da91ca81df126c08b836c806f0b5c352866b1ec21abc40b911f00560e0c3ae911105d614540e6803701dd0d5e74081070eca1d4c3aa91490eee0d5c8e043b78c56422c1db8ba6949b127c8fb4a4384820c6c91291e28dd714e40878909037e1baa2bbc2ef288e1d6c2d987ad0aed28f6312866b0ffd287e296881d0f864e3250ec7e505ae515235ac4f70d690e761ce8202941b4bb427d89a2915722ac4d345478a9e1b6c329864f0a4e030436981b105720bcc80a41758a42151a050c0a102e9282e00891d88e0332a40338c9a888311043804a05a91208024f4d4f313d111064f4844129e62d3a501d18b06e127be16c82dd156927a659784411765279619a866f0dba46c2125c24b01e526ce357949b2181100634090010db218a44f289b307aa10024f2c34713c30cb43688f0d06e113f629a811509fa4d9c0e149db821e06fc83d4809901234124dcc1ff03fa009a26cc663219e040c26c49b58336065c07b8860935b1b842ea49a98c0217124c7cb871616302a4b8c4f5283925b62a783e692b731d429a8c9492b31b8c917494d8cd625324aac50324e9250e2468d12926f0c7c947492f9aaa433a468c1390276003c05890c6915722ac468892f044a318426f8e28925f396c26f8e2691a3287c118822b2069097e61e825f11a230cc0a58e2491a3097c4688e10915722ac26f8f711c0638b2482c905134d16a658b85a919e523ee06391908513077496c828891c74c1c20948b194e205c4a7348ab98c24062450d13110724452449c0e9225d21b61df88bc90d3386c08c484987ee2b02231d04108c64122404cb2d057e2ec23efcb3d26e90a4631482908f9f448487e47959af2009c0ff8b948e8f18a42cb81fd0b911cf632e8dd11e911c5e33687168e3b0efc40447178db23a8237ec53d26351bce39e836a8ddb19dc60b43c5878a22da102c66704091bae88481888d6b45d43e786ec8d13370429a8d6e8cd307cca11463fa48630ba31ecd010a6a33b22b5c2bf169915862b09153156115860f881f71589157e2b585610abe3f722b5cfe10ad640a2318d14b2389188e5ff9105026d17f67d5883688334c1c20c45fb8d661aec1ba45f7823e495a2f9c11d162917ae6e085371a8d0f0600b8bb70782047426b45c3986214d460845b199de14d4681448f90d2123a2a8c6bb1645123e2e1855114a10fee05a848f07f5168e07384508b4319547504575a8da13822b1c763255249d227dc067005d134e04d83371d02134c0cb43b7812e0eda1e8c16506550eb6247912e85ef17cc1f085ea80cf002403341258aae4082033c12500ce0bdc33888ca85ef0494338806701521a1c36e89991c120bdc9bc83e7272e155415a43658766112a17bc0a90ac6019c0548335024a1b743388e0906960f441d68691100a1d7c403876706920ce409086870b3e0c241ba82cd012244ec0cd81591b56041c08d811d05ee402416a836503e6131c0f88b3b231e2d0a1b2c365062e3a6455b43d18d0e30344c38baf1dd6546a1e4c44729d10eb609286710152019c19a8691100e1f744cc86dd1c120d2c19c8619075a0f441e48107032a36ac54243c9900a1d7c4038755116226e45e7863d18390eb6402875f100e0eb45e58c19231e2f6a1d6c7670eaa26e41d68b64824b02a403383350dba0f2431588cb25ae4e9c32a812509771b741a388a12a2226b436844b3877a08ec9d843c981520f24259449d8aae18c486b43c9897602a4033833507921274048913b01d244bc0cd84d381ee2e6224ec34905990f26054833500ce12ec8f580910336041c30c83c9093912ee2b180a8893b423c34888070eaa02a40798ce5137222c2243d3f717322c8a092c09b0c563a0446f80f7066a354c09280110521102e1f583f104f90f260548067090e0ac604d862b1cd6033c1e485790562102a243c0a90d0e239c1f3854f0aa6155415a809117d64d8a1f3c8790dc60cd48ca91cd110e12244e543c990f246548e684890e990ac604d88df036618ac43c8dfd0a420ef49f182b1173509fe1848df880cf02a419a859f00b207e40f486dd04fe019c338828728360bde3488bfb100e30ec24382f680cf01640f4827f0792019ca7143c98d22201c3aa805903d20f243ee87170b610f261f3805884ff167c0fc805901521a1c13f899905024bea13fc0a90b3e07e402c868704fd033e1e482c5019d019e31f806688c300949d443e783d21a4440387dd0dce30ea13fc3350612354c13f91b6879321e491093e300c24ad498e43ad8eca314437b439d850e354a123c3e70aea44f211dc1d70bb107e61018058815300bc00480a88217123444940a98bfa02a433888cb021607b63438e86821707b408580a90b46186c351878f03f219e434485a083f3168c0f6810b0f1e02a430d86a30cd22d849db89fa83db1a1c74393b90b46186c08580a903da186c35190c10d1a4a9ca728807073212943f684d5240a10144ac41ed8d46072c9db823b168d072e509824113ed042e05485810bf902a62d183ad0792042c25d80a90b1a186c35181cb0cf246844f790ca8397)))) (q (q (ReplayFast.packedGroup 6 0xd42158c8b225e1c2c38787370f46204c82686cd207a0dac1aa82991282071c260856d08ae411c1f1904080730d5c0bc8015207e3f9c2e190450196039406f90331da610ac64580390e1a1c3c3a887a310264134366903d06aa0b0a00ac6891cce0054034c3ed208d015e0d181a1207a04d47c04039800a197c32d8661016637c412c825d049e40c200acfe70162051409d8f80800b3f9c0028e6700ae053c823400580ae411c00a85c3208a032c05880df1da63f9c2b68005207e10ac01c8179030205f47978fbf0c7e3f94821850d08aa1e047b5403981be3b4c2e19045000a40fc2158057208e3f9c2b680cb19161c3c3d18484800b00141ec9040800b037c7698fe700ae411c00a85c3208a00e481f8005083a108c821838711da05d42868fbf02fa067c034815f01da03c48c08f8080d31c9c3d18e64800b170c82284571fce037c7698057208e00540588a7f0f3e1e743c687930e1238d47978069000a0f2c26f863c80d3037c7698fe71c6a3cbc06580b1011202ac0bc817d0a1a016e7f28fbe80733f9c06f8ed30b864114065842b006a29fc3cf879d0f1a1e1c384812b074200e40448f8109623cbc0bc90c480af00542e190450196015c820805b08ae022c7698069015a40fc21580b7207a0fdc82584810f3e1e342f386cd0b9d02de7f380e5206601bc2e1904501960a640d18710815b0fb4034c069002902ae06580b11c6a022410c86508117005406f80699fce16c473340578b8641141ea903f07c2412c02b8ed301be03847338b7f20663bd438181c90f96410c23885cd001217fa02bcdf1016a00541f083d5207e170c82280cb0856015c81980e51fce399c0348821209a022c36394a0811740fc2e19045085601fc8258015019602c46f885e112ca410c225845508fe157486d869f0a1a147c0048fbf1a4a4c1463380b702623e02034cfe70f3a1c2415084b280af170c03f82bb07c603aa00ac5c3208a412400a85671fcd005682480152082015c7698fe700de016c2e190451e3601a42e1904508b2144473380e520660a6414a903d206215243cf879d0f1a1e4c384808b20860e0421180bf08be10242728fbf0a1a3e0419081768117170c82280cb016602ac045900703ae484441882590642117404640ab883a10ac81f8387243d01a6826871900de016c2e1904508b2032c14d845b0f361e4441181ab09a5015e00a90412092015c824904300ea3f9c070903300b6170c822806920620a5478d406981c2037c2e19045016601a40558277242102ae7338b451dee401a034c5c3208a116406589c680af038481985c3208a116406580570df61c143c587a300d211fc22d8377083a487c826405781c240cc2e1904508b2015c75640698b864114070903308b6413422c80cb08fe10747f381a501be399c05a80b107961ff427285cd1f0245bc81880ab0f92152c28687070825015e06f805b0b86411422c80cb0f3619540709033016a37c414c829b207a413402b841525ea1b2452a405781c240cc14a90310536413406f8e670b8601a482240158b864114824845900ae0054821838d015a3b4c06f80e11cce40cc14d82950a924134818879f243e1bfc034c093087a0acc81f8b4500d102b682485c3208a1164056870f0f46152438cd03301ca0d5a056d04900ae0054821838d015a1a2473380e520663f9c14d8295209a40c490f841d21c6022c71a90071e5e103c0eb94cc8d133f9c288c2a102923cba22ec17d1f7d0a8603280b108b900562e1904508b202c4344879f0f3a1bfc3c98709002a40cc07080e51da63f9c2118e35054111768a590f6802b170c8228299052a40f481887191da6005481f83d708ba0f6473340159ed6322c286851102f200547df445d88ba033238cc0df1cce3f9c0a490f722ee3cba344c5c3208a032c23f84231da60384756903280af170c822904908b2015c76980df01c240cc2a48e6700aa170c822845901961e6c32ac8230d1243da2a4c5c31d5a411202bc5c3208a412422c80cb00de19547c0805703561e4438c879b0ee611fc20e842b084640fc82190bf0a1a152426e83d5208d195632a8fe68df3208c344d2891f7d195603785c3208a412422c8655033a01544688e668cab170c82280cb0f3611fc215903f07aa411c1ec814f1ccd194679790430c7f05e40be8fbf01ee3a2231ed14b1f01170e07383579cce3f9c05883568b6343dc0a491831e5d0a8615090f689a73efc9448f80896738d479744af9fce399c1abd0f702920a868a58f2e84d7205415084af06ae090413586f9057e50b2257c86b054209640798a82874719b436c91a68707450463884ae84d718f41d1942d096609ac1c18e1f0c7d12ce4f2886a84d718fc135868910d619bc19a86e123620e8a135c3830d120a840fb825910d603cc54182d906ae09041358339237909ae435826b057626b2135c2d9054207dc7cc826a86af35ac29a8dbc86771b84303865085430d5c19d886b074632dc08284d31ac6019c1504357874632dc315833b10d6232c36e92d70ca61954327812515e612ec84884b286770e8c2698cb706ae13ec43585b112b60cec6b18b7510d50d5e435810507050cee38e85c306760d5a38eccc10a6a335228ad157179a009a269ccb710d61c5c1d1440b8c0e35e21c1cd670a6a36ca148d3b121d20ef20ffcf2b1c42) (ReplayFast.packedGroup 6 0x34c613833d11962fc2069c677001224544b8847d080a43e202ec0d30ce21e645f888cb169a03042528a250c4e0efc49891b524ae13b45ef8cdd289230ec0048691048210145b68807185e1d9c3f6854f0c2e01742c78c3881a702a461a40cb98764d74082837c81831b7401740b789f630d204bc04501ee062c08f408b84260002028d19700a102268d792c712f901ae7f48e4080634a2444b803080d3080c0348bb1186a0c340444069811601ac2b08069169a27345ae406980d6022c04b856104060b2c05b8bf10ad601a205bc06b01161e3a04bc2671589022e0358203136e4a0c18293cb011251d427c843281130b2c4048bb5165901ae1658c5f04061104034c30d202d016e2a780c105724572005c6dd00163b7c02d8069216e049485a833524ee01ac184934a80d73b7c19a86dd274e224c028c6dd059a407c5af400b93ca0cd436e86b70c5625b404491a70cb219743308b1904060144035918b232e4af4005931922be40aca918309011603a456a400b8552002a035c42d00a3022436e84ad094a0cd443180b718861274028914f002201ac1b880970122407a04bc335042d01ae02886dd016e127462183350112129431586b712da469c431918b0017002c8cd905101164d82028c6dd016e127462183350112129431586b712da469c431806b13ca080c32c8b190cc2197498c920722be025c4da80510196462c0da808b20a1032e30285ec816f0cd404484a50c561b7435b896d234e218c4f282030cb22c64330865d11424c648af80972056196428f852327b23ba43ef406b8c56279404486dd0d6e25b48d382030cb22c64330865d0c32034c03c815902c6147c29186d327b20ce431780db00d602dc3a6941508de22842259319012e457a05bc3350122066c08380ca80d71b7435b91a70c56279419a80b700d6041c3c2941481a7022425284ad066a367a046cc1505d9022e9818523089502264f2862b12da1b7435b808b011244ec0ac83350122066c0838ecf016602b4101808d016e094c579861901a614949ba93ff080a10dc317833901b603945578aab153e1eac96986f681cb03945708ae515c607dc2af8ea681cb1bdc3b4876b220e1fa487e81f7107a2caa06dcac318762a6c55b858d13de2542069c3350336041c0ac86dd0a424a242258f7f0baa0ce40658abd156a096c54d40cb982a0bb43a9875f22920c5c564911915bd02de05b8ab3166a2ba42208ac715b61f3c18d40b7801213ec561929f15a502b611086852619023604480b3227602447678af3024a02b40748ef90896148404687df27fe0d8476c408d866a066c083862b13ca02341b08bc50bea4a2405b80bf9ee639640a18fda816f110426384fb29be21d461a408d8dba413c04640ad811244ec0b383350122066c57986dd06ea02b41848fd510c102b60598ecf211603aa044c6dd1d9e2bcc092901f0192442c04491151e1a1752055ce5705ce5282044cecf00b604945798ecf203e1b74064910b0112279430480a70bb646643158309027626542639022811b1b7436a8f0d0bb502260928af31d9e032436e901f22160224035408b915a469a035c9e500d613ec5964089824a3b3c80f89e5222a21fc1d1862f165a2b143158c15156207dc17587590fd22b9c8dd8b3280d718ac35b89e50dba029c5598b35165e2b1c7048eeb15d101a636e8571276218ac8e5827d1dca42ec1538af32161016e4f283350dba080c04d862b239642ec2d093a7081a2bcc25d909104760a3a02bc6bb0d6641a42fd405584d6430201cc52126fd00ce286841a806350dc293400180023f9a014c123023e03ec26740158a06048a002c71b02ad000600080051cce00547c0813d10323cba00ad289000a399c00080151e5e052c82391d107da40fc7df8f2f02f6460482483f307c6411423180db0ace02ac8a68ed2802b0014733800100d5001603281491e5e458c87b40018162015400a90491fce170c822856708b2032c037803908fe1e743cd87a10e121cdc002892b011200040198029033a401c73390ab20660af4046400580623cbc7f38005016205e40be805a8073170c822842b007240fa018c5c3208a00548248fe70ace11640658031030202ac81f80391afa022201cc0050b86411405a841d08464c448214005802a0014330850d0a4e02c401c80559da6037c25740398e32001401c8179020602c40b78323206201cc95d903d053e005482481ad0576097402a8e671fce060402b8f2e80ab170c822801520921164002865f0cb619840658df100ca015401481cf01a61bbc5a290430856136481f40399fce00e476985c3208a00548248459000a032c2b3808b207a04d47c080ab207e43dc0a28068815710ac6be8c8a8117005482485c3208a0014058808b12560d5481980e521ee03fc09b408b802a41240d285c3208a159c22c87c68073170c82280152092116400280cb01be038473390331fce015401c8135207a0d5414c892b0df21cca01cc0df21ed00561ab80391fce001405880df1da600540be81811f7e3cbc4d58057807e083a00ac015207e170c82280df1da610ac072903319161c3c3d18813209a1b340729033007200147f3865f0cb602c46f8903d06d60d545258bff1f0204bc5154039802a40fc0028fe700ae170c82280cb02f200e47df835701ca037c8198ed3123e)) (q (ReplayFast.packedGroup 6 0x444c33683350d260fd412f811b023a4f9c0bf84a504b638640cb805b01c603ac948425b95f21b8c0678f3723ce25e20bfc6e302fe133a080cac513ea005458f853304b6040456c810704ca09dc26d406380c62cdc14783cd1605018e58b806313ea1bf43d7875d0fce2b62031c4b115ea4bcc004868b100e1e9c3de8b33066a018c58f8859088615041f38b02851f14ec56c828d85ae21f458b427793aa3f8c84342658d4a018c58f418384b60d4c133818324562c3a0c1c26713ea06f41328ae70306005458f426593ea09dc3bb853d04ca17c458b427793ea1e9c4bf8b1684cb27d40de835b06b20ce458b853d12fe21f410287af05aa099439894111561099e59389f515b2097674a8b1684b727d459b8ac5021e093a129c10f2709093e56c8009253d040656c89f5158a2c5c37189090eb61eb44bf8b0f0a0a040426b887b04bd091e30086e4848b19944d9424385c64b8211dcb291929089e4408cd28347187497340afa31604ea041c331261202bc0b4831526ae0ca2040c4070c3a056c83d82c10eca068c3ac87530eb61fa488891490e5e426c28b9213030e191c25084a30486091404180810c22119c3744217a7d2308c3ad86432a5108560f48638840b21f4322947683f7358413585f081971d5406a40618f6e035202dcaf911f20a349f14015802a123480a40158a9e1b6c00a904f03f618cc83288b516f206c41d24015802a1424030401580c60c1c00a901500c200c41f98d42802b018400a8061202a153c36d805b0cb2193c292883f08d206344f38415221a4fda02dc05b0a9e2ea2031c063040a153c36d9015042a032c36a4215a02a124c2a7820500c62fac9ff8feb202a081415691e6841f33240978c4e8197124c5f54063840a153c03186db018e02d4062901508d21224637846f0196243a102c54f00c61b6c1078205042a149410b8469202908660048dcc842f081445a8219042d081645a854f232a083c0b1820506923d9a10cc5471195085e2a786db00c6083c10a852506661054011816f0162153444389ca842b19642568ba30da5083e199854f0db620fc29480dd0956427c90f42058db64f8c637909083fb155c23a922883af141c6d681d709da141c0fe8d950a5a50620fec507187e141c0eb81bf038a07f495582051a1a3a1c670852d0d4a0b6488f8107143e3652102c1bf153107f60eb81c5037e141c54c885f0a5a1a9428387ff220e07f40f4830913d20ee410292df01e222dc2e383f71a86041c3b284db189d081635d83350b92254c45b41fd8a5a1a943ff910728c207f419a8c5683fb14b435287ff220e51846418c4f280a287a0ebc5030a0e37020e7c8cf1b0507269dd8d9a838f1fa483741ad81a204620d5c1e9020e21a20d2c47708f10686030922115f2155493382b4833f0cd436e834701e626fc2ea8ce915f205840da91150b59067636e897883030ee47578503009600a20bec48d08a2453410a417ba2aa0dc2077c67f01dd05de5398a19147e498c53b4175845238020b3ced11dae089c705415f8b2a172209ac345124904c62638ab5153a07dc569412b8882408a086c53d07c9040e9608f4481ff09241db40fba2c650dc26a40f1a2c64712076d47f077e064c45b40eb8ce2436480f855309164cd2074c111021e2f02065d349048e196420840c1807a26d205bcbcf04262b1202ec009187602dc5ef805d181e0304613849b0cca03a494680cb144a056c9dc868d100e1ef4900860b21722f3a074c05d181e0304613852f0d4a036a05bcc3b00ba02dca718c2f0012303c0608c270d22201c3d3929501d203ac0658fa881d702dc0608c2700ba303ca7180090d22201c29786a52a2503a602e80b729c6002434888070f7a00bc60780c1184e14bc24d947b210102de01780c1016e19bc19686e3236251ec946805d181e309c297849b0d4a199440b91112101030661d86a30182525c004805d181e300429d80dba5e64302060c0b70c4e19bc06d802f018246d206dc0b7005e27945ef8bcf05ba19e40178bdf18761a8c00480b70cde0174607866511d6232c5a6837d04822bbc617854f239a221c61c87450b1e30744878499080a4e7a02ec05d1802036c61785370c7207a400480e9101a30d2074c05d01d218e451280db185e23ac07581fd158a1cf41dc84e7187249ac403880f0e561f540788c2724ae03b4a8d8107067a2fc2078c05d01d62b1406d84e7187249ac40386750012300461785370cca1a9460e891512e210843eb40ed8c5219c486c40eb80ba03a431c8c71077203ac3528c27298617da075c05d167e002460080db185e14dc3a08c1c81d30024017833501d230d402e8c0101b630bc29b86dd13323ffc30c850101e62e92074c067183a2fc402e8c0101b630bc29b84f5128e201c40787d5038a394c2b98c270a8212949208bdf0d4e0812072c009254d036e87080db184e140c03040db80ba300429886a525e6525c67b405d816e189c02e800921c24bcc34588050ebe307406089e51e962fc45ef91af179d017602e90e101c9017606d8c3b0c4e19c402e859d06f90396979800901ca4d9434540e585be309c06d8141020e0efc3138a250ce217f4591807f0312061c0de815b17e2414c5ef40db828230ec5128c1d185e140408380090ce2199447586770d16201c407872b021a1f545a68c2b0e7a) (q (ReplayFast.packedGroup 6 0x14ec0f98621073e15da115c9a7029608aa09ad18b02690a766508dc31ad230940f98115143a16d20ecc1d9053a18146c6429d83b21b8434e86831b1902a60f980a8848b30bc63c8d7f1c7a35ea11cd1311635076660e81d9205a181c030cb97190201846c441b783e631cc68b867d05ae084c0db421599d220aa0ecd02d0c0e17d460e8c811b1219f416b82130e2e07cc69181b78c4249ec3ed87e50ebe1d0c3ae82ff047204fc9f741a1990213dc649419f8cb24c520bec39f29160a6a0b6cc35206e326a072c009048a30ea054c1ef172501fe067817c8077506c0b6807f12221604054819f0d4600ec004821501c9067e30e84f91a3d039612286ed218102a648885810db601fc351803b09da0024343826703d20604a54923f048a09da03fc16d1222039401d84ed0012261c0db80a90d4a099c1dc925103d2133c32e84a90db6160461d818100fe48fc122417d833e06820b6c4f902da30ec4c389110b0203940db86a5007600243068d2082db186c351803b01b7002406d40e581ca1a1c0aac01525810396276926d077213ec00a8f74815313e46c3403b82da005427d80a902da160401d8531015213b400480e504ce49440f4810702aa2734178875d10221a3433b8c5882ab13e45fb40e5807614c469e403b82da02a42c0817d00124bcc05481b701ca1a3440387dd0dce00ec1cc866509da20140aa858d0fda13e46098d1b130a1e3c5a882db084a0e6a0dbc4f91ae905f6054800902fa13e46b9417da5e61a34403875509da099c0f49251020e0bc427c8c1281532c14298852f1a2e02a40b684ed13a6189c1da934f02f902a64c68009015212d497992a6815306dc2c680a90d5a00240ec8d510cee1a3407290a7100e0e640f487ed11b107660048b8b0f1e0172054c0a903b213b414e82c905be29bc53985310552232216fc2c90a7e14cc68d82a91ae50b265368788853b076427684f1053a14cc6ad853329820aa46d1429d94d653041548a8e83b300540b6c2c910860b24276826b24da0e64252925d118e19c493783a907720a740ec863902da34c43ba867301c90b2613584ed00121404164925d24da041c6178399130e0ee47198f74859309ac28084ed001213e46b88531142a005c1d992752566041c61780f31722334c3c782d91eea242c9a78b1c85871d9466942bd8bfa112213fc48d04fe1a0418485ef02760b0c05382bc858709fc340860884ff12342f783cd04fe029c304862306120af67d28ffb027a3d1a13fc3cd014e182413f422b9386277c118822b1e3d00b6722802d1fb50ae6303869e80d701ac7ad42b385ae206c48142a9877e0504952804b00510a9e004868c853f162c06a81f30bf224a214ec4a50ec620a2014c02909ad0a360f9803684cf4a9408c425d8c4214dc84e424f968a00da0e8c5091d6d03ae32b9380806f2b6401b825d13e9018e075803780c600da03fd3b50c524a745cc85c880c701fc17c403795b22b1401b810700c601fc39a84db0d462cca099cad9166e020e0318037020e2b145938e8b03a101fe01b8107158a018c593807f15ce2b6404687590ea61d743f4875f102242f459b91fd15ee2ccc04183390e2e279488a8ab127662cb2041d18f162d01fe031807f07462cda03fcac5006e041c127403780c60a34338807f04ce00dc04191a70dc22cdc03382a71659020e01b807f04ce0cc4146867100c604cc59b86e10d020d1c041917102c20652099c03715b22b1415991f300b100de58b8063164e0a3403f826715ee0a7c14e8b1f0a5a1a945628ad905ae05e4187866b1112221433f849f0a860aa401b87d70ec204ca14ec4a518a6490414e884e85530a34133807f0c323d2c15486d9166d0aa657b8063164e0714729429f958a018c5938ad900fe099c198828d0cd6135c92b84d509da2c7c24b86a5162e287c2a1861905f20a7c15442a780c601fc133829d163e0a3459380d3162d0a7692a80f284bb2b14031825d164d099e562806304cd03ae57b89f501d62b1203fc2b9166e0a3403f88ff163d01fe0318b27051a0ae459b8ae7053a27d458b854300fe0a9c39a8ac50d4e19ac36c82bd0b222bdc19a8ad92a321a5a15ec61912ee2f4a14ecac500c6276c593407f89da0a9c15c8b37051a114c5f78b2d24ba2c7c031873516062b9c3538ac50cd6238440085610f2e0a744fa833709ae066c1cc807f106610c214ec2a705722cdc146845317de018c39a8ae70d4e2b143358b27102e444414e8b1685730a9c57382b300c61cd43538ac515b2416ca0f8bef03d20462159c0631fdd0a9e14682a71cc62cda154c28d162e018c59392571b362c7a153cad9051a2b1427d8b2d1c3607a4150c00913990a3656c806304d62c3c1468ac4853f1ecc3da87bd0fa6144a0a6c66702990a268eb8288853714ec261429987de32d20bfc0c502fd04063718100852b164c4d4428f98fa13fa13bc05d187d09960d8893682ab186c0aa425b86d23022116c06513f1060e2789066829b186c0a6417f818e08b2099c67f0265040605882c881d7043c0c1406380c61b6c0758b17166e0404587910d0a06155456c917b113d040603180eb166e2b1497980150d1e2c7a075c509103d018e18180eb158a018c2818b0e81d703ac2d5810081d703ac2828b0f00c62b12075c10111162b140318b0f205a038e9108af9112e) (ReplayFast.packedGroup 6 0x1b840248177112e00dc02188ab1032135a021c049112e00dc37083ef07ae04a4455402391de134408f86e10cda1a0407c933108a6441200bcfa91339004e370858712d6124c0e8801304064b3c19994070502407c1b84013813a008c3708049103e005c3a4803700261a4c02688ab06ce0d8410a8042809b1b84051804c802702740e8801300461b842c384930092207c00b8749001a00dc336869d08d6196404f84d10776028c455808706c2016c7eb40a38472282c10f40879ca2021c0b380a31bfe08bc76440a3846a05d204fc6e1002e00341e3825e813b1b842c3805187ea40b2009c6e10b0e124c00990c7002e01441d493f704bd014e114885480a3004c37085870926431c011801f07fe01347d580e327ed0136370801704bd010e37085870926160c40f855504b60142011c6e10b0e005c02183df07a6008c009838f262a097a021c7490dc205dc1b9848b249d00361e686e10cda0134006809f066a469c0a2400d809a45340248053112e003461784f7110600dc370809d014602c40d990df0086431c16780112662273c508821f144202a489b40a380a6013404e914d0092225c0068c2f09ee220c336902d0d020a647178473059e156c508851d025e30ec4df825503963e4204ec04d229a37ba026c053112e097c024881f001a30bc27b8053110600dc370866d009a436c340809d0406028c8d3882b00a2269c094d3311141028e101889702510136026809d86760aa4091404d8dc219b404e91a7009902769378122809b003440f8c2f0092014c44b86811056220c10184f7006e1b8433690b50016223402684cb087614540f08e3f01d6131a029c049103e220c01b809d0062014c051833b040640b4340800b27fe4f641eb83610bbe22aa051c053013a00c4051817a80a702740068c2f03be028c04f8053103e0d749ff40539106012401884f724ee189c7d4805283bf4534370866d066a469c105409d8dc219b404e8335234e077c8a6820b833605160a280190ec5077e4418049001a30bc27b809d0676080c19a80f1006e1b8471f84c701d606869988238813b01240068c2f110600dc04e91630246282c3fa92a5013e04a627b8e3f140e131c0df8f64813b01240068c2f09ee1b8404e914d11a204a42a186812a22286c57f82ce82533d347d9813d200502769c1927502f500361e6800c802f225c2c1400d8dc2220c006809d0405003637093311106068400b800d03be04a440f92d906c2012401b8223231604ec0ec8f27204e40347bd82f501d104a637093311106068400b800d0092076409441df8c4e181c9324129806e012410581ef1ce63d0411982251e9e3cc430381df0251088e50384c71d2a26f2105cfa91e4d07c60ee92d90515076627984f71ac1068600b8e81006e003419d86e10092005c33691a7066a03c40d081d9040604546b084f718b63dea0ecc1ef03e641f20d0c2030cda04a47938f251df6137479481770d020e420bbc477238618144054017801a048c19d866d0dc2005c0a38991028a012401b8107234e04a48b18e3e828f1b843368ea0828b048c09cd14d136904a60f781f3137a24041a08b86802f048c94e8ea118e1003601b80490dc219b4229913524ea1d8c08386590d3a220c2fa8203001a0cd48d380190252005c0d093ef0eb21d4c3f0875f0272051437384f71b6d051627b8dae82730b5c33f821321fd04a60f781f3176100668a691651b56065a00bd1631d25003622987631106196493a916307661b8489a80170ac6027c00683fb00320124505821f09ee080c01b8051134d03ae097822d1c6d006622982031382324c0248019025e3d62057c26b1d2a42146b040a9825e04a40988e931fbe206409e805280c3082c64f89ac80a7080c7828f27025e04c2024c03700921b8499840499b1a07640298eb7009202940f48065225a320410980a91b1101266c68049020e3adc0298c1d00c2316463d862100d707cc2fc90fa80c3307402481071d6e1b8433e821300d6439c030833306e20ce4159406b842607640248a0b043e4e2403580af1cda051471440af935e08b2024c1d91d6e4e240248a751832361408781f305b501260248c1c815317e439f404983b2012475b93890152043c53c40a985b602a40f9828918f6084c7888f31028a3bf2029c6e100a6027630380eb0d39014e0ec80531006080c8fa83330c5604e412f804126d6328a029c05300ca220c04e80611b19027e091803f0ac502765e18c1916862eb460b40539106207c0ec805306ce0f3405782df24ea0ecc9368763002e2e5c505846b0cc229f42fa8245013a06fc0a380a903e2305a04eca0702ed014e0248053013a458c115409d80922414029c223043e475c11092d90512004401080b30272431c6758b9680930764370914d00a60124111821f23ae088496c80110166027c8d6809c80a7181c34e80530cae4e0420186290b8a24fc1c2944a809345340ec8049014b200c8fa813904bd01268a681d90092029416f9275008a158a16fc1d902f7048c12f40a5827204ec00780b111060272024c1d90dc2012409c817b001e0ccc0524049a29a076416f804919c6241216fd14d03b20b7c12f417b827205ec0078ce285bf3eac57540b7816e30e20efc22303be44c47c340e981d228bc08a8a10845708ac72142db9e1e3c9c0a28efa8593))))) (q (q (q (ReplayFast.packedGroup 6 0x19b45ad913d251e449401086630ab601bc03a80731dba031c23d847704c601b44e4405f8746014401e807500de01cc02f8edd16b60c840b091b880db3bc410e8ed480bf21bc028c03d066e2cc419b866d00a209ac36c920f0d79014601e84a50cda1a0436c93d703c6223c9978e2f207500f619b866d00e201d4039809b007a1b64028805f0d7a09ec90788e91f9609ac25c869901723f349aa8fc7020e10a404f892280bf014436c803d013601c403a807300be01b44bb827b10de3f2a036c26b00e201cc052806d12ba24cc5d088d280db01c403a86a500da4802052c07100e6255c4938ba1118901b633387c300da540c460406d8f8a1dbc3e18667268a540c491405f80a21b6404d807100ea017c49a89b1134a236c9ad9345241e1db44bb87c3240225ea02fc051007a026c20586d90d0201c403a807310de17647e5405180da19b401e86d900a2023c04a833723aa4c2402f827b0aae0ca41a680c880a30cdc36c809b0cda01c403a807310de3f2c13d86bc807f24849a288be807b1b640c5809b066e19b435e803d0a0e014201ec27b007a00fc028c26b241d00fe26b925d281500f603a80731fda4174907826b0ad249744af8531134100e6030807100ea01cc01c833727ce00f413d80511f96062c79c8fed007e052c82e403f866e1b7c01f40518cda1b7c7508050807b19b436f8ea100de01cc01e888f265e509c76d80a50a423b849448ea909ca266a052d32f0dbe4dfc9af939480a30054437403d866e1b7c01e803f8a0a029201ec6df0b0601bc03a803d16b60cdc9f382791d9a09d477182590dbe4a1c7778b5b036601bc03a855d02f200fc76a8ec512d6161c06c81130462039c703403f8aba05e403a806f044a0364762403d866e065c19b866d0dbe3a8401e816926fe4d7c2bf80a4807b00549e693f9227900e628482af00a20f3424985090dbe160c791803d01ee062c01c803f07ea0fa40cf869c807300e403a806f1de63b140a78e06807b14242498f230d76066c01e9267001e1b7c2c181b3026e097a028c3cd0a121b7c9f382af0b0602ac0c681b301fa014412f40ab8dbe14242c183310e9202ac0c8803d24ce003c8c0825e81572724038806f00e63acc5ad90a922de3ac476085d70ba23ae41ee8ebe80c301844ee80a98a12000a052c66d27ce3a8490789810a7625a2051c53d00e201bc0888186813b48043dd922280c326ec03089dd013a028c00180750a0e25bc0e488fc8147028c03a88cd039222ca051c07500e248043df87a902b9027604e8988813f49249a2409d91a6000c04e850712e9027629a93230f5e1d749f48906813301c403a9201210625ba043c5390a6e211a030c9bb13ba23a403088670a72483c043809928be23c204cc06110ce01c402d408790ce01bc375406180c21a0433686dd066a1af4907853704d61294532896913ca0e8c0f1808700e201cc04c88f1122607dc9d0409980e201bc0978993125a290c4cb408780e201bc0398f5307923aa2030c061241e14dc29c808701321fcc3b79345013a220c4b4409d912a0e8c44840998dba026444a89e5114a496c4534099a952220c4b1925b12cd021e4238883105d018633686dd216a219c038940728be224402dd21b04a5013e4a480151295013679e8f93027e39da024c2c3185d010e12687c10651008e3158098803b45fc149401b803a006c0114041804e0a5c49d4023804e4b7c08f40198d5e447c3ae82d905e22ba40f78b6a80272e2478b8105296500366ec86bc80071b84998902d0c0e000c00c8c0f186a006461c80490032004c00181d9001a40b42fa858b017a300200cc049006e00340098003205a17d413580410046162c0218499264600643d286a915122fd2021c003006e003481685f5008206dc011c0031ace207c0248037001a004c001902d0bea008c349826b02da44fc2a0951119b1010601b800d000640b42fa829c804730bc6b08a5d0932008c6d78d3303e604540be402394ba09ac33d8019191a4c8c16b812f0426301200cc26b286a51bc3f140038dc24cc400180230082133c26b811d066a4b7c27086e104724c64009824b0006008c02084cf09ae047419a92df09c21b8411c93192786129c32c804901e200dc00c806104ea510c455404180821b840d0802280831b84998881f205a0fbc34980030046012419a80f1002600dc37083d711564f0c1b085bb1c7e010416288768083131c4e084f701d5000e01183350dc2000c02084cf0b8216fc9d3869c8083000c01186e10cb21a742de93c28007008c370866d23ea080c967800327860a1c14086e10046133c32c8335278619849368371123e12ec6424003903e4b3c230820300460cd4370866d009e081c0ed902d0d26000c143819a80471b8401180430082114c401802909a20fbca2240438046010c02685bf0149013601180430dc251142688a0b10061fd42e094068087008c229880309ad008e01180370092207c370866d205a1a049ff93752a222c1c1b085df008622ac1f7881f00464ffc1b080490dc21a045838037205a4dd42ef866d2a22010c45584d7007e00a2021c1a50bba02aa011c81f0dc2008c1b09509222a4cc478640238026008c25294af0dc2196434e804d264e453c0218a0b09ad01360098023094a1b8432c869d21b6129c2548897009a450c86f825e809b) (ReplayFast.packedGroup 6 0x309c6d48be9014a141c89a902d1b4e001c2fa8b1f199e09743348d2d0746210a052cda90c362fa46ce8d5b2132309a003cc2705b2162c2cf866b163e001c9578d770ea63bfc33d86f1092e3f52051c61f05b22132050c0a1005d02761a386dd29520272050c0a3065a019c6d180a1184e1b744f28959123a2a046ce91d31ab5028e61380a500ce32246d189e500122a040558d9d014601b2055d1d3139a4a7c0d58d5a814b019c6d18119014735dc6678c2703d245643ae88112129028608c81e9184e0a84644406d8db619bc03681190cbe195c2ca91bf25ba52aa04fc0b3016a2e3a04ec32d27c609c448c8a04813304549b340879b3e048a041c50b020501c633586850d023734339864f0cb6196401b8ca91b2a084c16b8071060a022c89881dd25b2475c0568839043e4cfc10480c3018e1b54010802525e233846e7889b026e0dcc17d8fd320ae163c7cb90630ec2138c18940718d0232a43428dcd006e084c339807106723e9c1594071866601c203fc6dd058a0b1c31a80c90ab21b5203ac557149e1b52039cc9b1b6636245d884f50b36507a038c6810ee101be0dd82f080db32cc08c406388da332a030c3470daa06d40ce4043aa1e52c4930400f82e605c4007804280bf06fc6f3826080b709ac4704011866a1b8c32c86611e6e106402d80112056094495b887080b712a419a807f099237bc0ca80a105a60672027c66b291900fe35d8447123e066c07b939a807300e43cc8039007e4bcc153403f929e00fc01c8067138900fe40387550e5600e4474891b007e22a49018082807f00e4038806f28c2240c0f481070232041470d88672446260201cc061129e00fc01c88a8807f00fc0308062807f00fc0f788e8807f0afc02f806f00e609a40de874b0ef645ca01cc9dd007201d402786d9007e016c036885710b620d4428852d2106483c3e2876f268a4ca4420406d807e013c030806f00da021c4d086eb120d021e030894f007e27744dd853300e201d490481c10e521cbc888877d06fe145a036c07100ea01bc46988bf185e23340e0849f0549016e01f804f00720184038807500de016c46988bf106a30bc462849b03820a9202dc05b007e013c030806d12ea35844a280990f764822036c07100de488c036872d120e441c3f3406d80e201d4037809c80b719ac01f826b009e00e4038807510ae216c42586a524021efc3e19107014a207201fc04f007200fc036805b010e215c297884a810f14cc29e897480db234c299883480b7277401f850525c6150436c804f0cda00e402d806d22465302036c8410a6624ca02dc9dd007201c403a9345013e1db408387c3230e125c28d810f10ad00fe4ee86d9009e19b401c807100ea483c02d8505244e4b8c2a0803f0f8a145c42b88d31266043c04f403fa41e277436c866d244e00e4030807100de1cc43b7803f010e4d140368834810f01c4037884100db06f40c2405b80e201d402d872d0e52441c888806d009e00e442b88d312ea045c481890680b700e402d886680db480428c849f12dd016e0518980809f016c02789dd0072018400a86d9106a22e445f8c2f065e48240e080870e5e23143be921d00d9016e02789dd00720184038806f015602c436c805b017224841978087128a488c08b925e817302ac02d8539241e277436c80b1009e19b490481c10e5a1cc439791070fb21df448187e706b2041c19c93ff0a823e7c276925d244e249a02dc9dd0db2005405880ab009e01c40378cd3065e02e43ad872f2446358402d94c726b2061a05cc05b120502c600a890d13ba1b6434080ab009e19b40308539241e489c496892124121cac27b81c28157013c4ee80391082005436c832f10b602ac043d133298e021c90740ab80c200e4422801510b6277436c868109fa212a027c04f00bd029641d946110a207a43d4849909de47dc99c85890b4e0e647ca885c809f013c00a8c2f013e016e00a810f185d013e027807100e648243949149268a0c6419c805a80db482439887d927fe150446684ef1f3d016e4ee92090e621f649ff8541119a13dc7cf404f8a1a00e40308071009e211402d88be80bf219c01cc03913b900f628185748073018401c803c80a304546b0403d80a200f40794051807a01c403986810db2014402f806d16323f3c7db888f00e201cc25c8fcd0ace26ea036c05f007a01c4039806d014a3edc03980711f8a01c403982cb1f820d544a740a580e201cc02f803d00a201b444786cd12ca06e419c8de50d321b64336855b014a0e5421f843d0d7a064426a826b11522744474874f257224f2052c07300e23f4482a8fbd240e272423885d71f9101b636c86811631017e0288e2f27fe44e40d8835080a31b64340803d0cda01d4039805100be01b40c7818b03621af4907826b1b5618c44618f8f1e7204f47f6406d807a1b64340807100ea01cc036405f807a1b64340807100ea01cc02f806d96323f2a02fd11527fe00f4028807500e6063c0c581b30e2a3ce47f68631027a3e3a028c6d90d0201d4037807316323b7201ec07500de01cc01e805100be01b40528edd16b64ffc89c8c850042095a052c69900da014401e866d014a223c340871727fe099447140a580da017c02893d126e901b602f8051007a01c4037807300da06cc0dc8b5b1d664f4488a406d80a2017c01e93eb0d02)) (q (ReplayFast.packedGroup 6 0x18497c809501360cd432780b100b101561a593628043003c43c800b03f2008402a8349068e0bcc15a91950122529a02ac68726c6003a010c6dd0696462c2ea400f8012003c0058067004200ec05c842f0012537c03d402180760084a85800b000e1a9403394df07f233da010c6dd0076002434383330d22201c3aa80210c72531c02a805d02663ea4a804055801201fa010c03b0012003c0f4806700a9003e005832d068e024c0078c4303d626fc0d98080801f024c1a3832d001626fc0fc80dd001e05c47f2802104a209fc8ee40dd81260d1c19686dd140502e62c0807e81271b7419683470012002c01d80930d0a07ac0399171033a06cc033832904e218e4a63807e81270cb400580b900761b7419694c70012002c0038687012619cc033868b100e1e9c6b38a0d10e502e6049865b256e18e4138819c81271b7424885e280ff2a3c02e810d1acd015634888070eaa015402e407b94822c0203ac38916ed01ce8328c43068e07ac72a810119a101265f1841a8017012400581ed002a019ca6f8073007618e40f48d310cca447403f8807243203f45ec40738092005403381ed00ea537c03983330ab2155c36e862b298e017496b93a71d36424488e88070eaa01540f491a90526024c80f807a80e7012400a806700e501568ac941f1891002e19a86a100ea15642ab868700164244216400b866a1a1c36e93470d0e012403a803b03da002419a86a12a1607e400583990ab2155c00a8067112e0c24a048f8900aa17a41a4826b1df21334416407f8af6507c092407583da02e4089806700920054084807502b243bc03f889d01b901fe13580090c7207a44e68c99146e172c63685af0c6d01d608481ed0172044c02480672812002400a810f0cb219cc342803b0d16201c03a86391a6207a4093921480eb1d9c36e889d19b21bdc19c807500fe1752087c10903da02e408980670092005436e86d327b20ce40878135113a04a209ad4090012005424e81fd04d600ec896872482530ce403381ed0092407c755810705823362087c0090c7234c408781e9024f2734092c5af1931044e36e88cb113a044a084c0b900ce07b402486dd11ba042446581138ca6193c09285270da64f6480f82c708ca0a449b8410980ce01240f69409002a30bc5fe85370c8200243a08c16817307b402480672812005433286dd024202e419a80dd02b204245bd862d27864e9c13586d30d5e0ce43b7810f03ea2f22087d4090cca1abc3b7800921961bdc624410983da012405c8109024a0cd409080090dba043c30c942f16b24e9c94f874d020e1e12087c0b903da019c02494090012005436e810f2786044a087c0b90212149421d800a821307b402480672812002400a86dd216e186409340dd8dba149c06e85290cb212ac23a86d3082a44ec80f40b9809202e40f680670092502400480152a16049c29381590a4a1014087862f0212310c63e803b0d16485440389f1079e0e9c3b387ed06362afc308410f80ce012400a81ed2812002436e86d521ae537c01d83390e4a1a2c4f8919d074d042600a804900ce00240f694092a16049c36e810f0211049e252811384d60a8a087c1ed0696149c09380492a16019c00a81ed2812002402ad4df0eae0152084d04f0da618d432c807481cb15640b5943280e701740398b2c81bf00ec06f868701ca549413b8779007631f434588070eaa043c0848a450c3e27ea087cc3b0c3e27da084c2d9021250e430f89f2821300ec2d28a0113fe2e7450440e5807609ac9f940df8d4e1a8c5cf91ab0b31028e343952504ee028c850861f1529028e3439525198609da046c68704ee507c65c40838cca18ec33986770cf24ee40728c4501462d52024c0830dba19bc04690b50012012434381550b7a005428580b38d0e41d2046c049002a1a1c28580491f520024024868702aa048c6ee924b011a020c0f4801504d64fcc9d58b3e811b0124091808303d20054135866f0d0e1b74465862702aa46d40048c8716d2023479d80b301be4eac5a081831685037e00480df18762fb40e540df80124eaa059c26b185e35846698fa311010236004826b1ce61514511408382320ed433781190dba189c024868702aa00542e4865d0cae165c2c98125011a02cc369889722f2046431385c90cae1b742c9859713ca048c34382b7021203a404140b391960d8c1af8c2917d6093c06f85a2811b005428540498cde005436e84a52496043c004811904ce06b41df89e5123a386c8b4862710da13b432b8597065a041c42483f108a21a44a789505012e201c05990ef0eaa087443b854100920d8c2b78b45011a278a087c10f0772495a087c4a502262bcc19a8687021e002436e914b06122a1c5164113a986492c8ed410fa986492c36e85bd0b7e4f0c8ed9256820719ec5be40fd8eaa1a9c8ac8d2a81d72cd40458ca6817b02f455c40e781861e92071c1bf02b61ad206cc6a5239d030e33f812f0ebe1ec488c930109d102f65b18bbc8097012c18e40b9840618e205ac6271a8102060b89353001d00e601c8080816315f47388287252102b61cf81f30c420b24324864b0b664f4c14d40aba3ae07c2052c1b5122d02862828002800f02846d680070a12000c13640078db21a046138d9d000e368c75b84531ab609ac6bb84fd227e33ec6679171080204d2003cd9d0db2) (q (ReplayFast.packedGroup 6 0x1ea01ac00f008e012c9a78009171249bc342850309da00c41d9925701ee103c87585410616491c7af8deb006a073c02f910f141e2a44a318a268097003425283b324ae231c2f9811b11464022023c00d001e4d3c0048b8924de1a141cb83b324ae041c25288c7008e17cc08d8af32252009c3ba900903c21e0c16a82f70c5e18cca0a908b075a024435d844b080a012c1768b4f186e2f845f28bd11876307c2c6900f01120ce43b88bf2809700243ac87530fd21d7c02587ab14c61852025c0091b26329c88c83390ee20732023c0091642003c9a78b8924de0ecc92b81070a06512420280350106011c3b280872585011e6278a4909b500d6006800f269e00245c4926f0a0613b401883b324ae18ac86c830b248e3d7c01681cf012e43bc2a0805f147500b6315934f0766344c038803507e228b4722823510063f6a007d26f001e0fc401680b50c1100b61d99257012e43bc006800f0766495c937850307e20fdc040843f0c1213b425288c7005a09f445b819101a2247435f804a805b00340048dcd061215042cf8045023e282c10f8001047603ac351804711ea16dc03f825921b2491c0168ff480ff52cc02f8a98808f003432b86bf01a246c41428c70801f12941d99257001e453403f83fd08e2011a03fc4a50766495c21c8047812e14aa007d26f00620ecc184800f0c4e02d4046807f00e2475c0008a2d008e39fa007c3090062029c7d2800911ca37340078289011632a2049c00d0d7a23dc2228871123d02361d992a507e222f2043c75917062a5c0e38b70810730ec61b8be529924932040d11b0c1101fe1d983db0de900d61d98ff1096210746898ec307e60f6c01a8e451fe60e8410880cc80f719ac5d58b8316e6283c3eb94ff0fa20cf2038cd13089e0fcc21a406d91ae263a01ed22d0079019e19893e080c345f41398b4480ab003489140478ba60862006c6b90ce2003409c866d0612011c02a400d8ce2048c35c86b10cda1adc0308309001901863388fa8808f374c6f486b90d6219c435b8047029206bc00680f5010d01566f480551ba5011e0238dde80ab1ae435886b70292050c006914b1bbd011e6e981431bd1010e2c78102802b0054003402f8d0200243428dcd00c2011c01780152a1e306c02a86db0ce6193c021827700ce3a84315922703ce46cc955811700da0db46528c4f0c364b0a036cc9d1b1603bc6d240678d021a1401780150012306c03082771b9a011ca87806680871a0413b802f00121a0478b80150e761a146e68061008e543c60d8055185a19cc6e78dc9195236546d68d4714660b5c2038e4b008605343fd83430ba2120a033cdc9195236543f88bb880c300bc00a86810d0a3734a878dcf0b1e1a04017801504ee1a146e68c1b19522a243a980611772480c59b40618d0209dc36d94a900e10156340803b801235ba017c03b0013002401740478b16163c6e3403b8d0209dc3408d6f008e1a043428dcd007609ac61686730cb600dc6548d9505ae126402a830f1b9e1a8c2c787eb0ff61fe432687ef0ec21eb43ae9117097e480c19c938717724324192860f020a08f46d681a31a8d01563408d95227e3382023c0470d023722023c0470d022cdc34086851b9a01542fc8061093238f46b640618d02365202ac0bb0d520a7a023c681195100ee34092c0802f048c001869b002e00da008c1d70a15003e101812a8013003c9258008801711d40244009801e004401d8cb3001e164c005801113ca00ec02381ed001201b406f40478c4e06b443483bf057900ee007801113ca31c401d9143028100ee8a0800f0022189c02a866f001624bc10083c3008e2c8a008c1ed0242019c007811900aa19bc005806100760cd48d994890022433c03d403b8076003c91f800b03da3334004811903d21b7403f8083242901fe19f941f0e4501860f6800f02320154337800b125e018419a8a0480c348fc979806080cf002c0f68ccd00ce123c91f80da80cf002c007811903da31c496d81e900fe0f14033407f8016003c08c81ed001231c419a80550cde1a1c1848f89190a01fc4cc85bd203a065418e84c9007602ca03fc00b001e04640f68c7100aa19bc497838311a901ee33789991e9217042dc84d501f22352033d23f199a00240338691100e01743aa866505d60b5c523406784d6538c4708aa080ab015403d4061999a019a02ac00f00c2046402a86850cde002c19a91b3013a52243a292f724ce0b4c8ca86cb27c501ee0078061023201540c080610ce6002c34383092026333491f806780120dea030c6dd00aa003c9178e9d0c4e279432b868700c2019c2e48f0306121bca033c3b5001d018636e834906961b2c4134055801600ec00486730d16201c3d38657001e01540308cf7011a533c03381e9020e06b45ea40558076002432b800f001609ac02a81ad020e07a49d594e513ca38e2033c8070f4e00ec32b800f0c32023491f81e913ca386c2e48399014501860058be880ab1964007800b0dba09ac43484d5077e17049e1848e801f003c01d800900ce002c3438691100a1ec46d987011b46366c6c440218da611ec368400f801e0cd400586870dba21e4010805500c246542a99091033a4c4c1b840618d0e003c0108055019e21e400586dd0af2018404f807b0da605fc3a6407b801e21e401080cf0af21a1c02a800b0dba) (ReplayFast.packedGroup 6 0x11636d8013001202c430d858d0cce01e401ec0b51621008674b8013001202c42c6861b06620ca4192891902b2058403c86610cb601141de80210d660402010c6d30da200842a0862f047e214c066803d0bc9011619883250cb60ca403c815900260024058858d008a1acc31586d30da2150431780a6808b0cc402383250cb61984194807902c2040c00980c7060a468c8d282d1008a33d41708d42818f031c15685e50dad04a6297803a820b127c06940a7847e02e2009c013014d03be94b803a802702c40948105066218a402380b504ee004c198804701dd04a608280b8814f09dc058810500260cc403c8fff014e046408e86c50d861afc74b8329064e08f4124866105aa197c064811f011e1014a13884f033225cc7ca810701f207a4177858f0f99029e03c8331000e0204041807d0cba0e4c05340ef880e1a8c8578126814f18a402089b921121722003c079000d01ae0358069014e03e400480a101da04a2035c00901de00dc07c80a100d609da094c58b025104ae01786d0825302245a582768093028430c80490166027493e80d2814304a40508fa88253041c19a81951bde02a4944914d096d0496239812480af0dd400d80e10506015a050c0a1020e04a46f791b71d2200a48a340a181420c22094c0a101b9049e051908301a501fe03f84d0816b14b429880b4824b143420b41218a1a44f2003c529000d047e2958006823b156400341198aae001a08bc521000d01e60b4800680e712ac003401d80f20072027c073009d044e74e821482070cc408141118d4a287a087c1110016043a088c0b90a7e02ca087c03b0a7a02ca086ce13045e3c7a085c67f10490426315804682070b941e84101865e090a07fc4ed0b2103f69958006801300246e440198012006207dc0090bd503e60048dcc81eb002451940ef8012294a076c009215903ae0048c5e81cb002497840e38012268a06fc009255503760048fa681b7002445740d980122762069c0091b2903460048caa819f002468640cd80123462062c00918cd02ee0048d24817300246a340b5801234e2059c009153102c60048dce815700245c640a38012370204fc009192902760048ce0812f0024660409580123c5a049c00911ce4bf46e440138012004a046c009195102260048bb8810f189c1d7815e8107149c00340819702001a03fc4a5000d01ee92b800680c705940b48486803b05840b2809b066e18ac1de801d01fd016687780068053492c01480a925f500a616282c710f20cd40148283032e016457c80632441016616382c5066a00a4141819700f6001c0ac828101520ac4276850300b237246b78dcf2676351a03dc87902c610447b3851f232901d6088897f09e651a2038c66b102d01a6315802880cf267411b8233228a384a006c00d00e90186006839c80bf0034432405d801a27f2027c00d212501360068362809700348d34049801a414a023c00d2365011600688f2806b00347504031801a069a016c00d131500a600690c2804f00348da4025801a0782011c00d2619007e00690d88037003435e400b8016141c00183008023253426d8130801f19fc87f400b801200440058023001e001c6708a991b82038c6ca401180221acc085401192aa250c02285030ac6002e2c083b30016135432e801101a2135c07680fb06120fdc9a7810503d20a3c1d884ed0046003c00389e50596013462f85a900ba034c1134011801246241d9800b09ae003c008801b066e42b200dc19b013642b2005c01b004a0ecc07d800f25660024005862713ca2c8c18282cb229a317ca59882d1bea00a2005c00f0046006c01283b323124acc00490ad0052133c32c801f0016062c048899f020e03ec0038027005a0c2402b402da15a4624352830b1b9200b47aa8fa11f163e745d78be50a1e013a016c20f039e14b406c92c30f6a2f446cd8c1e804f003c00d802507664acc4cc80688017003421f8049219a002c4cc80c7018a48da00fc00d0cb20094011800f07662c8c359801f06ca433400586ce803f1aec35980230125006e1d9800f004e006c76f8d1307820fc4567918900122e24014401b823a003c30c86bb0c4e462400d80290781006e00f801a804f003c03b83c1004e186431391890053002400840278136008c08e811b00ee009c73083c10046003c4cc800900260c2c008866b17ca37ca011c00f0046160401483b31cfa20dc01640298046160401480230766160473e8edf001e00c41e0811d0236344c1f88acf01e600d403383b6806b074c103857080630ecc73e8025005b2c8c014c09b01e5008e2c080090046003c1d980fb0bfa01c40c9934f0c4e0aa40a08b23008a025c14b90eb0616491c6f38f5f03ae52cc19790dd0156453403088e4804716042fe86670b3e003c1d98b890022133c93a80290cc212a45058023008a1544458400f801a0ecc463926f24ae129401884ed0a06041c007934f072e00243428b89008e012c50580350cbe0a5c8728961008a00b4038807b0616491c02f8f5f183e04bc5e8407ba4de140c46389bf01ca318c621908b06c901c661b8c9d1b6a362c74a8a90806b0ecc92b800f008e012c5058397269e231c01a8027008a01c4016c00d001e011c025926f0012140c01883b324ae18ac86c830b248e00b2038c069256e310c128405f8616491c05f8deb03ee)))) (q (q (ReplayFast.packedGroup 6 0x2f3c61a812f0c52003401cc007015230bc00c81231f5213ac51240358032303c61d8007183a000c27680a9073e126430e86a3003209ac930402d800e00b40198c3b066a1b84054833b0096307461a8bdf169a09040788bcf025e1a0458c82030ac23dba019c147000d00b660e8019181e289400380a9005a30ba018c019181d00be00388a1016e0002016c1bf00ea2f3a014c1bf02ad009e0288c2e804b01941bc8067046a3c82011c00700061a6c35d801a8043001c001869b02f20064091801d0d2a0174a1b8021004608d4096402382f2006409181bf1e1d00860bc8019024606fc708401d83fe014c086401b800e0134016945f280e0064091801b003a008466981bf1e262b7456f80751591008600e81130032048c01b899d0042008c1bc82370466384a011d1d7040631c40ea83ab113100864ce81dd1e86385c79f8f35046a0c447908f0b18e21c4c0b7401b8036007600c8fa88037001c00c826b000613b400d801d142e284c50c82dd0932039c977401d8032048c16b89030ea61d7c00e8a6113d6003c106899c803b001c481875b0f5a006409180030d2a13b425f8497093227b44ce8023188600c200dca2f142228a451a8341146100660038507000500560038221004619749d74013800e1b84012821a8017001c33f812f05ae1b843dc876124fe0bf2002c11501320012004c03703e63362003c0090016001a004c27701a600ec004826b210a0232004c0150252005435280070db612342c28553002600d40498009237e007401940098cd6002407682050ffe02ac49c809680271b6c003848d0b0a150400a86a50cd6038c00980690092006400386db004e013c313806a8027048c07186db000e12342c2854113ae004c01d8007002a1a945a48405237e03b499e40138db6001c24685850a82005406d80550212037c91d809701a206f478c855d083a44fc9918b490f4a1ebc202845522221c7c398875d237e3a340a881570012035ca2d847f0f3a1c8438492990fee0622003c0130aba006c135800704ee0b6401d887d01a5006e069827700360374003801b021e0254961401b8172004c29b801b066a001c04a82770cd64b0c470810700420ee414680088043044403d401b8026157400386a7012a02e413b80fb0cd60b6475a87ff102e07a43d4801b0076034c96084bd267200241cc86030162010c07c401b8036004c2ae8277000e03ec04a86a705b2447c083866b019e01fc010854101fd008600d80130aba09dc00380fb012a1a9c187866b102e452402c815901ca1bda00dc0130aba09dc00380fb012a1a9c3358817222202e409384070161004e06980b90146005429882770cd6001c353809521a2004c0448277000e300c01b401381461b6c00d8021016252a4004858d019e005424f800704ee0b643358013011900860518015017214c40038277012a0374961401b8172028c00a853104ee036400380a1005202cc01c80b080271a9c085400d866a006a003c007013a02e4743802f012a00840068013066202c400a803704ee14c4351866b147a07bc40e910705d6428c3e1864b05aa528a010c02f0596022413b8037016619ac0f7826f004251946f6402f857606740754007813a02c4020800704ee043c3518095005d010600380dc807b0cd43c2402f89b60232015c77f0351008604282cb01d6375c137401da282021a009c00701e500360448007803a0d1c1a680070c56026c01a86c1002601e4190831f077a003447d91df00661132009d3fd000f00741a7834d0662001c362802f25be25dc009819720563ebc13d803d02360cac239847700820ea445d40138056001c2a08013001202c42c6861b0d4609dc333815900f202d401080bb00e2101c985402f803a0d1c0158007069e0d3419c801301620cc401780790232065c01ec0771a1d00ae00e80070d960d3c1a6834700260024058861b04ee0cc400a8553024a00ac43180c9011e3aac0cb831f00be011427685790616109c01e40458d8a301a015c01d069a0d3c00386c51c0a2bea003c02b000e140c971403d818a033429782168057007400386db0662218c1a7834d1ece1612003c01d068e0ce40588013066200ac01780790106001c040807300fa40ac020402f801202e4067826b01461a8c333861b103a1eb407780f500760e2c2b28ebc8057004c00480b10b1a186c13b866701fa034c010c0b50d46127c01084070ffe00ac8fb8543013d0086062867f1ec1007674383310042007413a8047047a09cc01780b104ee004c0048331008a01e40cb402f801600d49fe806319e9007601793b101360074198832703320b94005929c805f0084124823d1d2e02c413b801300120cc401e802f00f20c9c33082d50cb6020c08f86d10232047420286b30192481404787ef0526066488382e8805f08f4004802f0daa1b6c022402f801200bc11e80450db6155457d4045816a163430d86a30cce1ffc9268407008900be2c6861b0d46199c017812b01b61b5c36d8541016a1ffc8598044807b008411e8013001202c42c6861b0d4609dc31786130fde00f40ac8079008a04140f24045818a293405d403d807a004c00480b10c361634010823d0c5e184c3f7910704ee0cc419382d5003609ec9fa403d80260024058861b0b1a008411e862f0cce0cc436d86c3008a0c9c330803d0105) (ReplayFast.packedGroup 5 0x7a400b8fff000e00640088fa9003602a4135802d001a253200bc00704060a0493b4015800e02a4008802d00322a2c6c080af1925004e00380190012005c008c0070152001c19a802d00321b841358013245e012c019950b002200d44708cbe8023001c00986e1009633740198335245e542c016801904d604540084013800e00e400c8037005a1b8400987af0eba00546398115015a1d9464d8c4d295203ca00ac007006e00b400987af0eba480c00c86e1002a00eca548b8a80774fa40164015806e00b400982d70072005408a82c9001e362200ac037005a004c3d7875d003203546b34013803209ac01c803d007600fc6b380150026010401682d7005a00dc0f98019265a35aa020c007003235440978d67066a1b841cc841f085603c40308007005a00dc0f9800900061a6c7bb8ea5229a509c1fe4015800e00641358039007a00ec01f8d671aa204bc016803703e6260c00180090d361a541f98495205e0f6c09d80411efa389c11782371eda3dc40da80148083001c00c8040802700641358039007a00ec01f8d671ac23544097802d006e07cc19a8043000e00dc00180090d361a547bc88d1112e50dc0098cf88087001c00c803b00830cd43708060807f00b401e82d7006e045497782c91b1100f6016801918e604549778c808077001c37094a9003209ac01680f3007a00ec5c5811525de2e5a01ec02d003232fc08a92ef198d00ee01b802d03de00e4312801900b500e600c826b005a345c08a803925de348a01cc02d18ca006468b8115271d00d6016801900d9006e00386ab0c8a190c01692e50005003600386190006002434d86e1001a48fc93b8cb10035003e00387af0eba00b4177871f0f4a1d7c00184ed025e054c0074031800e00b400184ed05ae030a00fc1bf0009002e01b802d28f201bc0f98c9a8013001c370869f0d02002400c800307ee2c1c39c4009800e002419a86e100ae237a004d013000e4a240ac86e1066a0dbc1ba8339005a000c34f82b907ee002400380030d3e0fac370833506de0dd415592df036202940ac82cd01921a6400f800700621b8419a836f06720dd401680190506066c213810705823104656800b195d002616380e10406066c08382c1001202fa018c0070dc20cd41b7837505560064001803301523b640258863006206c48459197059a00f4048927701ee00fc090844b022e1f7a018c007066a1b841b78375055600cca9e402d805a300400386e10d022c1c0168035183a00c424c8c3b003202a4135800309da2d345e7812f00720cd40798bdf16320b7412080c31eba1e949778149018238aa01ac007006a30743708681160e)) (q (ReplayFast.packedGroup 4 0x1e92000c003003e0002002c019003a004c1358005005e006400e801304d613b400a8017004213f40e180cb1acd001600e801318e60094276802f038a4b542f880050f5e08c4015402598d22f0c00a801709f9008e64693bd1af5006600c801c800f030c0034003800602f2010c2b9000d007e4508006803b207c003401b8d3e001a00cc509000d005e36c8006802b1a0400340138a0e001a008c00319d9003e3028006801b000c62a400b800633ca004c3030007001c016800905ae002c00c80a904d6004401b800309da3ea400b9491098a003c53c4009800e002c01b800900061a5401684ed0dc200340f481f303de004c00b8c9b16ba524414a874f068e40044f04013802228e2006c00700220064074800b015209ac016800309da4dec00b400b800e000c0058065002213b400c8017002a3ea4006849924f21e943d7871f005200440188a38801b001c00c80a904d60044016800309da007c53c400b87320034005801900223ea40038009002202a401186e106e2001c00480190022048c01b80030d364514012837900ce385a005c0070012004400c803722c24b6412380171f520054010800b14f10036009800d002f001c05480191ac200440168a6b18e63a546a8400d800e002400880a900460064091803700061a6c3708fa9003a) (q (ReplayFast.packedGroup 1 0x4c0138c2f1ac209ac27681fb03e600840114001806e006400e801304d600140058011001a000400e84ed0005001e00f808a80070b5c24c9323000e) (ReplayFast.packedGroup 0 0x90002003c00d40018032000401b80031b1a001c63c4003803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33034 : (runProg 6 (evenMask 217) (s33034,get4 s33034 0) p33034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R Z7481 u80 80),(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4928 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1869 100),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2694,Z6718,Z2694,Z2694⟩⟩,⟨⟨Z262,(R Z4168 u84 84),Z7852,Z262⟩,⟨Z1115,(R (R Z5033 u56 56) u120 120),Z1115,Z1115⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6843 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4334 u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1366 u28 28),(R (R Z5144 u84 84) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2261 12),(R (R Z5635 u56 56) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3355,Z7042,Z3355,Z3355⟩⟩,⟨⟨Z663,(R (R Z4579 u56 56) u120 120),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5268 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3620,(R Z7217 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R Z7525 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4947 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1927,(R Z5390 u90 90),Z1927,Z1927⟩,⟨(R u62 Z2789 62),Z6746,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,Z4228,Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5060 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3120,Z6897,Z3120,Z3120⟩⟩,⟨⟨(R Z488 u76 76),Z4371,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1487,(R Z5172 u84 84),Z1487,Z1487⟩,⟨Z2336,(R (R Z5721 u107 107) u117 117),Z2336,Z2336⟩,⟨Z3443,Z7084,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),Z5290,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2561,(R Z5824 u117 117),Z2561,Z2561⟩,⟨Z3692,(R Z7253 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R Z7590 u28 28),(R u65 Z64 65)⟩,⟨Z1032,Z4971,Z1032,Z1032⟩,⟨Z1962,(R Z5420 u91 91),Z1962,Z1962⟩,⟨(R u57 Z2942 57),(R Z6780 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4271 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R (R Z5081 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2160,Z5549,Z2160,Z2160⟩,⟨(R u127 Z3244 127),Z6931,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u12 Z550 12),Z4425,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1577 u63 63),(R Z5198 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,Z5745,Z2401,Z2401⟩,⟨Z3512,Z7124,Z3512,Z3512⟩⟩,⟨⟨Z774,(R Z4678 u117 117),Z774,Z774⟩,⟨Z1756,(R (R Z5317 u90 90) u91 91),Z1756,Z1756⟩,⟨Z2605,(R (R Z5850 u56 56) u120 120),Z2605,Z2605⟩,⟨Z3738,Z7332,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R Z7695 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R Z5012 u107 107),Z1086,Z1086⟩,⟨(R u7 Z1993 7),(R Z5459 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6803,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4296 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),(R Z5108 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2200,(R (R Z5584 u56 56) u120 120),Z2200,Z2200⟩,⟨(R u126 Z3303 126),Z6979,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z628,Z4530,Z628,Z628⟩,⟨Z1637,Z5228,Z1637,Z1637⟩,⟨Z2458,(R (R Z5771 u56 56) u120 120),Z2458,Z2458⟩,⟨Z3574,(R Z7193 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R Z4904 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1852 100),(R Z5338 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2651,(R Z6195 u28 28),Z2651,Z2651⟩,⟨Z3780,(R Z7408 u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7494,(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z4932,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,(R Z5375 u90 90),Z1893,Z1893⟩,⟨(R (R Z2714 u84 84) u120 120),Z6727,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R (R (R Z4179 u56 56) u84 84) u120 120),Z269,Z269⟩,⟨Z1123,(R Z5038 u117 117),Z1123,Z1123⟩,⟨Z2058,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2058,Z2058⟩,⟨Z3079,Z6864,Z3079,Z3079⟩⟩,⟨⟨(R u12 Z444 12),(R Z4340 u91 91),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5150 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u100 Z2285 100),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨(R Z678 u30 30),(R Z4591 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5273 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2507,Z2507⟩,⟨Z3641,Z7227,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3915 u91 91),Z7558,(R u1 Z36 1)⟩,⟨Z974,(R Z4952 u91 91),Z974,Z974⟩,⟨Z1935,(R Z5395 u90 90),Z1935,Z1935⟩,⟨(R u126 Z2816 126),Z6751,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4243 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5066 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z6905,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,Z4384,Z493,Z493⟩,⟨(R Z1497 u125 125),(R Z5176 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5726,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3451,Z7092,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R Z4634 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1740 100),(R (R Z5295 u56 56) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2570,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2570,Z2570⟩,⟨Z3710,Z7265,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R Z7594 u28 28),(R u65 Z68 65)⟩,⟨Z1051,Z4977,Z1051,Z1051⟩,⟨(R Z1971 u110 110),(R Z5425 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2946 57),(R Z6786 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4277 u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R Z5088 u84 84) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2166,(R Z5557 u107 107),Z2166,Z2166⟩,⟨(R u127 Z3255 127),Z6946,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4439,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u127 Z1588 127),(R Z5202 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2423,(R Z5753 u107 107),Z2423,Z2423⟩,⟨Z3524,Z7156,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4699 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R (R Z5321 u90 90) u91 91),Z1779,Z1779⟩,⟨Z2611,(R (R Z5860 u56 56) u120 120),Z2611,Z2611⟩,⟨Z3754,Z7336,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4112 u56 56) u120 120),(R Z7742 u28 28),(R Z164 u36 36)⟩,⟨(R Z1097 u30 30),(R Z5017 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),(R (R Z5464 u91 91) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6811,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5113 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2212,Z5606,Z2212,Z2212⟩,⟨Z3319,(R Z6995 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z635,(R (R Z4543 u56 56) u120 120),Z635,Z635⟩,⟨Z1650,(R (R Z5232 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2467,(R (R Z5780 u56 56) u120 120),Z2467,Z2467⟩,⟨Z3593,(R Z7200 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z864,(R Z4910 u84 84),Z864,Z864⟩,⟨(R u100 Z1857 100),(R Z5344 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2660,(R (R Z6310 u28 28) u80 80),Z2660,Z2660⟩,⟨Z3799,(R Z7419 u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7499,(R u65 Z22 65)⟩,⟨Z924,(R (R Z4937 u90 90) u91 91),Z924,Z924⟩,⟨Z1908,(R Z5380 u90 90),Z1908,Z1908⟩,⟨Z2740,(R Z6733 u80 80),Z2740,Z2740⟩⟩,⟨⟨Z288,Z4199,Z288,Z288⟩,⟨Z1127,Z5045,Z1127,Z1127⟩,⟨Z2071,(R (R Z5490 u91 91) u117 117),Z2071,Z2071⟩,⟨(R (R Z3097 u28 28) u64 64),Z6876,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4346 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,(R (R Z5158 u84 84) u107 107),Z1461,Z1461⟩,⟨Z2310,Z5710,Z2310,Z2310⟩,⟨Z3382,(R Z7069 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z695,(R Z4598 u107 107),Z695,Z695⟩,⟨(R u65 Z1701 65),(R Z5278 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3661,Z7234,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R Z7568 u28 28),(R u1 Z40 1)⟩,⟨Z982,(R (R Z4957 u91 91) u107 107),Z982,Z982⟩,⟨Z1949,(R Z5401 u90 90),Z1949,Z1949⟩,⟨(R u127 Z2868 127),Z6755,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4254 u90 90) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z5534,Z2136,Z2136⟩,⟨(R u126 Z3200 126),Z6919,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z509,Z4390,Z509,Z509⟩,⟨(R u126 Z1536 126),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),Z5732,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),Z4651,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R (R Z5300 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2582,(R Z5839 u117 117),Z2582,Z2582⟩,⟨Z3716,Z7285,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z87,(R Z4087 u107 107),Z7627,Z87⟩,⟨(R Z1072 u117 117),(R (R Z4988 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u110 110),(R (R Z5434 u91 91) u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6791 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4282 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5095 u84 84) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2185 u110 110),Z5566,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6957,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4462,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1600 u91 91),(R Z5211 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2431,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2431,Z2431⟩,⟨Z3550,Z7175,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),(R (R Z5325 u90 90) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2620,Z5963,Z2620,Z2620⟩,⟨Z3759,Z7342,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4130 u84 84) u91 91),(R Z7755 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5022 u107 107),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R Z5469 u91 91) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6816,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4315 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5120 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2245,(R Z5618 u107 107),Z2245,Z2245⟩,⟨Z3327,Z7016,Z3327,Z3327⟩⟩,⟨⟨Z647,(R Z4556 u107 107),Z647,Z647⟩,⟨(R Z1656 u80 80),(R (R Z5244 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2476,(R Z5789 u107 107),Z2476,Z2476⟩,⟨Z3609,Z7204,Z3609,Z3609⟩⟩,⟨⟨Z877,(R Z4915 u84 84),Z877,Z877⟩,⟨(R u100 Z1861 100),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2664,(R Z6410 u28 28),Z2664,Z2664⟩,⟨Z3806,(R (R Z7445 u28 28) u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,Z7515,(R u65 Z27 65)⟩,⟨Z942,(R (R Z4943 u90 90) u107 107),Z942,Z942⟩,⟨(R Z1922 u117 117),(R (R Z5385 u90 90) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2772,(R Z6738 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z292,(R Z4220 u107 107),Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5495 u91 91) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3115,Z6884,Z3115,Z3115⟩⟩,⟨⟨Z460,(R (R (R Z4358 u56 56) u91 91) u120 120),Z460,Z460⟩,⟨(R Z1471 u30 30),(R (R Z5163 u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z5715,Z2320,Z2320⟩,⟨Z3390,(R Z7077 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,(R Z5283 u107 107),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z5818,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7249 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u91 91),Z7584,(R u1 Z44 1)⟩,⟨(R Z994 u28 28),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1954,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2938 57),Z6761,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4259 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,Z5544,Z2151,Z2151⟩,⟨(R u126 Z3206 126),Z6925,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4406 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1553,(R (R Z5193 u90 90) u91 91),Z1553,Z1553⟩,⟨(R u62 Z2364 62),Z5736,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3495,Z7112,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4662 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1752 100),(R (R Z5310 u56 56) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2593,(R (R Z5844 u56 56) u120 120),Z2593,Z2593⟩,⟨Z3724,(R Z7303 u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,(R Z7650 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5005,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R (R Z5455 u91 91) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6796 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4288 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R (R Z5574 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6972 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z599,(R Z4518 u107 107),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5216 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),(R Z5764 u117 117),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3568,(R Z7188 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4721 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1848 100),(R Z5334 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2635,(R Z6130 u28 28),Z2635,Z2635⟩,⟨Z3764,(R Z7400 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4156 u84 84) u107 107),(R Z7768 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R (R Z5474 u91 91) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4327 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1362 u28 28),(R Z5138 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u12 Z2252 12),(R Z5628 u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3341,(R Z7038 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z652,Z4566,Z652,Z652⟩,⟨(R u1 Z1663 1),Z5262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z5794 u107 107),Z2485,Z2485⟩,⟨Z3616,Z7210,Z3616,Z3616⟩⟩,⟨⟨Z884,(R Z4922 u91 91),Z884,Z884⟩,⟨(R u100 Z1865 100),(R Z5365 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2670,(R Z6562 u28 28),Z2670,Z2670⟩,⟨Z3833,(R (R Z7450 u28 28) u80 80),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7483 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4929,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1870 100),(R Z5371 u90 90),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 Z2695 100),Z6719,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z265,(R Z4170 u84 84),Z265,Z265⟩,⟨Z1118,Z5034,Z1118,Z1118⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z5479 u91 91) u107 107),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z3046 121),(R Z6844 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4336 u91 91) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u100 Z2279 100),Z5636,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4580 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1678 1),Z5269,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z5800 u107 107),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3632,Z7220,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7529 u28 28),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R Z4948 u90 90) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R Z5391 u90 90),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6748,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z297,Z4230,Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5062 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),(R Z5501 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6901,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4379,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R Z5173 u84 84),Z1490,Z1490⟩,⟨Z2339,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2339,Z2339⟩,⟨Z3445,(R Z7085 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z4626,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),Z5292,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2563,(R (R Z5825 u56 56) u120 120),Z2563,Z2563⟩,⟨Z3696,(R Z7254 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R Z7591 u28 28),(R u65 Z65 65)⟩,⟨Z1038,Z4973,Z1038,Z1038⟩,⟨Z1963,(R Z5421 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2943 57),(R Z6782 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4274 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R (R Z5082 u84 84) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2161,(R Z5552 u107 107),Z2161,Z2161⟩,⟨(R u127 Z3245 127),(R (R Z6936 u28 28) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u12 Z551 12),Z4430,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1581,(R (R Z5199 u90 90) u107 107),Z1581,Z1581⟩,⟨Z2402,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2402,Z2402⟩,⟨Z3515,Z7126,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4682 u56 56) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1757,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1757,Z1757⟩,⟨Z2607,(R (R Z5854 u56 56) u120 120),Z2607,Z2607⟩,⟨Z3739,(R Z7333 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R Z7734 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5013,Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R (R Z5460 u91 91) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6804,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4298 u90 90) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5109 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z5600,Z2204,Z2204⟩,⟨(R u126 Z3306 126),Z6986,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z629,Z4531,Z629,Z629⟩,⟨Z1639,Z5229,Z1639,Z1639⟩,⟨Z2459,Z5772,Z2459,Z2459⟩,⟨Z3579,(R Z7195 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4905 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1853 100),(R Z5341 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2652,Z6219,Z2652,Z2652⟩,⟨Z3782,(R Z7409 u80 80),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7496,(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4933 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1898,(R Z5376 u90 90),Z1898,Z1898⟩,⟨Z2725,Z6729,Z2725,Z2725⟩⟩,⟨⟨Z270,(R (R (R Z4180 u56 56) u84 84) u120 120),Z270,Z270⟩,⟨Z1124,(R (R Z5039 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u100 Z2061 100),(R Z5486 u91 91),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z3092 u64 64),Z6866,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z446,(R Z4342 u91 91),Z446,Z446⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5151 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5648 u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3376,Z7057,Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4592 u107 107),Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R Z5274 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z5805 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7228 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u84 84),Z7559,(R u1 Z37 1)⟩,⟨Z976,(R Z4953 u91 91),Z976,Z976⟩,⟨Z1937,(R Z5397 u90 90),Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z6752,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4244 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5067 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5519,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3182 62),Z6906,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4386 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1498 u125 125),(R (R Z5179 u84 84) u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5728 u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3452,Z7093,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4640 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),Z5296,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2573,(R Z5833 u117 117),Z2573,Z2573⟩,⟨Z3712,Z7273,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R Z7595 u28 28),(R u65 Z69 65)⟩,⟨Z1054,(R Z4982 u107 107),Z1054,Z1054⟩,⟨(R Z1972 u110 110),(R (R Z5427 u91 91) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2947 57),(R Z6788 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R (R Z4278 u90 90) u107 107),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5091 u84 84) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2171,Z5560,Z2171,Z2171⟩,⟨(R u127 Z3256 127),(R Z6949 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z559 12),Z4443,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u127 Z1589 127),(R (R Z5204 u90 90) u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2425 u63 63),(R Z5755 u107 107),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3531,Z7165,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4700 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u36 36),(R (R Z5322 u90 90) u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2612,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2612,Z2612⟩,⟨Z3756,Z7337,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4114,(R Z7743 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5018 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2010 71),(R Z5466 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6813,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5116 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2213,(R Z5608 u107 107),Z2213,Z2213⟩,⟨Z3321,(R Z6996 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z641,(R (R Z4544 u56 56) u120 120),Z641,Z641⟩,⟨(R Z1653 u80 80),Z5233,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2469,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2469,Z2469⟩,⟨Z3594,(R Z7201 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z869,(R Z4911 u84 84),Z869,Z869⟩,⟨(R u100 Z1858 100),(R Z5345 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2661,(R (R Z6311 u28 28) u80 80),Z2661,Z2661⟩,⟨Z3801,(R Z7421 u80 80),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7502 u28 28),(R u65 Z23 65)⟩,⟨Z926,(R Z4938 u90 90),Z926,Z926⟩,⟨Z1919,(R (R Z5382 u90 90) u107 107),Z1919,Z1919⟩,⟨Z2741,Z6734,Z2741,Z2741⟩⟩,⟨⟨Z289,Z4210,Z289,Z289⟩,⟨Z1128,(R (R Z5048 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u100 Z2074 100),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3106,Z6878,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z455 12),(R Z4347 u91 91),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1464,(R (R Z5159 u84 84) u107 107),Z1464,Z1464⟩,⟨Z2316,Z5711,Z2316,Z2316⟩,⟨Z3384,(R Z7071 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4599 u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5279 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z7238 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4058 u90 90),(R Z7578 u28 28),(R u1 Z41 1)⟩,⟨Z983,(R Z4958 u91 91),Z983,Z983⟩,⟨Z1950,(R (R Z5404 u90 90) u117 117),Z1950,Z1950⟩,⟨(R u127 Z2869 127),Z6757,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4255 u90 90) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5071 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2141,(R (R Z5539 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u126 Z3201 126),Z6920,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z512,Z4391,Z512,Z512⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),Z5733,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,Z7105,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1749 100),Z5301,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2585,(R (R Z5840 u56 56) u120 120),Z2585,Z2585⟩,⟨Z3718,Z7287,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R Z4088 u107 107),Z7630,Z88⟩,⟨(R Z1073 u117 117),Z5002,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,(R Z5435 u91 91),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6793,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4283 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5096 u84 84) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2186,(R (R Z5569 u56 56) u120 120),Z2186,Z2186⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z6961 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4464,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1606,(R Z5212 u91 91),Z1606,Z1606⟩,⟨(R u127 Z2435 127),(R Z5759 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3563,Z7176,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1845 100),(R (R Z5331 u90 90) u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2623,(R Z5990 u28 28),Z2623,Z2623⟩,⟨Z3760,(R Z7353 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4138 u84 84),(R Z7761 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5023 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R Z4316 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1353,(R Z5121 u84 84),Z1353,Z1353⟩,⟨(R u12 Z2246 12),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3333,Z7023,Z3333,Z3333⟩⟩,⟨⟨Z649,Z4558,Z649,Z649⟩,⟨(R Z1657 u80 80),Z5245,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2477 u64 64),(R Z5790 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R Z7205 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z879,(R (R Z4917 u84 84) u117 117),Z879,Z879⟩,⟨(R u100 Z1862 100),(R Z5350 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2665,(R Z6453 u28 28),Z2665,Z2665⟩,⟨Z3809,(R (R Z7446 u28 28) u80 80),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,Z7518,(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4944 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1923 u117 117),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2777 62),Z6739,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,Z4222,Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3117,Z6887,Z3117,Z3117⟩⟩,⟨⟨Z473,(R (R (R Z4359 u56 56) u91 91) u120 120),Z473,Z473⟩,⟨(R Z1472 u30 30),(R Z5165 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R Z5717 u107 107),Z2321,Z2321⟩,⟨Z3433,(R Z7078 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1718,Z5285,Z1718,Z1718⟩,⟨(R u121 Z2548 121),(R Z5819 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7250 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u91 91),Z7586,(R u1 Z45 1)⟩,⟨(R Z996 u28 28),(R Z4964 u91 91),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1956,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z6762,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4260 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5077 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2154,Z5545,Z2154,Z2154⟩,⟨(R u126 Z3208 126),Z6926,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4410 u56 56) u120 120),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1554,(R Z5194 u90 90),Z1554,Z1554⟩,⟨(R u62 Z2365 62),(R Z5739 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3498,Z7114,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4663 u56 56) u120 120),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u100 Z1753 100),(R (R Z5313 u90 90) u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2598,Z5845,Z2598,Z2598⟩,⟨Z3733,(R Z7310 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4095,Z7672,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5006,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5456 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6799,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4291 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R (R Z5100 u84 84) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2195,Z5575,Z2195,Z2195⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6975,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z609,Z4522,Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5218 u91 91) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R (R Z5765 u56 56) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3569,(R Z7189 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4722 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1849 100),(R Z5335 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2638,(R Z6131 u28 28),Z2638,Z2638⟩,⟨Z3775,(R (R Z7401 u28 28) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4158 u84 84),Z7830,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5027 u107 107),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R (R Z5475 u91 91) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6835,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4330 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5140 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R (R Z5629 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3351,Z7039,Z3351,Z3351⟩⟩,⟨⟨Z653,Z4567,Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z5264 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z5796 u107 107),Z2488,Z2488⟩,⟨Z3617,Z7211,Z3617,Z3617⟩⟩,⟨⟨Z887,Z4923,Z887,Z887⟩,⟨(R u100 Z1866 100),(R Z5366 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2675,(R Z6563 u28 28),Z2675,Z2675⟩,⟨Z3835,(R (R Z7451 u28 28) u80 80),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7490,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z4930,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R (R Z5373 u90 90) u107 107),Z1871,Z1871⟩,⟨(R u100 Z2700 100),Z6720,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z267,(R (R (R Z4177 u56 56) u84 84) u120 120),Z267,Z267⟩,⟨Z1119,Z5036,Z1119,Z1119⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5481 u91 91),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6846 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4338 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5146 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2280,(R (R Z5640 u56 56) u120 120),Z2280,Z2280⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩,⟨⟨(R Z676 u30 30),(R Z4589 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1689 65),Z5270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z5802 u107 107),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3633,Z7223,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7530 u28 28),(R u65 Z33 65)⟩,⟨Z971,(R (R (R Z4949 u56 56) u90 90) u120 120),Z971,Z971⟩,⟨Z1929,(R (R Z5393 u90 90) u117 117),Z1929,Z1929⟩,⟨(R u62 Z2792 62),(R Z6749 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,Z4231,Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5063 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6903,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4382,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),(R (R Z5174 u84 84) u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5723 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3446,Z7088,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z4627,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1736 u36 36),Z5293,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2564,Z5826,Z2564,Z2564⟩,⟨Z3707,(R Z7255 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨Z1041,(R Z4975 u117 117),Z1041,Z1041⟩,⟨Z1966,(R (R Z5422 u91 91) u107 107),Z1966,Z1966⟩,⟨(R u57 Z2944 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4275 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1210,Z1210⟩,⟨Z2162,(R Z5553 u107 107),Z2162,Z2162⟩,⟨(R u127 Z3247 127),(R Z6940 u80 80),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u12 Z553 12),Z4431,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1582,(R Z5200 u90 90),Z1582,Z1582⟩,⟨Z2406,(R Z5748 u117 117),Z2406,Z2406⟩,⟨Z3517,(R Z7133 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4683 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1758,(R (R Z5319 u90 90) u91 91),Z1758,Z1758⟩,⟨Z2608,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2608,Z2608⟩,⟨Z3741,Z7334,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,(R Z4106 u117 117),(R Z7737 u28 28),Z141⟩,⟨Z1089,Z5014,Z1089,Z1089⟩,⟨(R u7 Z1996 7),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6807,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4300 u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R Z5111 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5601,Z2207,Z2207⟩,⟨Z3317,Z6988,Z3317,Z3317⟩⟩,⟨⟨Z631,(R Z4538 u117 117),Z631,Z631⟩,⟨Z1641,Z5230,Z1641,Z1641⟩,⟨Z2461,(R Z5775 u117 117),Z2461,Z2461⟩,⟨Z3589,(R Z7198 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4906 u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1855 100),(R Z5342 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2656,Z6245,Z2656,Z2656⟩,⟨Z3783,(R Z7412 u80 80),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,Z7497,(R u65 Z20 65)⟩,⟨Z917,(R (R Z4934 u56 56) u120 120),Z917,Z917⟩,⟨Z1899,(R (R Z5378 u90 90) u117 117),Z1899,Z1899⟩,⟨Z2735,Z6731,Z2735,Z2735⟩⟩,⟨⟨Z271,(R Z4182 u84 84),Z271,Z271⟩,⟨Z1125,(R Z5043 u117 117),Z1125,Z1125⟩,⟨(R u100 Z2067 100),(R Z5488 u91 91),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6867,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R Z4343 u91 91),Z450,Z450⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5153 u84 84) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R (R Z5650 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩,⟨⟨Z684,(R Z4594 u107 107),Z684,Z684⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7231,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,Z7561,(R u1 Z38 1)⟩,⟨Z977,(R Z4955 u91 91),Z977,Z977⟩,⟨Z1945,(R (R Z5399 u90 90) u117 117),Z1945,Z1945⟩,⟨(R (R Z2821 u117 117) u120 120),Z6753,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4246,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5068 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5532,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z6910,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4387 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 Z1530 126),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),(R (R Z5729 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),Z4642,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5298,Z1743,Z1743⟩,⟨Z2576,(R (R Z5835 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3713,Z7274,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R Z7596 u28 28),(R u65 Z70 65)⟩,⟨Z1060,Z4985,Z1060,Z1060⟩,⟨(R Z1974 u110 110),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2948 57),(R Z6789 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4279 u90 90) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5092 u84 84) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2177,(R Z5562 u117 117),Z2177,Z2177⟩,⟨(R u127 Z3257 127),Z6953,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z561 12),Z4450,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u127 Z1594 127),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2429,(R Z5756 u107 107),Z2429,Z2429⟩,⟨Z3546,Z7167,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z821 1),Z4702,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1788 u36 36),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,(R (R Z5866 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3757,Z7338,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4126 u84 84) u90 90),(R Z7753 u28 28),Z194⟩,⟨(R Z1101 u30 30),Z5019,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R Z5467 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6814,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5117 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2242,(R (R Z5614 u56 56) u120 120),Z2242,Z2242⟩,⟨Z3323,(R Z6999 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z644,(R Z4554 u107 107),Z644,Z644⟩,⟨Z1654,Z5241,Z1654,Z1654⟩,⟨Z2472,(R Z5784 u117 117),Z2472,Z2472⟩,⟨Z3595,Z7202,Z3595,Z3595⟩⟩,⟨⟨Z873,(R (R Z4912 u84 84) u107 107),Z873,Z873⟩,⟨(R u100 Z1859 100),(R Z5346 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2662,Z6359,Z2662,Z2662⟩,⟨Z3803,(R Z7428 u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7508,(R u65 Z25 65)⟩,⟨Z935,(R Z4941 u90 90),Z935,Z935⟩,⟨(R Z1920 u117 117),(R (R Z5383 u90 90) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2743,Z6735,Z2743,Z2743⟩⟩,⟨⟨Z290,Z4211,Z290,Z290⟩,⟨(R u7 Z1132 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R Z5492 u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3107,Z6881,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z456 12),(R Z4350 u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1469 u30 30),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,(R Z5713 u117 117),Z2318,Z2318⟩,⟨Z3386,(R (R Z7072 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4602 u107 107),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5281 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z7244,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4059 u90 90),Z7581,(R u1 Z42 1)⟩,⟨Z986,(R Z4959 u91 91),Z986,Z986⟩,⟨Z1951,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1951,Z1951⟩,⟨(R (R Z2874 u117 117) u120 120),Z6759,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4256 u90 90) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2147,(R Z5542 u107 107),Z2147,Z2147⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4399,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 Z1542 126),(R (R Z5188 u84 84) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2360 62),(R Z5734 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4658 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2586,Z5841,Z2586,Z2586⟩,⟨Z3719,Z7288,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4090,Z7639,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5003 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6794,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4284 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5097 u84 84) u91 91),Z1235,Z1235⟩,⟨(R Z2187 u110 110),Z5570,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6965,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4514,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1614,(R (R Z5213 u91 91) u107 107),Z1614,Z1614⟩,⟨(R u127 Z2437 127),Z5761,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3564,(R Z7178 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R Z4714 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1846 100),(R Z5332 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,Z6047,Z2629,Z2629⟩,⟨Z3762,(R Z7359 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4150 u84 84),(R Z7764 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5024 u107 107),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R Z5471 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6825,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4318 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5123 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2248,(R Z5623 u107 107),Z2248,Z2248⟩,⟨Z3337,Z7026,Z3337,Z3337⟩⟩,⟨⟨Z650,Z4559,Z650,Z650⟩,⟨(R Z1658 u80 80),Z5258,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2479 u64 64),(R (R Z5792 u107 107) u117 117),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3614,Z7208,Z3614,Z3614⟩⟩,⟨⟨Z881,(R (R (R Z4918 u56 56) u84 84) u120 120),Z881,Z881⟩,⟨(R u100 Z1863 100),(R Z5363 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2666,(R Z6493 u28 28),Z2666,Z2666⟩,⟨Z3823,(R (R Z7448 u28 28) u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,Z7520,(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4945 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z6741,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,Z4224,Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R Z5058 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z5497 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3118,Z6889,Z3118,Z3118⟩⟩,⟨⟨Z484,(R (R (R Z4360 u56 56) u91 91) u120 120),Z484,Z484⟩,⟨Z1476,(R (R Z5168 u84 84) u117 117),Z1476,Z1476⟩,⟨Z2332,(R Z5718 u107 107),Z2332,Z2332⟩,⟨Z3437,(R Z7080 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z705,(R (R (R Z4612 u56 56) u107 107) u120 120),Z705,Z705⟩,⟨Z1720,(R Z5288 u117 117),Z1720,Z1720⟩,⟨(R Z2556 u117 117),(R (R Z5820 u56 56) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R Z7251 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4064 u91 91),(R Z7588 u28 28),(R u65 Z62 65)⟩,⟨Z1023,Z4968,Z1023,Z1023⟩,⟨Z1957,(R (R Z5413 u90 90) u117 117),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6775,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4262 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1184,Z1184⟩,⟨Z2157,(R Z5547 u117 117),Z2157,Z2157⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6928,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4411 u56 56) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1558,(R Z5195 u90 90),Z1558,Z1558⟩,⟨(R u62 Z2367 62),(R (R Z5740 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,(R Z7118 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z770 12),Z4665,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1754 100),(R (R Z5314 u90 90) u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2599,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2599,Z2599⟩,⟨Z3735,Z7320,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,Z7674,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5008 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5457 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6801,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4292 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5105 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R (R (R Z5581 u56 56) u117 117) u120 120),Z2196,Z2196⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6976,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z620,Z4523,Z620,Z620⟩,⟨Z1633,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1633,Z1633⟩,⟨Z2454,Z5766,Z2454,Z2454⟩,⟨Z3570,(R Z7190 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4723 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1850 100),(R (R Z5336 u90 90) u117 117),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2645,Z6155,Z2645,Z2645⟩,⟨Z3776,(R Z7406 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),Z7831,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5029,Z1113,Z1113⟩,⟨Z2030,(R (R Z5476 u91 91) u107 107),Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6837,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4331 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5141 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2255 12),Z5630,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3352,Z7040,Z3352,Z3352⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R u1 Z1668 1),(R (R Z5265 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2497,(R Z5797 u107 107),Z2497,Z2497⟩,⟨Z3618,Z7213,Z3618,Z3618⟩⟩,⟨⟨Z897,Z4926,Z897,Z897⟩,⟨(R u100 Z1867 100),(R Z5367 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2681,Z6714,Z2681,Z2681⟩,⟨Z3837,(R Z7470 u80 80),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4931,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R Z5374 u90 90),Z1879,Z1879⟩,⟨(R u100 Z2706 100),Z6725,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z268,(R (R (R Z4178 u56 56) u84 84) u120 120),Z268,Z268⟩,⟨Z1121,Z5037,Z1121,Z1121⟩,⟨(R u100 Z2057 100),(R (R Z5484 u91 91) u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4339 u91 91),Z440,Z440⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5148 u84 84) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u100 Z2282 100),(R (R Z5644 u56 56) u120 120),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3372,Z7051,Z3372,Z3372⟩⟩,⟨⟨(R Z677 u30 30),(R Z4590 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),Z5271,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z5803 u107 107) u117 117),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3635,Z7225,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3911 u90 90),Z7535,(R u65 Z34 65)⟩,⟨Z973,(R Z4950 u90 90),Z973,Z973⟩,⟨Z1931,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6750,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4239 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5065 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R (R Z5504 u91 91) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6904,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4383,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5725,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3449,Z7091,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),Z4630,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1739 100),(R Z5294 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2567,(R (R Z5829 u56 56) u120 120),Z2567,Z2567⟩,⟨Z3708,Z7261,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R Z7593 u28 28),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z4976 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1969,(R Z5424 u91 91),Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z6784 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4276 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R Z5086 u84 84) u90 90),Z1222,Z1222⟩,⟨Z2164,(R (R (R Z5556 u56 56) u107 107) u120 120),Z2164,Z2164⟩,⟨(R u127 Z3254 127),(R Z6942 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4434 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u127 Z1583 127),(R Z5201 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2408,(R (R Z5750 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3521,(R Z7135 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z782,(R (R Z4698 u56 56) u120 120),Z782,Z782⟩,⟨Z1763,(R (R Z5320 u90 90) u91 91),Z1763,Z1763⟩,⟨Z2610,(R Z5858 u117 117),Z2610,Z2610⟩,⟨Z3750,Z7335,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4111 u56 56) u120 120),(R Z7739 u28 28),(R u12 Z155 12)⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨(R u7 Z1997 7),(R Z5462 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2210,(R (R Z5605 u56 56) u120 120),Z2210,Z2210⟩,⟨Z3318,(R Z6993 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z632,(R Z4539 u117 117),Z632,Z632⟩,⟨Z1643,(R Z5231 u117 117),Z1643,Z1643⟩,⟨Z2463,(R (R Z5776 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3591,(R Z7199 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z859,(R Z4908 u84 84),Z859,Z859⟩,⟨(R u100 Z1856 100),(R (R Z5343 u90 90) u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2657,(R (R Z6309 u28 28) u80 80),Z2657,Z2657⟩,⟨Z3789,(R (R Z7413 u28 28) u80 80),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7498,(R u65 Z21 65)⟩,⟨Z921,Z4935,Z921,Z921⟩,⟨Z1902,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1902,Z1902⟩,⟨Z2738,Z6732,Z2738,Z2738⟩⟩,⟨⟨Z287,(R Z4194 u91 91),Z287,Z287⟩,⟨Z1126,(R (R Z5044 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u100 Z2069 100),(R Z5489 u91 91),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6874,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4344 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1447,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨Z2304,Z5709,Z2304,Z2304⟩,⟨Z3380,(R Z7068 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z686,(R Z4596 u107 107),Z686,Z686⟩,⟨(R u65 Z1700 65),(R Z5277 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R Z5809 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7232,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,Z7564,(R u1 Z39 1)⟩,⟨Z980,(R Z4956 u91 91),Z980,Z980⟩,⟨Z1948,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1948,Z1948⟩,⟨Z2825,(R Z6754 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),(R Z5533 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6915,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4388 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1535 126),(R Z5181 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),Z5730,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R Z7097 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),Z4650,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z5299 u117 117),Z1744,Z1744⟩,⟨Z2581,Z5838,Z2581,Z2581⟩,⟨Z3715,Z7283,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u107 107),Z7625,(R u65 Z71 65)⟩,⟨Z1070,Z4986,Z1070,Z1070⟩,⟨(R Z1975 u110 110),(R Z5429 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2949 121),(R Z6790 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4280 u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5093 u84 84) u91 91) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2183 u110 110),(R (R Z5563 u56 56) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6955,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4459 u56 56) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u127 Z1595 127),(R Z5206 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2430 127),(R (R Z5757 u107 107) u117 117),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3548,Z7168,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1794 100),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2619,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2619,Z2619⟩,⟨Z3758,Z7340,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4128 u84 84) u90 90),(R Z7754 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5021 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5468 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6815,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R (R Z5118 u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2243,Z5615,Z2243,Z2243⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩,⟨⟨Z646,(R Z4555 u107 107),Z646,Z646⟩,⟨(R Z1655 u80 80),(R Z5243 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2475 u64 64),(R (R Z5786 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,Z7203,Z3596,Z3596⟩⟩,⟨⟨Z875,(R Z4914 u84 84),Z875,Z875⟩,⟨(R u100 Z1860 100),(R Z5347 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2663,(R Z6363 u28 28),Z2663,Z2663⟩,⟨Z3805,(R (R Z7434 u28 28) u80 80),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R Z7512 u28 28),(R u65 Z26 65)⟩,⟨Z940,(R Z4942 u90 90),Z940,Z940⟩,⟨(R Z1921 u117 117),(R (R Z5384 u90 90) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2744,Z6737,Z2744,Z2744⟩⟩,⟨⟨Z291,Z4214,Z291,Z291⟩,⟨(R u7 Z1135 7),(R Z5052 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5494 u91 91),Z2083,Z2083⟩,⟨Z3114,Z6882,Z3114,Z3114⟩⟩,⟨⟨Z459,(R (R Z4354 u91 91) u117 117),Z459,Z459⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,(R (R Z5714 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3388,(R Z7073 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4607 u107 107) u117 117),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1706,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z5817,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R Z7248 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4060 u90 90),Z7583,(R u1 Z43 1)⟩,⟨Z989,(R Z4960 u91 91),Z989,Z989⟩,⟨Z1953,(R Z5406 u90 90),Z1953,Z1953⟩,⟨(R u57 Z2933 57),Z6760,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4258 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2149,Z5543,Z2149,Z2149⟩,⟨(R u126 Z3204 126),Z6923,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4402,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2362 62),(R (R Z5735 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,(R Z7108 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R Z4660 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1751 100),(R Z5308 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2590,(R Z5843 u117 117),Z2590,Z2590⟩,⟨Z3722,(R Z7295 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R Z7643 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),Z5004,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5441 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6795,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4286 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u110 110),(R Z5573 u117 117),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6969,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4515,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5215 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2441 127),Z5762,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3566,Z7184,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R Z4716 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1847 100),(R Z5333 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2632,Z6059,Z2632,Z2632⟩,⟨Z3763,(R Z7398 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4154 u84 84) u107 107),(R Z7766 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5025 u107 107) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z5473 u91 91) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z6829 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4325 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1361,Z1361⟩,⟨(R u12 Z2249 12),Z5625,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3339,Z7037,Z3339,Z3339⟩⟩,⟨⟨Z651,Z4562,Z651,Z651⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨(R Z2480 u64 64),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3615,Z7209,Z3615,Z3615⟩⟩,⟨⟨Z882,(R Z4921 u90 90),Z882,Z882⟩,⟨(R u100 Z1864 100),(R (R Z5364 u90 90) u107 107),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2668,(R Z6554 u28 28),Z2668,Z2668⟩,⟨Z3830,(R (R Z7449 u28 28) u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7524 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4946 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1925,(R (R Z5388 u90 90) u107 107),Z1925,Z1925⟩,⟨(R u62 Z2781 62),Z6744,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,Z4226,Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5059 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R Z5499 u91 91) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3119,Z6890,Z3119,Z3119⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4362 u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1485,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1485,Z1485⟩,⟨Z2334,(R Z5719 u107 107),Z2334,Z2334⟩,⟨Z3439,Z7082,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z707 7),(R Z4614 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5289 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2560,Z5821,Z2560,Z2560⟩,⟨Z3691,(R Z7252 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R Z7589 u28 28),(R u65 Z63 65)⟩,⟨Z1030,(R Z4970 u107 107),Z1030,Z1030⟩,⟨Z1960,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z6779 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4263 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R (R Z5080 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2159,(R (R Z5548 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u127 Z3243 127),Z6930,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4412 u56 56) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1559,(R Z5197 u90 90),Z1559,Z1559⟩,⟨(R u62 Z2368 62),(R (R Z5744 u56 56) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3509,Z7119,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z771 12),Z4667,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1755,(R (R Z5316 u90 90) u91 91),Z1755,Z1755⟩,⟨Z2602,(R Z5848 u117 117),Z2602,Z2602⟩,⟨Z3737,(R Z7322 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R Z7693 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5009 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5458 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6802,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4294 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),(R (R Z5106 u84 84) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,(R Z5582 u117 117),Z2198,Z2198⟩,⟨(R u126 Z3302 126),Z6978,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,Z4527,Z621,Z621⟩,⟨Z1634,(R Z5220 u91 91),Z1634,Z1634⟩,⟨Z2456,Z5768,Z2456,Z2456⟩,⟨Z3572,(R (R Z7192 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4724 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1851 100),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2646,(R Z6194 u28 28),Z2646,Z2646⟩,⟨Z3778,(R Z7407 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z247,(R Z4166 u84 84),Z7849,Z247⟩,⟨Z1114,Z5030,Z1114,Z1114⟩,⟨(R Z2052 u36 36),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3034 57),(R Z6841 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5142 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2258 12),Z5632,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3353,Z7041,Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z4576 u117 117),Z657,Z657⟩,⟨(R u1 Z1669 1),Z5266,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2501 u110 110),(R (R Z5798 u107 107) u117 117),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3619,Z7216,Z3619,Z3619⟩⟩,⟨⟨Z909,Z4927,Z909,Z909⟩,⟨(R u100 Z1868 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6717,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3840,(R Z7479 u80 80),Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33034 ok33034)
