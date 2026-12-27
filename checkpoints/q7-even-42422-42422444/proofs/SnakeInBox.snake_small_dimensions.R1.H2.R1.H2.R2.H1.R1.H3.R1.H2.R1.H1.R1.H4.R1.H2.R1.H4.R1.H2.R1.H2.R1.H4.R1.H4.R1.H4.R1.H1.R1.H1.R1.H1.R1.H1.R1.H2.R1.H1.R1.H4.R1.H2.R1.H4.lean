import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s35744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 1044936278552674324) (lf 57349)) (node (lf 15235063971) (lf 900803494129762328) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 9371927876426256826426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032805) (lf 1103473178103300116) (lf 8121032805) (lf 8121032805))) (node (node (lf 900799099506311300) (lf 3441021) (lf 8781415882289246978086) (lf 900799099506311300)) (node (lf 16040452263) (lf 981890282352754716) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 1008916274136907848) (lf 6510223433) (lf 6510223433)) (node (lf 1007715) (lf 1130496976098770982) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 12885590023) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 174826577149982) (lf 981894681473007688) (lf 174826577149982) (lf 174826577149982)) (node (lf 12765696389844702937114) (lf 139646433149012) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056381) (lf 1130531063107223622) (lf 2056381) (lf 2056381))) (node (node (lf 15944730714125) (lf 125353654567012) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1144026463994478644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 1144039658134257764) (lf 15369789635) (lf 15369789635)) (node (lf 3195157) (lf 8191120055436793167880) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3490139) (lf 8781587009179482718228) (lf 1138823)) (node (lf 125355399856260) (lf 1008889885857841176) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551661581) (lf 1035937878343729224) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030211084363) (lf 1130488178931875862) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1207006483456303114) (lf 900803497418096664) (lf 8781559997477323096102) (lf 1207006483456303114)) (node (lf 12416606375) (lf 1026906483659014172) (lf 12416606375) (lf 12416606375)) (node (lf 5839167571) (lf 9150566955237920948296) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1130531060959739942) (lf 2056419) (lf 2056419))) (node (node (lf 83572884127876) (lf 139650862735486) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551866543) (lf 123156845822038) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101304989) (lf 1117019159478976596) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902529086) (lf 1071978764957499486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8117414155484147122316) (lf 8412417942723020161048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278150) (lf 1008926169741606964) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130307766132933) (lf 1130485978969063432) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375389) (lf 8191246156226359771144) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 8560181045397803286550) (lf 1409392645)) (node (lf 860197) (lf 9150566928849641881624) (lf 860197) (lf 860197)) (node (lf 8707854109071898132676) (lf 139650862661716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1130525562327777302) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 1044942878038360132) (lf 1302673)) (node (lf 1107989973884518550) (lf 1116978477548781596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038389123694614) (lf 112155958083660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 138002266783818) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910025) (lf 9328836692) (lf 1677910025) (lf 1677910025)) (node (lf 5570617411) (lf 1117018063457157220) (lf 5570617411) (lf 5570617411)) (node (lf 105785658223678075989245982) (lf 1035953265466703958) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17249018081) (lf 5682272789415183171592) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 1116987275789402136) (lf 14966579351) (lf 14966579351)) (node (lf 7047028805) (lf 1144050653250650164) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1130512367248523272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 7305577262904345001996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3359091) (lf 7674737332057157451802) (lf 1105927)) (node (lf 837765199679471754) (lf 837764099160358940) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 1117018064799334500) (lf 7449862223) (lf 7449862223)) (node (lf 139654017433774) (lf 1103473179177041956) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1187977) (lf 123154362794036) (lf 1071984267011932264) (lf 1187977)) (node (lf 105015911276699) (lf 981886984891613242) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120868889) (lf 9150593979034708475980) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315284664) (lf 1130534361105285182) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738707987) (lf 136347495612427) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042086981) (lf 119859653066804) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 1035947768177016922) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211529) (lf 828752500516749320) (lf 3211529) (lf 3211529))) (node (node (lf 15101075609) (lf 837753099346460696) (lf 15101075609) (lf 15101075609)) (node (lf 128107132035209) (lf 918836584336949306) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266394310) (lf 1103472078054785036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 936849886958714892) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3342673) (lf 7305793440084505690132) (lf 548871)) (node (lf 12013887651) (lf 900803495471939608) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 1026922976736215098) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047258185) (lf 138001058529300) (lf 7047258185) (lf 7047258185))) (node (node (lf 106507) (lf 3359103) (lf 909828290939273254) (lf 106507)) (node (lf 3959857203) (lf 900805693018800156) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 1117002666804412488) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 138001058676774) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 12886007894) (lf 8781560015069509140550) (lf 29139004497941)) (node (lf 1432213954964701214) (lf 981896880496263244) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 122610245066955) (lf 119853881704532) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105533) (lf 1130517869235929162) (lf 2105533) (lf 2105533))) (node (node (lf 10537361557) (lf 1117019160754192486) (lf 10537361557) (lf 10537361557)) (node (lf 1630279) (lf 125351037141044) (lf 1630279) (lf 1630279)) (node (lf 1035953273856082082) (lf 9372063008604333998182) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162391) (lf 936849886690279432) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3244383) (lf 8559982887014198624278) (lf 1204363)) (node (lf 11745419427) (lf 1116976278525345816) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301387) (lf 112163071639628) (lf 121510062301387) (lf 121510062301387)) (node (lf 58830516477995) (lf 1130496975025029142) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293049477) (lf 1008889888475185176) (lf 8781532978078582079530) (lf 95118293049477)) (node (lf 12416508055) (lf 981870486714236956) (lf 12416508055) (lf 12416508055)) (node (lf 14698569875) (lf 1008916274808094792) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1130507971483648042) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 109960491614280) (lf 47830836387863) (lf 47830836387863)) (node (lf 9371810785588751483038) (lf 136350985551958) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690034767) (lf 1144050653250650196) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304358953151) (lf 5460866824533992112136) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6375596059) (lf 94568200962072) (lf 6375596059) (lf 6375596059)) (node (lf 4899528773) (lf 1144034160575987764) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 1130493675550572552) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522845) (lf 8191264170624869285896) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 8560226081394077073430) (lf 4630683653)) (node (lf 1400875) (lf 1008889886529028120) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 126456722931798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960551) (lf 1130493676758532122) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 11543830614) (lf 999907981276201030) (lf 1433739)) (node (lf 136902151184537) (lf 12886310964) (lf 136902151184537) (lf 136902151184537)) (node (lf 5839167513) (lf 1035940071327039564) (lf 5839167513) (lf 5839167513)) (node (lf 7986798679) (lf 134705745166440) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 136348502523988) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161584323) (lf 1144040760733057126) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 126450951569494) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 7231799291609604079624) (lf 3162371) (lf 3162371))) (node (node (lf 15100797085) (lf 918817891967991832) (lf 15100797085) (lf 15100797085)) (node (lf 5436416009) (lf 981890284366020666) (lf 5436416009) (lf 5436416009)) (node (lf 135805726957799) (lf 1130517864806744072) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522869) (lf 8559955859918876213260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3252619) (lf 7453232293481722200100) (lf 581639)) (node (lf 130303739125901) (lf 94568469839900) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 136352327729258) (lf 16040730831) (lf 16040730831)) (node (lf 7449944145) (lf 1130507971080994852) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675923) (lf 136347495333899) (lf 8560181067388035842110) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 1144016571477246010) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120770585) (lf 9371972922318135263308) (lf 8120770585) (lf 8120770585)) (node (lf 1040507) (lf 1130525565414785092) (lf 1040507) (lf 1040507))) (node (node (lf 102815008792731) (lf 1117012563684425818) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681115941660810297348) (lf 918844280247222324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 9372063002007264231514) (lf 15101321425) (lf 15101321425)) (node (lf 3178765) (lf 7453223270889304653832) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880251736216) (lf 900825488791502872) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1044945627757707400) (lf 1008908577555513402) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 1130496974353940492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 828744804740546580) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 7674737328758622568468) (lf 548883)) (node (lf 3557072931) (lf 918817892639277080) (lf 3557072931) (lf 3557072931)) (node (lf 981896882577490058) (lf 1116994970223198266) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835916005) (lf 1130514567077117972) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 3473791) (lf 1071957877524906022) (lf 1155211)) (node (lf 1466515) (lf 8412616103305648078876) (lf 1466515) (lf 1466515)) (node (lf 123709085524113) (lf 1026930672914841672) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056437) (lf 1103490771497566246) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 125357211574372) (lf 8560289158177139441734) (lf 46732801187861)) (node (lf 140200686117051) (lf 112161729626188) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956933029675162) (lf 123152416637012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1941725) (lf 999913474338046032) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 139647037456490) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 139646433132596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 138000118751274) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 7305766411889671651336) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7305658333195195957270) (lf 1597587)) (node (lf 1035923583015338118) (lf 1026904284635775000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1117004870659801164) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288167125515646877738) (lf 1103489670912180246) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7526974222789667537028) (lf 83572212711448) (lf 8560199070791429079082) (lf 7526974222789667537028)) (node (lf 12013854871) (lf 85769021210652) (lf 12013854871) (lf 12013854871)) (node (lf 5839151175) (lf 1026930673317609544) (lf 5839151175) (lf 5839151175)) (node (lf 991349) (lf 1130517867088445482) (lf 991349) (lf 991349))) (node (node (lf 10256777031044749778950) (lf 1026930675532202056) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953559225) (lf 119858311020634) (lf 12953559225) (lf 12953559225)) (node (lf 69825498701855) (lf 119853881704534) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106334) (lf 6051198663690790535176) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302683) (lf 918828892184739864) (lf 1302683) (lf 1302683)) (node (lf 57729796874311) (lf 1035953265466703924) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 1130496974085505032) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326247) (lf 5534689831825006821388) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 828753601236353050) (lf 11074084997)) (node (lf 1342130966965346314) (lf 1026904285038542872) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 5436465223) (lf 1008926176184107098) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 1130507970409906202) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 126455380754443) (lf 999910180299456586) (lf 1695879)) (node (lf 34638576115739) (lf 11543429172) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120885321) (lf 1008918473160179788) (lf 8120885321) (lf 8120885321)) (node (lf 17114783975) (lf 138004682702958) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876937) (lf 119855827861590) (lf 10268876937) (lf 10268876937)) (node (lf 15235342531) (lf 900822184887795764) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621479630) (lf 139646433312854) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227907) (lf 8191029983444245594120) (lf 3227907) (lf 3227907))) (node (node (lf 10537345169) (lf 1026904284635496472) (lf 10537345169) (lf 10537345169)) (node (lf 128106595147973) (lf 900822185827434554) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288167) (lf 1130531058946473992) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 7674521151578461880332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3449251) (lf 999900283352629284) (lf 1630343)) (node (lf 1062944631225090188) (lf 1026906483658752028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 8043699260418551283784) (lf 14966972615) (lf 14966972615)) (node (lf 1657385143260479568) (lf 1130514568150859812) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5570256915) (lf 102263641767994) (lf 8781650082664010203198) (lf 5570256915)) (node (lf 12953559227) (lf 119859653738586) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449786056728) (lf 1144026463994724428) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 2089211) (lf 1130514570432561222) (lf 2089211) (lf 2089211))) (node (node (lf 120409073885339) (lf 1035951068658057312) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571876035) (lf 1008916274136809524) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564942032) (lf 9371981940512506298464) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326221) (lf 7231871349203642138632) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 981890282084319256) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 981886979388653626) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 1130514566540247052) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 8781343814799604269076) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7674755343157132083220) (lf 1138821)) (node (lf 125905692565637) (lf 918817893981454360) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 109964048367688) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 1103509461987557396) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 94568201674776) (lf 7674737338654227218470) (lf 1155085)) (node (lf 1387172460461703188) (lf 9150503880653881835548) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322190992) (lf 1144024264971305032) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056439) (lf 1103496269055787046) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657349) (lf 126456723234918) (lf 8560289160376162697290) (lf 86321931657349)) (node (lf 140200686117023) (lf 123156845822036) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305051) (lf 125351439925332) (lf 15101305051) (lf 15101305051)) (node (lf 2089087) (lf 1071971068376105040) (lf 2089087) (lf 2089087))) (node (node (lf 12684861589) (lf 864776900562878488) (lf 12684861589) (lf 12684861589)) (node (lf 127007486189767) (lf 126450683002932) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304034852) (lf 1130480481410842632) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244315) (lf 8560172030501967134728) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3391845) (lf 1071957876451164182) (lf 872488965)) (node (lf 319497) (lf 1143997876692238360) (lf 319497) (lf 319497)) (node (lf 130306155323589) (lf 125357211287636) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 1130514567211335702) (lf 7315742797) (lf 7315742797))) (node (node (lf 647199) (lf 85770967351324) (lf 891820490707484740) (lf 647199)) (node (lf 1107989974287270054) (lf 9150593952646429409308) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5839052823) (lf 9371981927318366765128) (lf 5839052823) (lf 5839052823)) (node (lf 2040053) (lf 138001461477438) (lf 2040053) (lf 2040053))) (node (node (lf 711652314142883974) (lf 1035940071326973963) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4765294659) (lf 123156845903968) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664186958) (lf 1035951066443415638) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9408965512754617893054) (lf 7305577260705321746440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579287) (lf 1008900884732313624) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 1117019159478976564) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 1130507969201946632) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244331) (lf 6272559594774731063308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 891813891624452122) (lf 13221601413)) (node (lf 102816082649251) (lf 1116976278525526040) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 1117012567241195610) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 1130517866014703642) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581133446) (lf 12886007860) (lf 1044949475108126800) (lf 7600842271574581133446)) (node (lf 11585104749883086422042) (lf 11543593012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120967253) (lf 1117004865827684428) (lf 8120967253) (lf 8120967253)) (node (lf 1693419988264583272) (lf 1103496270666399806) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 828746454143238280) (lf 125353654517846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 1116994970222805044) (lf 1613893) (lf 1613893)) (node (lf 1144037465621381278) (lf 9371954915616207143002) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 7305604282303086018568) (lf 3350935) (lf 3350935))) (node (node (lf 15100780689) (lf 1143997876691959832) (lf 15100780689) (lf 15100780689)) (node (lf 128106595147913) (lf 8486403096093294919738) (lf 128106595147913) (lf 128106595147913)) (node (lf 127008828350631) (lf 1103463281961631756) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277119) (lf 7305658327697637818380) (lf 3277119) (lf 3277119)))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 7674737337554715590692) (lf 110511187370117)) (node (lf 11745452199) (lf 9150422815860589019164) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 918844282260521032) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 1130525563267301412) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 102263910383674) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 12953559197) (lf 136352328155256) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 125351037157460) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915397509228) (lf 999907976779907142) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 8043618172539944263818) (lf 1117015860944044043) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907571875973) (lf 112155958018100) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 1035953265735155812) (lf 7181492323) (lf 7181492323)) (node (lf 3260687) (lf 8560036922513145774088) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 1116998270905679896) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1116994970223034426) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047274569) (lf 1103464382010146836) (lf 7047274569) (lf 7047274569)) (node (lf 3244363) (lf 8781397857995132813332) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 1071957876316946452) (lf 155653)) (node (lf 11476983971) (lf 8043681219631762702360) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 8412724206189379584058) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047258185) (lf 1130494775867523092) (lf 7047258185) (lf 7047258185))) (node (node (lf 900803497552822404) (lf 3473789) (lf 855785095410728998) (lf 900803497552822404)) (node (lf 16040583343) (lf 1035933477881298972) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292552) (lf 1026930672914825288) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1007699) (lf 101166210785318) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 12886007892) (lf 8781587035567761784900) (lf 14161240211)) (node (lf 174830805049402) (lf 1117002670294368328) (lf 174830805049402) (lf 174830805049402)) (node (lf 12765696388194831515674) (lf 1008926169741606996) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105589) (lf 1103512763877933126) (lf 2105589) (lf 2105589))) (node (node (lf 156132597514260) (lf 1117018061242564708) (lf 156132597514260) (lf 156132597514260)) (node (lf 1026930679425286276) (lf 5772050484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369789603) (lf 9372063007504822370404) (lf 15369789603) (lf 15369789603)) (node (lf 3227925) (lf 882806691161735176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3539291) (lf 8560289130689348747284) (lf 1204359)) (node (lf 125355869642884) (lf 1026904284635758616) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124497688531386436) (lf 109964048547912) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 59930564976683) (lf 1103472078725873686) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293082253) (lf 918817895927611416) (lf 936849888971980842) (lf 95118293082253)) (node (lf 12416606359) (lf 1035913683047972892) (lf 12416606359) (lf 12416606359)) (node (lf 6107603027) (lf 9371927884122838220872) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1103512761730449446) (lf 2056403) (lf 2056403))) (node (node (lf 85771907383428) (lf 109956934729735) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200551866527) (lf 125355869110358) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832738461) (lf 1144040757645852756) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 1130534363252768862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 8486204919017992585240) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 1026940568519524404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307766132901) (lf 1103466580228128776) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440925) (lf 8560181037701221892104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 8781541974282720559126) (lf 2483134469)) (node (lf 7046733833) (lf 9371927857734559154200) (lf 7046733833) (lf 7046733833)) (node (lf 8117504253868195217548) (lf 119859653066838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 1103509462121775126) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 102266124582919) (lf 1071964475802632260) (lf 1433745)) (node (lf 12953526425) (lf 1144000075715657756) (lf 12953526425) (lf 12953526425)) (node (lf 6510272597) (lf 981896874993287244) (lf 6510272597) (lf 6510272597)) (node (lf 8121147479) (lf 134704134553680) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893641) (lf 123154362794068) (lf 1677893641) (lf 1677893641)) (node (lf 6644359235) (lf 1144039661221429348) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195727) (lf 125351439925334) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249018049) (lf 6051207670890045292552) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 1144008873553674264) (lf 14966841503) (lf 14966841503)) (node (lf 4899512329) (lf 900825491073204282) (lf 4899512329) (lf 4899512329)) (node (lf 131407277777123) (lf 1103492968507588616) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424565) (lf 7453151215494289850380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3391859) (lf 8560181047596826542106) (lf 73735)) (node (lf 95119232770189) (lf 918828892453175324) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 126456722964582) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 1130494776941264932) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14026940553) (lf 123154631229492) (lf 7674728344649111994430) (lf 14026940553)) (node (lf 105015911211163) (lf 1026922981165400122) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967241) (lf 9371954907919625748556) (lf 8120967241) (lf 8120967241)) (node (lf 1121531563521933496) (lf 1103490773510832196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85231410240267290920763402) (lf 136348770959446) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412128261) (lf 123158187999284) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025212113) (lf 9371981937213971415130) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227913) (lf 7010501413119470108680) (lf 3227913) (lf 3227913))) (node (node (lf 15101075601) (lf 8264979098121896673304) (lf 15101075601) (lf 15101075601)) (node (lf 1044949476249747652) (lf 918836585679126586) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266394278) (lf 1130493675819008012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 1044936278015803404) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 7453367392674450538516) (lf 155659)) (node (lf 15235113123) (lf 9150485864056349065240) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 9150611983537613340730) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032777) (lf 1130507970007253012) (lf 8121032777) (lf 8121032777))) (node (node (lf 221195) (lf 3383707) (lf 936849888703545382) (lf 221195)) (node (lf 3557187619) (lf 900805693153017884) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 1144024264971288648) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 1130507971215212582) (lf 679987) (lf 679987))) (node (node (lf 46731190542357) (lf 12885606411) (lf 8191291226307494019142) (lf 46731190542357)) (node (lf 12953575611) (lf 1008918478260535372) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 1117012562409111636) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007277) (lf 999910175803162698) (lf 2007277) (lf 2007277))) (node (node (lf 10537361549) (lf 1144040757645852683) (lf 10537361549) (lf 10537361549)) (node (lf 56630687899719) (lf 126450682986548) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 1144050653250650218) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 999900281473581064) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3277151) (lf 6125057705276382412822) (lf 1335435)) (node (lf 127005338427555) (lf 1143997876692221976) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323595) (lf 1008918479602712652) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261609034) (lf 134702523662358) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112710479093893) (lf 1026904286984699928) (lf 7674737340853250474026) (lf 112710479093893)) (node (lf 16577405095) (lf 1008892084881113116) (lf 16577405095) (lf 16577405095)) (node (lf 119860928987282) (lf 9150593976835685220424) (lf 119860928987282) (lf 119860928987282)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 1008916276754251848) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575613) (lf 139649520484438) (lf 12953575613) (lf 12953575613)) (node (lf 69825498701915) (lf 1008926169741606998) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358887647) (lf 5534653800828964536328) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112407) (lf 837764098891923480) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 123152416636980) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229092) (lf 1103473177297993736) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227943) (lf 8191291192222633558024) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 8560289131788860375062) (lf 4630814725)) (node (lf 58827831861283) (lf 9150593950447406153752) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898083468) (lf 12885770326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735147) (lf 1130494776270176282) (lf 8523735147) (lf 8523735147))) (node (node (lf 1695883) (lf 11543863382) (lf 1044943977549987910) (lf 1695883)) (node (lf 136352328261784) (lf 109962706092084) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510272585) (lf 112157300260940) (lf 6510272585) (lf 6510272585)) (node (lf 17114800375) (lf 138004280049768) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893321) (lf 136347495596043) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 136350985551978) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 1117019159478976598) (lf 140202833862815) (lf 140202833862815)) (node (lf 3187075) (lf 7305586267904576503816) (lf 3187075) (lf 3187075))) (node (node (lf 12953313433) (lf 83568521281560) (lf 12953313433) (lf 12953313433)) (node (lf 57729796874249) (lf 1035933479894564922) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777095) (lf 1103503963624030216) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 8781316788803793485836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3375481) (lf 8560036937906308562980) (lf 1122439)) (node (lf 103915460010125) (lf 1116987276057837596) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1144050657679884408) (lf 13893198023) (lf 13893198023)) (node (lf 909417) (lf 1103489671851704356) (lf 909417) (lf 909417))) (node (node (lf 1812111379) (lf 136348770959412) (lf 8781541996272953114686) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 109964049088584) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449786155080) (lf 1035940071595622476) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1007723) (lf 1103509465208782916) (lf 1007723) (lf 1007723))) (node (node (lf 120407194837147) (lf 1144034160575987719) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681115943859833552900) (lf 109956800512052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821471) (lf 9150612004428334268512) (lf 17248821471) (lf 17248821471)) (node (lf 3195149) (lf 7674584199774221926408) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880251736208) (lf 918839887301017624) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1044949476249747592) (lf 1026922976333430842) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870067985174806694) (lf 134702523580428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 7674521155976508391444) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 8191246162823429537812) (lf 548899)) (node (lf 55528894275619) (lf 8043699234030272217112) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982089117834) (lf 1144016568390074426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108608659657) (lf 1130517865612050452) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269899) (lf 3506559) (lf 7305793449980110340134) (lf 1269899)) (node (lf 12550824099) (lf 9150485866255372320796) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 1035937872303800392) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 1130512369261789222) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 125357211607140) (lf 8781650087062056714310) (lf 83418980732527781374738436)) (node (lf 12953575583) (lf 1117004869317623884) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956933029609626) (lf 1117015860944044116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1941693) (lf 1130525566220091472) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186389) (lf 1144050653854679160) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768226848774) (lf 119852807929908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 138001997799494) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 7305793433487435923464) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3490145) (lf 936849887629803542) (lf 1597603)) (node (lf 319525) (lf 1035911484024733720) (lf 319525) (lf 319525)) (node (lf 121509793849485) (lf 12885606484) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 1130511268676403222) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 1116976279532273688) (lf 8781650071668893925418) (lf 7527046280383705464964)) (node (lf 12819161239) (lf 1116978477548617756) (lf 12819161239) (lf 12819161239)) (node (lf 6376054855) (lf 9150611991234194735176) (lf 6376054855) (lf 6376054855)) (node (lf 958565) (lf 1130525563669954602) (lf 958565) (lf 958565))) (node (node (lf 10256777031044682629126) (lf 1117002668079775816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17248559289) (lf 1117012565899018330) (lf 17248559289) (lf 17248559289)) (node (lf 69825364451415) (lf 1117012562409111638) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106302) (lf 6124985639985762959368) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302679) (lf 94568201224216) (lf 1302679) (lf 1302679)) (node (lf 44535120453641) (lf 125351439925300) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 134702523547656) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 5682263784414951669772) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 7305658335394219212826) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 9150611964845915668504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6376005711) (lf 1026940574693621850) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 1130511268944838682) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433759) (lf 11543863402) (lf 1044946176573243466) (lf 1433759)) (node (lf 34638576050203) (lf 119858310889524) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839069209) (lf 1026932871938097228) (lf 5839069209) (lf 5839069209)) (node (lf 2089207) (lf 1130511271360757822) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 119856096297046) (lf 12416393365) (lf 12416393365)) (node (lf 14161633475) (lf 102260353220660) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 1144050653250650198) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3252619) (lf 8559964864919107715080) (lf 3252619) (lf 3252619))) (node (node (lf 12953297049) (lf 1035911484024455192) (lf 12953297049) (lf 12953297049)) (node (lf 110514274869385) (lf 8043681238323460374586) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608413863) (lf 1103512759717183496) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162431) (lf 8559964867118130970636) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1044936279626416164) (lf 1122313)) (node (lf 1062952877763674252) (lf 1035913683047710748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040714439) (lf 8265060189303468556360) (lf 16040714439) (lf 16040714439)) (node (lf 974965) (lf 1103496268921569316) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 8781695118660283990078) (lf 10134659219)) (node (lf 12685107373) (lf 125357211877476) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449651839000) (lf 9372062994310682837068) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2056411) (lf 936857581996605510) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 1035951066443415563) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 1026930672914726964) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1117015860944126048) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 7305658325498614562824) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1008911879848591384) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 1008908577555529786) (lf 58829174317131) (lf 58829174317131)) (node (lf 57731273498697) (lf 1130525561656688652) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 6125057704176870785044) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8560199058696801173524) (lf 1204357)) (node (lf 94569074278532) (lf 9150503878454858579992) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 109964048384072) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542600) (lf 1130531059751780372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1206980094170578948) (lf 83571943833624) (lf 8191246172719034187814) (lf 1206980094170578948)) (node (lf 11363716796102272647188) (lf 85767679016988) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229322158224) (lf 8265123239698251857992) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 1130517866820010022) (lf 2023651) (lf 2023651))) (node (node (lf 702645114753925252) (lf 136352327852152) (lf 8781695125257353756746) (lf 702645114753925252)) (node (lf 12819325103) (lf 11543593044) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 1117018059967332436) (lf 14832853197) (lf 14832853197)) (node (lf 69826975096895) (lf 1103512764549021776) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14832345237) (lf 702645110390882328) (lf 14832345237) (lf 14832345237)) (node (lf 927851487757353094) (lf 7114244148) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108474425541) (lf 1103463281693196296) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277083) (lf 8781532959386884407304) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 8560145016600784257046) (lf 1409359877)) (node (lf 860199) (lf 8265123213309972791320) (lf 860199) (lf 860199)) (node (lf 114912724033677) (lf 126456722931796) (lf 114912724033677) (lf 114912724033677)) (node (lf 893029) (lf 1103496267982045206) (lf 893029) (lf 893029))) (node (node (lf 1216014782356865030) (lf 1035913683047514123) (lf 909834889216999492) (lf 1216014782356865030)) (node (lf 1107989974287270038) (lf 9150611967044938924060) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232641470535) (lf 1117002666804592712) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007269) (lf 134703329247300) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 1117004866834595916) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 1117015864433901664) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 123152416637014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249067257) (lf 7674512142180183867400) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095707) (lf 1026915283241828376) (lf 12819095707) (lf 12819095707)) (node (lf 5436416069) (lf 1144040757645852724) (lf 5436416069) (lf 5436416069)) (node (lf 65428391780423) (lf 1103489669972656136) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260715) (lf 828743704692031500) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 936849887898239002) (lf 11074183301)) (node (lf 783720904639398026) (lf 1143997876692402200) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1035951072483262560) (lf 7449731147) (lf 7449731147)) (node (lf 139654017630414) (lf 1130525562596212762) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9731940489) (lf 12886040628) (lf 1071971072872398928) (lf 9731940489)) (node (lf 105016045559963) (lf 136350985551924) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510256153) (lf 1144026463994560588) (lf 6510256153) (lf 6510256153)) (node (lf 141303956185273) (lf 1130517868430622782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 126450683002891) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 109964048269364) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144036915530023070) (lf 1026940568922259546) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3482023) (lf 8781343808202534502408) (lf 3482023) (lf 3482023))) (node (node (lf 15101075613) (lf 864793393237540888) (lf 15101075613) (lf 15101075613)) (node (lf 128107132035269) (lf 900822187169611834) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726941383) (lf 666609718919331852) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309887) (lf 882806691430170636) (lf 3309887) (lf 3309887)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 8560181053094384680996) (lf 110511187435657)) (node (lf 12819226795) (lf 900825489059938332) (lf 12819226795) (lf 12819226795)) (node (lf 44535523156041) (lf 9150503904843137646664) (lf 44535523156041) (lf 44535523156041)) (node (lf 974947) (lf 1103509463061299236) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1116994971229945914) (lf 8781541999571487998020) (lf 10403111059)) (node (lf 12684992669) (lf 139650863038590) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 126450683002964) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 1103503967784779846) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 1117015862219309152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311429) (lf 1008918473160097844) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 9150621013826612281444) (lf 6913024035) (lf 6913024035)) (node (lf 3293455) (lf 8781397851398063046664) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 1144019868669952024) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 8412697184591615311930) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 860263) (lf 1130488178797658132) (lf 860263) (lf 860263)) (node (lf 3293515) (lf 891813891221798932) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7674701299961603538964) (lf 286725)) (node (lf 12013854883) (lf 8265042148516679974936) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 8486511182484352008250) (lf 120410416455883) (lf 120410416455883)) (node (lf 860261) (lf 1130496974890811412) (lf 860261) (lf 860261))) (node (node (lf 900803498022609030) (lf 3506557) (lf 882806693175001126) (lf 900803498022609030)) (node (lf 1071961176664260774) (lf 1116998271174115356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858317001) (lf 1035937872303784008) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007667) (lf 134702523793446) (lf 1007667) (lf 1007667))) (node (node (lf 7748434236364146507923) (lf 12885590027) (lf 7674755370644922777670) (lf 7748434236364146507923)) (node (lf 1432213954964701214) (lf 1144024268058640456) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 122610379350219) (lf 1026940568519524436) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105581) (lf 1130534361642156102) (lf 2105581) (lf 2105581))) (node (node (lf 156132597514252) (lf 126450951569419) (lf 156132597514252) (lf 156132597514252)) (node (lf 1026932878448541828) (lf 119852807913524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007363) (lf 1117019159479009382) (lf 15504007363) (lf 15504007363)) (node (lf 3277077) (lf 891813890416492552) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3162463) (lf 8781650059574266019860) (lf 1335431)) (node (lf 1368103) (lf 1035911484024717336) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 1117002671636545608) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61030076801099) (lf 1130493676490096662) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112710479126669) (lf 83571944095768) (lf 1044936280029069354) (lf 112710479126669)) (node (lf 12819308711) (lf 85769021194268) (lf 12819308711) (lf 12819308711)) (node (lf 6107619411) (lf 8412724213885960978504) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371))) (node (node (lf 85772108734596) (lf 109960223178824) (lf 85772108734596) (lf 85772108734596)) (node (lf 17114325167) (lf 126455380754518) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 136347495776340) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 1103512766159634536) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080595991) (lf 702645111867277336) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 119853881704500) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 1130488177992351752) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473693) (lf 8781541966586139164680) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 7674755344256643710998) (lf 4630618117)) (node (lf 860169) (lf 8412724187497681911832) (lf 860169) (lf 860169)) (node (lf 8707800064226900869260) (lf 123158187999318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1130531059885998102) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 11543830612) (lf 909835988728627270) (lf 1695889)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 5839167561) (lf 1008918473160163404) (lf 5839167561) (lf 5839167561)) (node (lf 8523800679) (lf 138002669437008) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 123154631229524) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 126455380787302) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 1117018059967332438) (lf 140202833862875) (lf 140202833862875)) (node (lf 17248821441) (lf 6124994647185017716744) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671595673) (lf 105563317239832) (lf 10671595673) (lf 10671595673)) (node (lf 57729259970569) (lf 105565599203386) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643271) (lf 1130514566271811592) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473717) (lf 7674512144379207122956) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3424627) (lf 828753601907441700) (lf 188423)) (node (lf 130303739125925) (lf 94568469659676) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 1117019164310962278) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712428351662) (lf 134702523777060) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1712273) (lf 126450682724363) (lf 8781532989073698357310) (lf 1712273)) (node (lf 102816351084699) (lf 102266124976186) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510157849) (lf 1026932872340865100) (lf 6510157849) (lf 6510157849)) (node (lf 1153058410180968632) (lf 1130514570298343492) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85232590831888008332066826) (lf 139647037456470) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 12885770292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 1117012562409242714) (lf 15101321437) (lf 15101321437)) (node (lf 3260681) (lf 7231862342004387381256) (lf 3260681) (lf 3260681))) (node (node (lf 864778000343957648) (lf 837753100688637976) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 936859236700815496) (lf 9150503897146556252218) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8781695141208057757862) (lf 1103473177566429196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 8560145011103226118156) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 7674728321559367811092) (lf 548875)) (node (lf 8338730055520019054755) (lf 9371846792941266337816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1035930175990972474) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991337) (lf 1103490770289606676) (lf 991337) (lf 991337))) (node (node (lf 352267) (lf 3408255) (lf 999900283486847014) (lf 352267)) (node (lf 1532083) (lf 8043681221830785957916) (lf 1532083) (lf 1532083)) (node (lf 114912724066449) (lf 981894675970048072) (lf 114912724066449) (lf 114912724066449)) (node (lf 111830139851395718072385586) (lf 1103489671985922086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29138736029701) (lf 123158188318816) (lf 8560226107782356140102) (lf 29138736029701)) (node (lf 106115691405487) (lf 1026932876770050124) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 1144034160575987796) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007261) (lf 1130525565817438282) (lf 2007261) (lf 2007261))) (node (node (lf 12684861595) (lf 136347495776267) (lf 12684861595) (lf 12684861595)) (node (lf 98530627489893313900199942) (lf 7114227764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 137997837049864) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 1044936277747367944) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8560027923010472411158) (lf 1597579)) (node (lf 15503515811) (lf 981868287690981400) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 1026932878112227404) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261609002) (lf 138001058545686) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552966797) (lf 83569997447175) (lf 8560181056392919564330) (lf 112711552966797)) (node (lf 12819259559) (lf 1026906483659030556) (lf 12819259559) (lf 12819259559)) (node (lf 5704818709) (lf 9371954905720602493000) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 1130512369530224682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 1026930672914726919) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575609) (lf 1008926174841929818) (lf 12953575609) (lf 12953575609)) (node (lf 69825498701911) (lf 1026940568519524438) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358756543) (lf 7305541231908302716936) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596055) (lf 105564660236312) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1117015860944044084) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003056068993060733092) (lf 1130494775062216712) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260711) (lf 8560226073697495678984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 8781650060673777647638) (lf 9463472261)) (node (lf 1342104577679573002) (lf 9371954879332323426328) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1695823) (lf 136352327729238) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 1130496975293464602) (lf 8523735143) (lf 8523735143))) (node (node (lf 1302663) (lf 123156846141536) (lf 1071965575314260038) (lf 1302663)) (node (lf 1531963) (lf 112161729380404) (lf 1531963) (lf 1531963)) (node (lf 8120967255) (lf 1117004865827668044) (lf 8120967255) (lf 8120967255)) (node (lf 16712130791) (lf 130854232694894) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 136348770959444) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 139649520484458) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 1144040757645852758) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195139) (lf 7453160220494521352200) (lf 3195139) (lf 3195139))) (node (node (lf 15100797081) (lf 83568655499288) (lf 15100797081) (lf 15100797081)) (node (lf 7047028745) (lf 1116998273187381306) (lf 7047028745) (lf 7047028745)) (node (lf 131407277777063) (lf 1130525561388253192) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391803) (lf 7231799293808627335180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3408249) (lf 891813892295540772) (lf 1237127)) (node (lf 846771849111306380) (lf 900805692213329948) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 918844280784126024) (lf 14966972619) (lf 14966972619)) (node (lf 909393) (lf 1103490771363348516) (lf 909393) (lf 909393))) (node (node (lf 1812127763) (lf 105565599621178) (lf 8560199081786545356862) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 12886310996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691792315561036808216) (lf 9150621000632472748108) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1007707) (lf 1103512763743715396) (lf 1007707) (lf 1007707))) (node (node (lf 102814874558611) (lf 1144034161180262490) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115943860034904068) (lf 109956934729780) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101305041) (lf 1035951066711900256) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 8560027915313891016712) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880251703440) (lf 105563317501976) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1044949476249731208) (lf 102261695610938) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 1130507969470382092) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 8559964871516177481748) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 8560181044298291658772) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 8265060162915189489688) (lf 6778429477) (lf 6778429477)) (node (lf 1679437) (lf 9372062984415078187066) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1103503964429336596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1400971) (lf 702645113813434392) (lf 7674728331454972461094) (lf 1400971)) (node (lf 12550824083) (lf 918820091528314908) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 109958277021768) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 1103492970520854566) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 126456723202150) (lf 8781695123058330501190) (lf 83418980840614172431630340)) (node (lf 17114341567) (lf 11543429204) (lf 17114341567) (lf 17114341567)) (node (lf 9224362949183415074970) (lf 1144037459110920276) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1810621) (lf 1103509466014089296) (lf 1810621) (lf 1810621))) (node (node (lf 121506572230805) (lf 1144050654123114616) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 123151745466420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678058756990325784612) (lf 138004682154094) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162395) (lf 7674728314962298044424) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 999900282413105174) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 83569997955096) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871693) (lf 119859653066836) (lf 130305886871693) (lf 130305886871693)) (node (lf 893035) (lf 1103490770423824406) (lf 893035) (lf 893035))) (node (node (lf 253963) (lf 1143997877296545816) (lf 936853188446388286) (lf 253963)) (node (lf 16577454231) (lf 1144000075715493916) (lf 16577454231) (lf 16577454231)) (node (lf 6376054807) (lf 1035937872572366920) (lf 6376054807) (lf 6376054807)) (node (lf 958549) (lf 1130531061228175402) (lf 958549) (lf 958549))) (node (node (lf 10268893331) (lf 112159246417996) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231151800) (lf 1144034163663290458) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69825364451407) (lf 1144034160575987798) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099733975230) (lf 828743704423596040) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1564831) (lf 94568201240600) (lf 1564831) (lf 1564831)) (node (lf 7047028807) (lf 1117018059967332404) (lf 7047028807) (lf 7047028807)) (node (lf 61029942616135) (lf 138001058430984) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162411) (lf 6051198665889813790732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7453232287984164061210) (lf 10000375941)) (node (lf 102816082665643) (lf 9150620972045170425880) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 1035947773948379226) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 1130512368456482842) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695903) (lf 136350985674872) (lf 1071967774337515594) (lf 1695903)) (node (lf 11585104751532957909034) (lf 123156845822004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120885273) (lf 1035940071327055948) (lf 8120885273) (lf 8120885273)) (node (lf 2023655) (lf 1130512370872401982) (lf 2023655) (lf 2023655))) (node (node (lf 101715094446217) (lf 123154362794070) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235375299) (lf 981886979388424244) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621479582) (lf 1008926170412744794) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260675) (lf 6051225685288554807304) (lf 3260675) (lf 3260675))) (node (node (lf 15100780697) (lf 83569997676568) (lf 15100780697) (lf 15100780697)) (node (lf 128107132035271) (lf 8265042167208377647162) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143526599) (lf 1130534357481406472) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211583) (lf 8559982881516640485388) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4899151881) (lf 3539321) (lf 1071957877390688292) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 85769020932124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 8412634141893413404744) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 1130517866685792292) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 7674737355146901635140) (lf 10403094675)) (node (lf 12685107357) (lf 126456723505254) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 119852807929940) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 1103496271203270726) (lf 2056379) (lf 2056379))) (node (node (lf 6862900449933387776138) (lf 123154362876000) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840344261) (lf 1117002666804314164) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 1144037459111002208) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 7453232278088559411208) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 1026926278358106136) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1026922976333447226) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274597) (lf 1103512759985618956) (lf 7047274597) (lf 7047274597)) (node (lf 3162443) (lf 828753600833699860) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 8781559987581718446100) (lf 1335429)) (node (lf 125355869642914) (lf 83568655761432) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162629) (lf 1008916280579457096) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093896) (lf 1103512760522489876) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9887797112474035109892) (lf 837753102634795032) (lf 8560181054193896308774) (lf 9887797112474035109892)) (node (lf 1387172460461588500) (lf 981870486714220572) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1008921229187940496) (lf 8412697192288196706376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 702645114753925252) (lf 136352327729163) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819325087) (lf 136350985551956) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1144039658134208596) (lf 14832853149) (lf 14832853149)) (node (lf 69826438225983) (lf 1130534362313244752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684861581) (lf 702645110525100056) (lf 12684861581) (lf 12684861581)) (node (lf 8486430125394151096454) (lf 136347495612468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474425509) (lf 1130484879457419272) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293467) (lf 7453376393276635529224) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 7453367393773962166294) (lf 2483101701)) (node (lf 7046750217) (lf 8412697165899917639704) (lf 7046750217) (lf 7046750217)) (node (lf 121509793800333) (lf 12885770324) (lf 121509793800333) (lf 121509793800333)) (node (lf 893005) (lf 1130517865746268182) (lf 893005) (lf 893005))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 936856486981271620) (lf 1187979)) (node (lf 1107986675349635222) (lf 1035913683316555804) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 65427317907527) (lf 1144024264971468872) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 134703463465030) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1117004867103031372) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570601027) (lf 1144037462198173792) (lf 5570601027) (lf 5570601027)) (node (lf 105785658228184424664121374) (lf 1117015860944044118) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249067233) (lf 8191020976244990836744) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966579355) (lf 1035922482496585752) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 136347495776308) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 1130511267736879112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309867) (lf 7010429357724455305228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 1044936278955327514) (lf 13221666949)) (node (lf 837765199746654346) (lf 9372062965723380514840) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989319) (lf 1117015865776078944) (lf 6375989319) (lf 6375989319)) (node (lf 139654017630382) (lf 1130531060154433562) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1187981) (lf 9060384820) (lf 1044957171689521246) (lf 1187981)) (node (lf 103916399583387) (lf 900822191598796858) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120868937) (lf 9150566957436944203852) (lf 8120868937) (lf 8120868937)) (node (lf 1153058410315284712) (lf 1130525565012131902) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 50031738724379) (lf 9060565078) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 12885590068) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 6125057697579801018376) (lf 3383707) (lf 3383707))) (node (node (lf 12953264273) (lf 7379535382582227583000) (lf 12953264273) (lf 12953264273)) (node (lf 114912455598217) (lf 9150485882748046737466) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941351) (lf 1130484879725854732) (lf 135805726941351) (lf 135805726941351)) (node (lf 3350935) (lf 891813890684928012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 684626317392527492) (lf 3391869) (lf 828755801064947750) (lf 684626317392527492)) (node (lf 16040452267) (lf 105563585937436) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 109956934828104) (lf 5436448841) (lf 5436448841)) (node (lf 974931) (lf 1103512761596231716) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1116994971498381370) (lf 7674755369545411149892) (lf 12013723795)) (node (lf 1564735) (lf 109962706190408) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002698) (lf 7114244180) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 8043618172539877081226) (lf 1144037459715145824) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026932878649893058) (lf 1026932871938015284) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7181459523) (lf 9371981942711529554020) (lf 7181459523) (lf 7181459523)) (node (lf 3326223) (lf 828755799051681800) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 7527172385566955733016) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 981886980462428218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 1103472078591655956) (lf 8121032807) (lf 8121032807)) (node (lf 3375437) (lf 936849887495585812) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 8781505944386189901844) (lf 548869)) (node (lf 15235080355) (lf 8412616101106624823320) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 9150593969139103825978) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032805) (lf 134702523645972) (lf 8121032805) (lf 8121032805))) (node (node (lf 1138699) (lf 3539325) (lf 891813892429758502) (lf 1138699)) (node (lf 1466419) (lf 7527172387765978988572) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 109958277005384) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 101166210834470) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 12885606407) (lf 8560199086184591867974) (lf 1220629)) (node (lf 174830805049374) (lf 112161729445964) (lf 174830805049374) (lf 174830805049374)) (node (lf 122610379350171) (lf 1035947767908483156) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105565) (lf 936859781019861066) (lf 2105565) (lf 2105565))) (node (node (lf 1279038238836817932) (lf 1117019159478976523) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026932878649892996) (lf 123151745450036) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15504007331) (lf 1144040757645885542) (lf 15504007331) (lf 15504007331)) (node (lf 3326229) (lf 909828288926007304) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3211615) (lf 8781695095570539806740) (lf 1597575)) (node (lf 1324114368157466630) (lf 83569997938712) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724082885) (lf 1144024269400817736) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 1130494776001740822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 83571944112152) (lf 7674728333653995716650) (lf 112711552868493)) (node (lf 12819308695) (lf 1116978477548601372) (lf 12819308695) (lf 12819308695)) (node (lf 14698569923) (lf 8486511190180933402696) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 138001058709546) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 109956934729739) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 11543593046) (lf 17114325151) (lf 17114325151)) (node (lf 53332690034775) (lf 139646433312852) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358953183) (lf 1130534363923857512) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4228112411) (lf 9150287705672744402968) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1117012562409111604) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 1103472077786349576) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490077) (lf 7674755336560062316552) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 8560199059796312801302) (lf 2483200005)) (node (lf 1333122666856742920) (lf 8486511163792654336024) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8707854109071898132620) (lf 125357211287638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1130534358420930582) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 11543863380) (lf 936857586492899398) (lf 1302667)) (node (lf 16711622809) (lf 102266124582964) (lf 16711622809) (lf 16711622809)) (node (lf 8120885333) (lf 1026932871938080844) (lf 8120885333) (lf 8120885333)) (node (lf 8523800663) (lf 138003608961118) (lf 8523800663) (lf 8523800663))) (node (node (lf 84122774184073) (lf 126450682986507) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 1117019162968784998) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 1144039658134208598) (lf 123710025195679) (lf 123710025195679)) (node (lf 1157564758855778496) (lf 828744803935240200) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12953313437) (lf 900803493190074392) (lf 12953313437) (lf 12953313437)) (node (lf 7047094345) (lf 105565599219770) (lf 7047094345) (lf 7047094345)) (node (lf 128108608643239) (lf 1103496267042521096) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506485) (lf 8191020978444014092300) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3473779) (lf 7305658340891777351716) (lf 319495)) (node (lf 103915460059277) (lf 1026915283510263836) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 1144040762075234406) (lf 14966989007) (lf 14966989007)) (node (lf 7449976913) (lf 138001058660388) (lf 7449976913) (lf 7449976913))) (node (node (lf 1204243) (lf 136348502523956) (lf 7674737351848366751806) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1116994973712973882) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120967193) (lf 9150611993433217990732) (lf 8120967193) (lf 8120967193)) (node (lf 2056315) (lf 1103496271069052996) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897410068490) (lf 1035947767908483083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 136352327729204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 1144034160576118874) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 7305649318299359805448) (lf 3326217) (lf 3326217))) (node (node (lf 1008893188419813520) (lf 9150422813661565763608) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8560226109437932765320) (lf 102260353433658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076843046387410583718) (lf 1130494775330652172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260741) (lf 6124994653782087483412) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 8781532965983954173972) (lf 286739)) (node (lf 1351717) (lf 918817892505059352) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 9371981919621785370682) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 860233) (lf 1130512368053829652) (lf 860233) (lf 860233))) (node (node (lf 614411) (lf 3441023) (lf 1044936279760633894) (lf 614411)) (node (lf 1466531) (lf 8265042150715703230492) (lf 1466531) (lf 1466531)) (node (lf 123709085556881) (lf 1008916274136924232) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 1130511269750145062) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 123158187999243) (lf 8781587036667273412678) (lf 46732801155093)) (node (lf 106115691405471) (lf 1035940076024807500) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956933029675210) (lf 1026943867054456916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007229) (lf 1130534361910591562) (lf 2007229) (lf 2007229))) (node (node (lf 14832345243) (lf 136348770959466) (lf 14832345243) (lf 14832345243)) (node (lf 98531217785703672605851654) (lf 136347495596084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 137999045009434) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277079) (lf 1071957875511640072) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3342687) (lf 828753600967917590) (lf 1335443)) (node (lf 15503581351) (lf 1008889885857857560) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 1035940077366984780) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261412394) (lf 1130507970141470742) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 6346382602072256233604) (lf 83569997447179) (lf 8781541985277836836906) (lf 6346382602072256233604)) (node (lf 12819259543) (lf 1035913683047989276) (lf 12819259543) (lf 12819259543)) (node (lf 12544308434414017740820) (lf 8486529204579442917448) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 1130514568553513002) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 1026930672914726923) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17248559295) (lf 1026940573351444570) (lf 17248559295) (lf 17248559295)) (node (lf 53332690001951) (lf 1035947767908483158) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 5534689829625983565832) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858207) (lf 900814493675225112) (lf 6375858207) (lf 6375858207)) (node (lf 5436416071) (lf 1144037459110920244) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 1103475376321282056) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 8781650052977196253192) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 8781695096670051434518) (lf 10000343173)) (node (lf 1342130965958639626) (lf 8486529178191163850776) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5436465227) (lf 139650862661718) (lf 5436465227) (lf 5436465227)) (node (lf 8523735119) (lf 138001058578458) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433735) (lf 125355869429860) (lf 936859785516154954) (lf 1433735)) (node (lf 34638576115755) (lf 11543412788) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510272537) (lf 1144026463994544204) (lf 6510272537) (lf 6510272537)) (node (lf 2040055) (lf 134706147819630) (lf 2040055) (lf 2040055))) (node (node (lf 101715094462601) (lf 139647037456468) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161600707) (lf 1144050656337707128) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 136347495776342) (lf 140202699612319) (lf 140202699612319)) (node (lf 3219847) (lf 7674521149379438624776) (lf 3219847) (lf 3219847))) (node (node (lf 15101075615) (lf 1008889885857579032) (lf 15101075615) (lf 15101075615)) (node (lf 114912455614661) (lf 900822185693216826) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288199) (lf 1103509461182251016) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 7453160222693544607756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3424633) (lf 936849888569327652) (lf 1368199)) (node (lf 1062952877763674276) (lf 85767678754844) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040714443) (lf 918844280918343752) (lf 16040714443) (lf 16040714443)) (node (lf 860241) (lf 1103492970386636836) (lf 860241) (lf 860241))) (node (node (lf 3422773267) (lf 900822189384204346) (lf 8781587032269226901566) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 12886310998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900401952093700120) (lf 1117004865827848268) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 1007675) (lf 1130534361507938372) (lf 1007675) (lf 1007675))) (node (node (lf 120407060603027) (lf 1026943869403299936) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 981894675969933364) (lf 112713432342723) (lf 112713432342723)) (node (lf 17248821457) (lf 9150621011627589025888) (lf 17248821457) (lf 17248821457)) (node (lf 3260685) (lf 828753600028393480) (lf 3260685) (lf 3260685))) (node (node (lf 1008911880117485712) (lf 105563317518360) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1663051) (lf 1116994970223018042) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 1130512367516958732) (lf 7047274597) (lf 7047274597)) (node (lf 3227975) (lf 8559982885914686996500) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 8781541973183208931348) (lf 1106053)) (node (lf 125905692565667) (lf 8412634115505134338072) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 918844288031883336) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 1130525562193559572) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1663115) (lf 94568201642008) (lf 7453376409769309945894) (lf 1663115)) (node (lf 1387172460461703204) (lf 918820091662532636) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 941365585509941392) (lf 1117002666804428872) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 1130514568285077542) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 126456722931723) (lf 8560226109981379395658) (lf 86321931657363)) (node (lf 140200686117039) (lf 119858310889556) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956382669815962) (lf 1035953265466703956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445858999802391134396) (lf 1130531063778312272) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10537312397) (lf 774704908015468568) (lf 10537312397) (lf 10537312397)) (node (lf 127007083520195) (lf 125351037157428) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076771388835266596) (lf 1103458883646619656) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 8191237149027105013768) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3375461) (lf 1044936278686892054) (lf 1089541)) (node (lf 7046750245) (lf 1116976278525362200) (lf 7046750245) (lf 7046750245)) (node (lf 121510062301381) (lf 123158187999316) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742821) (lf 1130512368188047382) (lf 7315742821) (lf 7315742821))) (node (node (lf 647179) (lf 94568470077468) (lf 1044939579503476798) (lf 647179)) (node (lf 855785096216887446) (lf 9150566931048665137180) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 7986667591) (lf 9150620998433449492552) (lf 7986667591) (lf 7986667591)) (node (lf 958517) (lf 1130534359763107882) (lf 958517) (lf 958517))) (node (node (lf 10671562903) (lf 112159514869836) (lf 10671562903) (lf 10671562903)) (node (lf 1597507) (lf 1026943871886327904) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 1026943867054456918) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099197104318) (lf 7231790284410349322248) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1826975) (lf 981879286968041496) (lf 1826975) (lf 1826975)) (node (lf 4899528713) (lf 1144039658134208564) (lf 4899528713) (lf 4899528713)) (node (lf 61029942616103) (lf 1103486371437723656) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 7453250302382673575962) (lf 11074117765)) (node (lf 102815948431523) (lf 9371981900930087698456) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 119859653197914) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 1130514567479771162) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695919) (lf 136350985707640) (lf 999913478834339920) (lf 1695919)) (node (lf 11585104751532957909018) (lf 125355869110324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510256201) (lf 112157300277324) (lf 6510256201) (lf 6510256201)) (node (lf 2039929) (lf 1130514569895690302) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 123154631229526) (lf 12416393353) (lf 12416393353)) (node (lf 8338874188302428700867) (lf 1008908577555300404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 9150593986731289870426) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3318163) (lf 6272586614173472079880) (lf 3318163) (lf 3318163))) (node (node (lf 12953297041) (lf 1116976278525083672) (lf 12953297041) (lf 12953297041)) (node (lf 114912455614601) (lf 8412616119798322495546) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526567) (lf 666609718516678668) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244351) (lf 828753600296828940) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 7305793448880598712356) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 1116978477548339228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8781650092566125297862) (lf 8486421118188385828936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 1103503965503078436) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 1035930175722176523) (lf 8191246189211708604484) (lf 12013707411)) (node (lf 12953559213) (lf 12886311018) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 123151745466452) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007725) (lf 1130517868967493702) (lf 1007725) (lf 1007725))) (node (node (lf 8043492070650799079562) (lf 1117015861950873696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 112713432342661) (lf 112155823800372) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 9372063005305799114848) (lf 7181475939) (lf 7181475939)) (node (lf 3244303) (lf 7674593206973476683784) (lf 3244303) (lf 3244303))) (node (node (lf 3422855203) (lf 105563317682200) (lf 3422855203) (lf 3422855203)) (node (lf 58829979639883) (lf 102261695627322) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032807) (lf 1130534357749841932) (lf 8121032807) (lf 8121032807)) (node (lf 3195211) (lf 7305658332095684329492) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 8560226080294565445652) (lf 1597573)) (node (lf 1026915284114751620) (lf 981868287690965016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1026930679088971848) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080077512) (lf 1130534358286712852) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1207006482449645572) (lf 105563317010443) (lf 8781541983078813581350) (lf 1207006482449645572)) (node (lf 12819308723) (lf 1008892084881096732) (lf 12819308723) (lf 12819308723)) (node (lf 1728595) (lf 981894677043822664) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1103509463195516966) (lf 2023603) (lf 2023603))) (node (node (lf 85772108734610) (lf 136352327884920) (lf 85772108734610) (lf 85772108734610)) (node (lf 17114325179) (lf 139649520484436) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 126450951569492) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 1103509466953613406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832345229) (lf 8043483061248158040088) (lf 14832345229) (lf 14832345229)) (node (lf 1035937878814244998) (lf 139646433148980) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 125909316706469) (lf 1103464381204840456) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326235) (lf 7674737322161552801800) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 7674728322658879438870) (lf 4630585349)) (node (lf 303113) (lf 981868288764755992) (lf 303113) (lf 303113)) (node (lf 130305886822541) (lf 136352327729236) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1103503964563554326) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 999906881764573252) (lf 1187975)) (node (lf 1107989974287171734) (lf 9371981903129110954012) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232641372183) (lf 9372062992111659581512) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 138001998348358) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 9060401236) (lf 1677910037) (lf 1677910037)) (node (lf 5033746499) (lf 125355869159524) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 1144037459110920278) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249067201) (lf 8781316786604770230280) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819095703) (lf 94568201404440) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 139646433312820) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 1103490769484300296) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 7453340374375221149722) (lf 13221798021)) (node (lf 837764100167843978) (lf 94568469397532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731143) (lf 1144037463540351072) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 1130534358689366042) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 9328836660) (lf 1071978769453793374) (lf 14026940557)) (node (lf 105015911276715) (lf 918836590108311610) (lf 105015911276715) (lf 105015911276715)) (node (lf 5704851481) (lf 8412724216084984234060) (lf 5704851481) (lf 5704851481)) (node (lf 9445854497302812360888) (lf 1130531062570352702) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738740763) (lf 136348502523990) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 12885606452) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 9371972930014716657754) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 6272631650169745866760) (lf 3178761) (lf 3178761))) (node (node (lf 15100747921) (lf 837753099212242968) (lf 15100747921) (lf 15100747921)) (node (lf 128106595131529) (lf 9371846811632964010042) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407143297191) (lf 1130488178260787212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7305676356389798494246) (lf 7379382255801213173892)) (node (lf 12819226791) (lf 105563585953820) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 981894675970031688) (lf 6510223437) (lf 6510223437)) (node (lf 974899) (lf 1130534359360454692) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 109964048785480) (lf 8560199085085080240196) (lf 14161207443)) (node (lf 69823216705567) (lf 109962706206792) (lf 69823216705567) (lf 69823216705567)) (node (lf 12765696389844703002650) (lf 136347495612500) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056413) (lf 1103509465343000646) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 1035953265466703883) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 1117004865827602484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504023779) (lf 1117018059967381604) (lf 15504023779) (lf 15504023779)) (node (lf 3178773) (lf 7305676339897124077576) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 900803493995544600) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 9150566947541339553850) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047274569) (lf 1130493676355878932) (lf 7047274569) (lf 7047274569)) (node (lf 3457357) (lf 999900282278887444) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p35744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b1423384651d8e490e25f8ebea483039491fc66d1d89234e04b88d30c4e3b0290fc06f1c9e47a4903801b005e074c0eb807d0436487a91ec0972477118c06c5215854a06d490a5239a44202ea91bc8690f1948ce3c688690eed48863bc91990255485613f80dd244207ec02b8091242a01bc3ae80d90566486c91682312466393c03786a10d3248dc2f084650732020491a82451d9548de22685d31c5a019407680bb1d7e1ddc3a9878d026619b425f8ec508ce3b1a91ac66d1b9148ce71681a51c9d48c63368e58a45f06940d48e40a45b022c0468e4ca457015c10d5221836a4882914ce4d034a38a2913c8770f1148861529221009a487a912c13b00f936566ca875ea44712fc099479b90aa1e6a910c7010dfa09fc048921504de01bc37a86f106520a9406e80af03a601f490fce67047e36d290ac6f5040609828f0c2151a6d1d768f0875d0e021bf4137827b24063b428f0d2151baa08e48f08ea4a43b0694095521b8316481a90ad21500ae45ac76852198c26088290bc06b00f94856907875ca42721e43cb520f8e021bf437a827304ee025413d920ea42309dc907c1fd04c13bbe20a86f30de246bc218842d1e0a3bbc78e8339074e482c791920d88da156a3f5c8770fd5482e2288069035202ec3b987770e961d4c40187ef0906149c1c6520990f21dd2903c6f50de648160498178a4071bd437881b5065a0ca2900c1bb23d147fe3c488770ebd47f643c87808ebb3b443ae821d1cfe08cc1528ea4a3f71bd48fbc09523ed4616216840e8f5f025c8c247578eae1eba8fcc88d109b21fc426514d8dea1bcc8a651f784f60972111d14b1e45087610e801d044547d62ad8f22a29b03ec0be4d9590ee1dca5a3c6f308ba1164592cf05235e3c3a041c06b01052176037827f03f608c23adc75b10b91d7637e86fb0d421a6434882fd164a2d1c3ae85ab0b521b74793805f16060f1c1e68f1d229a37523aecb251b2a1d745a54d9585fa2c945a391d10c222bac6ca8f1d075e0eec7828eef23e701c41a2839e9b2b1bf435086911b2a3c140388555073e16bc8f8c01f0066086a6cac3b707523754777888980a645323aec6f3164a2ccc3788b4f0bda0bf45a386e70c6a365433888570eba222439291df8a662ca26cac8d516061bf43798479075e0eec1e4847d09023c147778dd516262cec8d7805322f2036c0404b479b2a1bc437391df0c2e184c5a58b4f168e18d436291ef8e4247b6444875d10f721ec37c51df8dfa1bec37986a10d321a442d486dd06ea0dc45a58b3311ae2c4c20883f51e1d2c968ef8b24a3d7038403e51e98dea1bcc8f2c09302f92c968f086a10d320bf472391e51e4e178c37986f1164a12d425c8f231e0a070c8f3c4710ab52c962fe8b24a3cb391c6ca86f10dce17b48938b4d23ca2c143098b490af21b0436c886b0eba210c2df84b91655479637884d11655449e35f9126a3c711c42b851e1854a3b428efc2a71da147268e487ca840b081410386aca3bb029422551db82ba060a8ecc6bf2395475e43691d590fe1f028e9c0d70ab1473637c8561239a21f28e8c6cf0d721d0c16286e0a39f080401a51cd90fe20c28e5c6e90e45472644587bea3170a643e1c6f923161f0a432c8650d19202e438880aa38f1bc436587329033222c40c51c59032222c43551c38dea0ba4175829304b547063d191bf90e21f0a8dec02f006216228ddc20b04fa096a8dcc2f90e2d127613c825a8927124c062849ca36f1cec36f41ff83fe07f48d551b585d246ac04a81fd04f6096a8d9c47122e946c618882e8a2a70d348a951af812e11ac1a684128dcb1d0437251ada33e3eb41da8f9e85db1bd417982eca3571bd417651a9818203142a951a7a3061b8a3e9c8770fa54696378873f23470bdc38b51a1818a03540f3519f878e0ebc7d1519d80e20e6a001c06b01c2054403f4001800e000c0008451075e12e41c6812d23371fc48ccc8550f1d465e038846b232b0e742e285cf0d59464e06580d10069464631d918f8d6616648c6c6f91076462e4388880840307fc10086aca31301c4235839aa30f025c6e6918588da104a8c1c6cb0aa146060a9811aa2ff01c436e86cd074545f607081b3029607928bdc47501b145e628f8446a2ef119c8bac1b70aa545ce3a186e4a2e31b34371516f8062048a8b6c0e10366052c0f3516b81c201ac0ab807ca2d3054c092482590ee20928b3c14501e604728b2c51f089507be05f80cd03d507a60f780c103d1458e03583e10101458635c86e4a2bf1ae436586e0a2bb15a48adc4670935456606981eaa2af01ac1ef8080a2ab120c3f588771005454e04b846b081515be2b7856d0e2d45466e284f91b99453e0db81e503ce1d142b28716a28b025c1a391448aab119403883cf068a0e722a8c55501aa15428a0c4652281453603580e307ba02028a5c1b7229315a42338556a28f01ac07183dd00fd451621384630815450e23283d7073545061eb849aa27f148c17d8716a27b148c38b513b8dda0fd431c913989fa44de37c8819226b222c43d51338dda18e41fa862ea2631ac436c859310da20e643f8838a25f147c38b512d8dda0fd4281512b8912124406c51298d621afc37485e70bd617b432391278db21c84435912591162222891c10302ed44863768527094a13f288fc63d0845447623e848119c1) (ReplayFast.packedGroup 6 0x1f040bc47b38f6621ca3e0d14d01261c0435286990dfa06c490d920f0f811f36358929282f308448a6823f0f9a389404986f30dea06c40bc81891bfe04f44df81d315ed1f3610887cd043645343528699005e07ec90082c08f9b024c37986f5003606c40be47c185821e3c13947ad8e021bf413b478f8dea1f32108c78f042237ec3d68da500d6013c8f547ad847e39241088dfb00b608e47258e4f055238843c7814122d2289c4fb8a3503b6130c524478f842237ec0a98e4e8f1320243ee8770873701c423283450735155602d81208423041c108813b1c9e05340ab8e211b4a019401d878f1ca24a240d587ad0f1221dc3af82451cba01dc1e483b70786396472a8e530ba615523c7c2a515490bfe028916a84230bfc108878f1b490846108814313ed1e3e08389a500d61c0437f81a124b61d4a17fcb650423393c10882ff13a90846727821105ff0bfc72482331c960aa409f8e2085ff0bfc6d287c11c9d084617f8da51c9e084472582330f823922108c8af0dea22c445682ff1b4a393c08382a9054a388472881ab0f5a1e3c42a87bb0f823924108824f1c9a1f36101827904c11f0653a916a85ff393c16281071b1e1bc437a929f14b6279445789d514b20bfc43f886d0c1a4a4a17fc28900c6363c37387c10f9a0a5c16b82d9042208d417f824f1c961ee415488691c421e343d6529f827a38841548aa58472392a53ac1070e021bfc02b81a1134a27545c6810b14e926964d28109021e2a924d2ca270222269294ec55d0aa14a6e36c92998df221b443f887c8f67217c3d952978766365605d8d9500ed4a563308e46a5271afc36c5291911a206e43f881a90df21c4437528f8ef602ea946ce51229a38ba945c6b705120a62944c6a50d320b02391c6c70a5a1c8a942c289052d490e76b845b1dc148fe0d8921aa29b06e48a651df8de20a0c733c4690cc11e063c088790ec138b672686271cad02d671688d30eba02d47448233047208ec7338db51d96038490f923ea30f03840a5807c9c5b02d43528699050638b415e8e89046608e47338db500a2052c8c35151a2a23692716c2830de202d4159865d0de2177c2e692411c5a3b1c8ef92431655477e9208ec70d321a4437d86df0de649d4234928523be2cca942cec70c1a1bfc37d8f011e2e12fc2af85711641490637884750cc1488e23480d8a3f701947598ead248206b491140b5816a47ec923527b88ba116493d525f81b6497a941c28324eb1bc4330522983f6086a05ac0b523f70a0c901412b8d6e04aa8c3c06b0de201f406286609bdf1bc432e40b7889a198205ac0b7034602d40358def23d2006c29b4def834645ac92d865582ae0cb407081e48a6f055c8f5412b851249d205ac0b7016a068c03391fb0de61bc437a812b16622b945a68239047636a40af85371b6237446d281f923d2093c017801b0062039c07a87b9043e461c6ce88690b4a37143a88dbd0676012400a412b816e1d748fd82a72406032406b812b047236c2095c6270472068c3798da11b8a06942098da5006247a205bc75d00ce47ec15380b7027637bc11c815702a636846d88d9d011a07e4074812b0f1e215432a47ad825603b40748dfa8cab019c3bc87ad0176195411347b590ee1ed26f7c6f105862bea3a9c0db00f91d3e3368f088e971bcc75791af1d5902de923875d250a06d4901832d0186032406b81e502fe1d3c37986f1016e115422d846108be49cc941874b0ed21d4c784914b1e191d4e379840f1bde105401c809c8e9f480c13d80d70192019c379874f07de104c0189201245a02ec3bb87530f5608e46d8927303f216f4113474f8e9e08e46e2474fa40609ec06b82a7011e05fc0da806701761dd43bb874f0ea61edc3c692891c5249049148189250d4a2604781f90c4e093a943ce291c0a36c409e812a9b5308cc11c8da8a50b01ac0da832d01c2079403e925b003647a23b1c8690ec54a0e03387730176116c22f823924e71bcc6e291af1b81491e15388d3248e1d7437986f11c4e49cc0d68e9d22964a02923c6f5010e022c0468e4b1d0206ec923527391a6389c939875d24fa1bcc37881b52406035c93c855b096a3a72940c66d1d3549fe032812aa4fb1bcc22d845f24f73a5c8d78e92a4f3019405d9233026549ce07380ed24e549de37986f1097e156c74e5275852e472416b47cb91161f2a939d2011c9537be3798097235e103c6f7842d1ded49c635b829723ae1b62914c08f0de61bc49148e4d01761dd43a7879702ca13e4937c55b1d65000e0278002a4db1a9434c9203057949ae43c876aa26b1a3437c913510c149a68f68722a3b31ac48f691d8a4cf3bdc9318f12a4cb21e43db526388e24922930c77310ee1da292fc091009a02ba92ec6f50de2303c3258c0ca4b71c0437f804d009e06828c2c46323091df622d845f1de11d663f980bb0eb21df292cc75324af1ddc05d52558cda3ac2929c0bb071e1ddc928c8690fdd493e03380691d2549361538ec6a30b02443799184a4970cfc25f8394a4931bcc378855aa48f47a413d9245805e09828a6c093229948568d78efc91a7485490791fb054a234c753524181ce03b49008e4c91a71d7490a82a5241e09fc37a86f1036a0ca415988d2a43f01448b148d39c5a01bc90f81a501da019404688d32482036422680bb0eee1d4c3c681330cda)) (q (ReplayFast.packedGroup 6 0x303a6f1c039013d2b0e20a806301761dcc43b87690d321a842f586f10142361c0568abf9586192455f4d879bce08d46f144f78e3a37fc952808b0352018c05d877710d21fbc3b988770ed21a643798e79235e1a842f5809709ee1b9c37886f525b2364474085bd1b0e303c0ae82d10c6a493475892e308c600e496b809ca49b018c1d992eb07260d0c9684eef812e022c5a386f30dea3adc130803303fa104473f84151dde00f404f8df69cf313e473c924d1dae09fc905524d89f249347578dff1e1e4a940d4808b00c60b4c38e92c2a49b39e427c80c90f1e482a73ccdff254a06a40458063017637fc27c8e791d5e493476b823911a63a5a926c77910aa1f649264e7989f239e2926d24d1e1d39e637a8e78a4eb1d3c787524d83524a7a6ffcdff249a4bfc981524d9bfe4bfc93a8dff249a4bfe14092f984723a72926c6f1249a198295fc44f00c60cfc95f52eb80c64afe1d9838ea49b37fc7868f1308e63bf49758edd257e493491752bf8de20ecc6ff8f0d067e113c03192bf1e1a113c04580630eb14bae6ff84731dfa0ecc19f844f0116018c37881a701761ddc43487ef257f0e3c747c5b30cb937fe95f8dff0502035c06484f90352022c37992eb235e103c2138413066e1bc432d85b3254e018c22e925900c61fbc1c783ad04723a3a976c2391d014bae140920aa57f37fc14080d7019213e4379920b235e103c2098415066e4afc96dc2391d354afe97792a784723a4a905c2391d2d37fe3788e671bfd480e37a809504c2009495f4dff8de24c1490184f9035237fc04580630de23c2422980bb0eea1ddc43c88690f6e1fbc3308f0908a60344953520389f21bcc901920b012e11bc0138412a57f1c0437e86f5012a097413080d903fa4bfa953c4731de20ecc953824ca56f01dc09d8138a54f018c0f8801303f20e3c9538e96a41713e490192fd25f21d2a901c6f51d5e39e604a878f25d937fe6ff9203050639e476e52039cf23b749018ec69bff05740af808b00c64afc9058479260e0a0c95c92b7007237fc04d527588d249d2905d2bf01161bfc37986fd25d6025c237840f0826105419b83470896026498382832572482c96d5307a6064bae95f84f91dae0a0c9018ec0a57f13e437986f505a64bac0128021004e033c0688261257d39e637a82d31d6602543c7827d04c23a740fe82351cf14c162378660a60711bc93a53018506198297dc0dd01b14bae27c86f505a64bec96c80950f1e09f413081fd25fa4baa97fc0df04ed4bf637a809504fa098401986f308de104a975d2eb1d2d4bee16984f902ba057c04580630de6117497c847908d24bd475792e3012e103c01c84151bfe027297cc4f9168e1bfc37986fd25ee025c237840f0826105419b83470896037497780d904fa3ac297bc6f51d5e02543c7827d25d94bd623492f38de24bc613e8660a5df022c905c3b324154bb61308e9703fa4bae11a8e70a5d33c8c25f8e46a5cf1bcc3788ea91c523acc75b84bf0e3a34d2972cdf7230a3c7295ccedd1db637b427c92b8a5c73acc6f48eb109f246147574bf1897e2fc2970ce371d5a3b5407682d302cd4b7e16992dd8c4e0942592c6f316494b6e3798ed51dba46bc27c8ed6a5b31d2c27c8eb2a5af105420752d5876604f403b52d3827a04b2968c4bd22694b3e7208e171be603b40c08162a59b12fc71c52cb82f238b67168e5ea593189c20052c78eee21a43f783370066018c1d692a7071d4afe2098eaea5670a9476352ab8ec6201a717c6f125550fe616980110026059c1fc82529c4b1c741844b4781aa034c37886610362389453a922d0346018c4698e2f168e4acc22d92bea56706dc7128a75168e06c491681a300c602ec3bc88550fb24b1c38e92b3255e3aca963c1b11c4a29d491681a300c64b1605d877910aa1f641834b478362389453a922d0346018c8f581b71e462d1c05d877910aa1f6418052bf8de6118495f52c381761de442a87d906114afe22f81b7242938be0db8e511dc23aa476e81b3256e38bc05d80ed0eea21e43db87f7257e189c27c84012583004c12752bf83464adc3798ed7235e3b5495ec4bf24f11df63be8f0508ae3c3a95dc77301754ae68c28ed6a56f1bcc22c845d1dae46bc76a4e258366389290ad2151e194ac637986f11d523abc38e84f91ac54a7e38e929585a60c22719c62717f9389695880d3018e1bd47138e331c5209840fe82351c4938ce95880d501a61bc494a92b11c4e4adc720929f0362388406986f30de238cc71c84f90c4e359c38e926d1c5d38ce0d88e210116068c06a80c700c61bcc8d784131c6e0cdc1a385bd1c660eb492952b78d4a1a640e181c105814ad6069866090c721fc431868ca56706dc72d52b1824e034c352869924da0b02957c2d306014ab62d98664a557177c33252a980c600fc1e28076a4f71bcc93d52a78b6608c2952c461168d4a8e38e8306a54321543ec529f8de6116422e8e39235e38da949d2370f31482600a80bb24121d323bdc77b049a1ef641687bca4c301b409c81bf057147ae8f58e5ea40301b40e08138a3d70b4c75b47e590d21f928b4c1fd04e51fce3ee87f29cbb1f6c416879c9bff498405d4d8f80ae098c0fe821a96cb1dd405d4a75812a1e3a524c063013601dc458c7630ed922be169824c915b129429384fe8f83023412641798422) (q (ReplayFast.packedGroup 6 0x37be23992a68c4737bc311866d0eb9188e3118b470de61bc49818def255a29d477752ada53e37be31186f12602188c94e8b470de61bc4981808b00c637bc05d877510f21e5c3db9233a59a0b4c55f4def8c46022c03186f101764bb497e827d255a48ca311c623261637bc53a86231ddf022c03180bb0eea21e43cb87b71dde4b3416992b2a59b0284045922f82ce003c12646239bde11d431192ff056648ba311c46f08ea37bc06b92eb054a0acc1d9808b00c602ec3bb88690fde1e343118ec725a24b32985c1a7256537be6f7929f8cda4a7a6f7c4751bde06a497c52d18116018c05d877710d21fbc37892d09bdf022c06b846f00c602ec3bb88690fde37bc2d98239257e3a5a975c46f01ae022c03186f125d602ea92ed26325ed38ce92e930926164c34988930f1c654c4676d84651da94c3e37986f10dea0b4c38e8c00a61b4c2478e84651e094c2e75884651d594c2623484731ded4c1e05d92df0ee94c1623a84691e2503be16980eea607156c97f4e338de61bd477e8eb31e4646bc1698e331e1939e6050808b1e463acc73c871b1e193afe2398ebe8e370cfc9644623871a004419f81331c7103be5fe8c010176188c314871b0eea21e43cb80ef02cd4bfe0d381a91db94bae74792338eee21a43f7877510f21e5c95f92eb24663b5a97bc6f30de2452c77b52ef882a1262972c4b325b103c660081670c4618a438d80ef81e203bc89a52e38fda4b7e43c87f6881f025c20752dd8de6114c2279214a5b31c742a052d79d16379c2de8d630c963582968ce8f257d48ce0d380a10116004419f816705a64bda3a7c0bb246604b2050c0a10de61bc45a3874f0ab54b1e37986f122963b6a961c6f32573025c209474f8e9e028423a846725723b6c46992daa573028423a874f256719b46f351498072106404e876b10f220148a4525d88ce11c477b52598f6e49728f3c6f30de2452c96d474f8de602843788b47241a1d3a717c3bf09051d3e0508b470de61bc43a7844d0ab51e3e1408e2e8e9f1e3c0d380a101162d1c03186f30de202ec3ba88790f6e1d3c92c925d23cd49663a780a1168e1bcc37892590ab54a76378929ca4b311c423a8f048e9f02845a386f30de2156c3c7808b034e018c05d877510f21edc92c925d0142119c3a7525d85a6022c96e525981421bc492e92591e1e11d494ec2810cc1497692e920aa4b31e3c04581a700c602ec3ba88790f6e1dcc43b880305a6028492c914907ea094292ec78f0116069c03180bb0eea21e43db877310ee200c16980a124b22d1c37986f122920fd4129855b03f211d47525259968e1bcc378855b24ab119c23a8f1ca2931bcc37883b3253a120a3c7c0a122921e3a8fdc6f30de20fbc3a5845122963ac28a4c6f30de22d1c906478f81422d1c55e91fb0f1e02848a48a75248e119c92a5247968e49228a4c78f0142491c8a451e7a3ce3bc2926cb470de61bc48f38e92a48f2d1c37986f10472398c06b855a9cc7025437a826103fa08fc73151498116069c03180bb0eee21a43f78b470de61bc47578e812292479c7565149968e1bcc37885bd257e4524758478f81422af43c751fba4c61df23c7ceb7012a1e3c94f4dff88ae114475792f51e112af637986f1168e2af2607c6f30de22af623a855a814337fc0508abd181e39e604581a71e461bcc8d78efd08be025c03180bb0ee621dc3b4866d1e2646142318ee11be530362de8c0c957b02847868abd181f3b7411c92b31d392af66ff80a11e46116c0458063034e02ec3ba88790f6e2af453a92df1d652af605092f88c4b189489a40a1814237fc73c8c0f157a379c04b92a50352022c03186f301761dcc43b876911a619b476d91fb25712af60d4808b05a64a9403180bb0ef221543ec8e25254a018c05d877910aa1f643bb88690fde1dcc43b88030ed21bcc8d78f05248e2af41825247812e1bcc9728f1d23f7118c770d2d71bc5303e6ff8c0f04723a2c6c3d2471d11303e6ff86990de639e48d786a10bd602840d4808b0de21bd41698d870e3a303a6c3cea503f24a94031877b8ef602ea561c7b704992af603183b3012e1bcc299852b071a120c19b8415082102866ff80a1157a29d44698ea8957b02845618abd04f62afe11c8e8a957b2b0c6ff80a11bce39e437980970dea09840198411082a104c23181fd04ba1a648d786a10bd64a940d4808b00c602ec3b988770ed2378c6c38431015a2afc325864d24ba057455e4de78eba3b82561c0a10de639e48d78dff254a06a404580631d5249643c691fb1c520a9c75340a19cf2025c6ff92a50352022c03186f31586035c2078413082a0cdc1a380a114ea4b6475592ef007e4b8c27bc0bb0ee621dc3b4809e814339e404b86f31586035c20980330dea13dc12f8dff0d321bcc73c91af0d4217ac04b8413068e103c95281a90de21bd494f871d157e4614607808b00c602ec3b988770ed2025c379840f082a057405082391bcd2afe37f86f10dfa1bd422580ad249a1bc455f529f84723a9227bcdff09ee3ada561ce79012e37fc95281a90116018c3798ac300de29d496c80bb253e45142318eab258e104a94fca751d623bbe3368eb6958737fc34c86f31cf246bc35085eb012e4a940d4808b00c61bc437a80bb0ee621dc3b48eef0e3a13dc12e8261006607f42088ac3249b0574607cc130c92) (ReplayFast.packedGroup 6 0x387c78e808d007604f494b4aa581422d1c03186f30de238849168e5f08be02ec3bb88690fde2a949618337068e394c1d6838d097e156c72d477381422d1c031914d245a397c22f80bb0ee621dc3af8aa5258600c41a38e53007e0eb495b4aa58142397c23192308eb311bc94e42d1a41a0b42077c0a102f203bc3298a751b22453460080ef0ca629d46c886f30dea024c5a3817d01ea039c8a680630de21d6471c8e111d5e04f4046877d01761134952855b1e191df603192208eb303bc3298a751b221bcc37a8093168e05f407a80e7006245343ac80630de2023c3be80bb089a116422d91f48efb02840bc8a75157e018c039877710d21e343be8627250d1df63b988770ebe01bc0318e1f1e0a00ec09e8077048a0e9479385d3073d1d6607780a102f2194c53a8d91229a30046c886f30dea024c5a3817d01ea45341c4877d00c61d645528eaf1c723844046803b027a02ec3b988770ebe0edc03b4aa58de62d1c378855b00c6023c05d877310ee1d7c0508179229a1bcc37a8093168e05f407a920702fe119c6c38def2292189c55e47599b221bcc37a8093168e05f407a80e7229a0e243be80a102f2018c552808f01761ddc434878d157e1d6431392e925a6387a3acc0631c0a1d647594abf957e391a552c0631d5e38e47088f0d011a04f425f874e8ca7358c11140ef81de4a7407786530446024c5a386f30dea05f4011803104723a4c1d185cb048a3a82329c0ef253a03bc3298d95154a482a6cac0a1168e1bcc378855b05a12a9622b808f0de61bd40498b4702fa03d4073914d00c602ec3bb88690f1a08e47138e0324ee4b4a329c0ef253a088e0508aa481df02845a380630de61bd4065844d08ea11cc1688d95229a05f407380f501de3bc471b8e0f011e194a077c6f501ae032c3798b471b2a05f401780f5229a028423a82d108d2034411182310b66173407782451e2d37be0318e051c523ac401d92d4844711a496d920b089a028423a82d101ae088a6cac0a108ea0b442348473089a035c72b8e59044639526c8c0a12595361e06b80cb014205e45a386f30dea119c92a846d1cb23c240be8627005e09847584653827a48e2077c3b3089a035c065806301de194c71c8e11011a00ec09e8d949ac745349444c018356391c71c8abf8c4e38a255ed21b1bed1fde75b85bd1d011d6625f92d28e9712fc9698e128e371fac3af462381422d1c37986f51ca23aa404986228ca702845a386f30dea395c7578623a48a05f2168c1ab035e39048a68e5a84471bc474780ef80c6023c3ac92be816f484c3f640a185a2028405b875d11a608e493e40a185a2028437986f10dea188c05b92a50e3603bc1698bfd1802194c11140ef85a202dc95280ef0de6490c6f38edd235e117c97b40b785a21d2c14086f1016d1d2e3a586f30de2452c97c82d1047249ea3a5c2d101de2d1c379874b1dee46bc784845924cd1d2e168844d253a03bc22e91e71e25188e16880ef168e188c952871b0e96117c22d925d0de648523a5c6f30de2088a38dc2d1254a03bc3798f1d1e26117c22d92f7235e3c22311c2d10c461c6c3a58459157a3aca38dc45d1bfe47ec7594623889a4bca168c2d10e36234c311471b8de20b4414180ef0472399c0458e9b05664a7471e9309260a03b40d292bc85a303bc050808b00c61bcc75f80bb0eea21e43cb87b70fee358c168871b1b0e379c76a91af1dae189c96092c88e370b446b180ef1d7e022c03180bb0eea21e43fb877310ee1da405086f3157e3b6c6f3871b1dae025c8c284631dc237b255fc2d101de3afc77742d19ac603bc55f8a7501423adc7588ea705a238cc75686250cd63ad2312c06f07aa174c1d042d185a22afc6b180a1168e29d437986f10552156c97342d1957e29d46c880ef1d623aa46b18eb71d7e022c03180bb0ef22154415877510f21fdc05086f30dce1bc437a846708c639e475792d90e3a0cfc1fd84bd097630046b3863905a218926b1c0ef1d7e022c0318abf01761dd443c87b70f2e1bc41408d63254e3b6c23486650b9a091476f4d63850229d43788eb108d219942e682451d692afe0778ebf0116018c05d877510f21e5c3db8d63157e02840778d879d7e022c6f74d63957e398c0778ebf0116018c6c380bb0ef2215441580a1168e08e47528e931d02493474d84651d3a480c38e8d630a79398e0778ebf0116018c05d877510f21edc3cb92330d32361c35083890bd6028437986f125ae02840778d871d7e022c03180bb0ef2215441582391d4a3a04731924725ca3a72731c0d71cc53bbe045806301761dd443c87b70f2e02846f74d8781de361c75fc1a7258e4bfa6c3cd870142022c03180bb0eea21e43cb87b704723a2c6f7c2d3245d361e6c392f525d9364e20a84969b0f03bc96d4d638aba030c37986f11ace11943508699093619241ea85e31ac503be077845108aa113c96e8abd1649188e11c8d8681df19b40778d9314ea022c03192b3034e02ec3ba88790f6e1e5c0ad86229b2703bc94f46239d6e47ac96640ef8c4603bc6c9929d054a3afa6c9cdef250503be31180a10116018c37986e70de21bd47778a75253a11d4237847325fe364c7788efd1daa03bc7564eef8c462d1c37986f11bde4c0c55f808b00c602ec3ba88790f6e1e5c77792a785a64b32777c6f10c4637bc330827d25d9)))) (q (q (ReplayFast.packedGroup 6 0x284209878f1b69104e05086f30de2375420987968f1f028429e8dc105021bcc37a82a9248236848a88bf11b991e360078a7500de3a9c0508db101c23abc38086ff0dfa055c17f807d04de013c026925b00a638146f48eab0efb11240c0841b14c51dee01983848ef307ec110477783f6087a3a9c0c1018a156a373c6f5118514f6239878e801f003c7258e4f0142369417f82331c91003e0078e8b0a7a3ae2329c053228d14f60508db905fe08cc734424d84fa1992078c06b00a20202007c6f30de203c4007914b049a49d2209d14b04450936078800f08261a9434c82b90de61bc48a581b7049a088c070806b0dcd09360d3808b1d4a3c74033844f01761dd443c87b7049a3b4405086531ba909360458eb723d607e412644fb89f644d2209c6fb0e020cd43a986f30de2452c94086f30de2452c11182ff0cda08cc73a4223814248d2007c0f10142003c6e28f0f1e1a1c7411186531d81088e0508dc508260bfc760400f801e03c4050877d044614f46e68ec70ca7038403580950dea055c17f865300f914f622d81a70de61a9434c86f109f21c74552896d058206cc0a68623011602843bb80dd03ca07b40bf81970aba367429e80eb105e05943ee879e8eef1bcc378896b0a6a030c05d81ed0ef2157442a882b0a79088e078877d0de61bd43cb82231d661e341698627157a1dea111c0f10efa1a9434c84f9261e2a94740877704451e5e0508db122a24c3c6e6477d814237547528aa505fe1df2007c0a10e021bec19a800f1b8a3a5c17f82331ce1104e38086f10dfa1bd4757826f05a62ba2007c6fb0e020cd407880a10de61bc400787530f5a36b474e806b09f21c744b584130f2d1eb63a980670f2e2c946c78da88f2f116c04a81a701161c0437e86f50a6a033c061879702ae0bfc13b825f003a01f23cbc0a11b9a1c7496247538142375417f87968ca7007402687ad04bd003e37d8701066a03c405087f70ca6088c6d68e811d3a1e343bd800f261d194e35286990eed088e07887f70d4a1a6411182c0882701343a9422388b6104c06e809101e20a1437986f500da0364111865305a6189c3c68abd801e2ff2111c0a11b62088c232878c8827019c07881a701160284944877b1b62088c3c68465082602ea3fbc0a10e021bcc37e86f51baa47ac79182ff09f209bc57047979d4a1df61198e7e8a6b025438086fd0dea484412e447b85a6022c56140f18dfa1c04078809504fa1bd412e826103fa09dc012801d0fee1bd413e809504c207f40508da91b5903c637880f107ef035495a40f1834e022c05080f11b8a3a5c757806703f20b4c1f8804d22d63b021f8ceaf0142371438086ff0de61bc437e86f504e637c4570824d15d21edc43c8775017614d4786914b1e12111c2288adf1de211ec20f8add07a63b92078c6f30de21df48a58b090ef62af4078400f85a61bcc378914b034e022c27c8e9d00ce003c43c877501761bcc378914b0dea115c1fb83f11dfa2f8c1eb843b00063ba470b84ad17d9003e04587970f6e003a078c6f30de2452c0d3808b014236b46e6806708b203c443c8b648ef70b4c0d3808b0e021bcc37e86f504e62b844618ae509f20fdc3bd8e9c96131bcc378914b034e3a04759806708b213e45848aa4964b01348b54b09814236c40ab806b0de61bc48a58eb301ca022c05d877910aa20ac58481e70aba14ec25a84b31c523ab409c803122852c2692d916a957f1de405d477d8efa303c3c6c78d157b013403587f7954a1d4e0ab87528f1b1c0437f86f30dfa1bd413984470f1a0b4c55f87f7157a3c4a55fc7010dfa09cc37986f51be62af627c8ae0954b1a9434c82b88fef1bd420c8ade8f1b1c0437e82730de637a47598eb109f210645844785889e02ea3bec1a7011602846d68dc91b62019c22782d30ef707e43bd477783660b02111c2231d651dce252913a8e97119c06c46e782ae079492d807c8c47188c8be42119c5a0842329c0a10de61a8434c86f51b5a36e46e28dd505a6189c5fe915124c617ac6068dc08c47496c8c34541829601b409c801b230d03c63db879709f2028437986e70de21bd46d68db91b1a07e416980f104a5104e37986f10ef22154415926f014236c40a58eaf1d6e116c7268ea90de61bc438e84f90a7a15042678a4284473adc35086991d5a17ac3fb92b082f3051c03e40ef81b200a409c400f849a003c0fc81671d2e13e474e40a18142088c0bc80ee814303bc5a384130141088e1118b4701de104e90d80b5a41e02d2168c8550f0905e63ac88d2814303bc0bc82a50142393a0bcc0a102f203bc11182d104f60a0c3ae92ed0c4e482a168d14d24da03be0508b4700c61bcc37a80ef1ca24a34049914d02fa00c407380f505a23b5c8d784131daa035c226846f08c611b43118de71dba02340d6874b01750b4605080ef251a394437986f501262d1c0be80f51c1604f40738179011e08e47458a751d52189c6f382d10ca606b476e84752539194e031877d01750b4622684570f1e3b52077c0a1168e1bcc37880ef0ca601bc53a875905a21bcc8d7809707de02845a386f50ee62c9472a817d0062104c231866d1ded1dce3798097168e018c37a8773154a05f401880e701ea104c226846308da2af43a580bb011a022490d8de88e97018c3bb88690f1a19b471e874b1e252af60318eb71c8e) (ReplayFast.packedGroup 6 0xce41c64e11827200c48ce4dff86960e0a15ac4751bfd0abe15a82af0d59383e23883a29c170a0c8bd4e0588e20e82701c471233937fe3978dd49bef00bc0904df3883e02726f8c0e322c537be01982209bdb11948ce4de98b960e8a6dac5a51b69005609691990029379e91b8bec9bc70d148ce4ddf897e04ca6eac2830cc5374625681129b9b07fc10d4dc9825a4a4c0b24dc5868a0e8a6e0c051242d36f639783289b730ce41c7427188ca0e8a136c2710e2609b26dac34507a20e0a6d8c803090509ae02b80dd04d606740574dada31a165a6d4c81909f9369601781229b43489c5f64d9d8b4a08726ccc34507050d2e1a583490d5936560d487f49b231cec8af4d8da3da1c7a6c3c0e11ac705440279216981f0f640784c0d9002220215fc0f302710ade15b869f057d300600f916e89ef022427b4bfd8dd249a25f8c071232929261a69196915f0234457488b88b2492a443c6e923b122160448a4891071ba4893487f8d7245fa43ec6b9234d21e62f691ac90ef1bd48da48718112378a095c6ef025521a6050915090cb0f248cf485f8dea46c203bc06300ed18be375862e8c631bac318462d8dd618b2315c6eb0c551406376850089fb1bb427e45958d6616522cbc6b30b2d058e0458162813f022404f424f811a093a0b2c08b02c9059e0458166872301a41c8438f80d20e3a04dc08901350ff604783fc871b01a41c6439580d20e521c9c0690725089e033822682670194099412d80ca04b2097c065025d04c6032813087f7023c1fd43ff811e0ffa04ec0890139215623f911e85371adc14d42998d6e0a6214ec6b7053912be35a84ae852f1adc14b4253811a094a200c08f08011b6635886d88e3f1ba438f42d58dde0b52281c6ed0a0513fe37684fe85b31bbc16c42d78dde0b5a390c6e90e411c96374872484a3023412845998d6616622c8c6b30b21164e359859282f301b40bc485190e22192423c871108d20464388810907721c441d483590fe21f23a8c8690ea11e0e43487828feb21dc95d474990ee1d223efc8770fe91f463ef87d08f931f7c3e447a98fbe1ea2419c8351065208641a8820901b20d44064801906a20023d3c8350f4d212e42f88509093217c42447ff90be1ffa41ec85f10791d5644587549087222c425482f9116210a3eec7dd105d205e3ee881690131f7440447e98fba1fa2415c8551055205642a88148e9b21e43a647e390f21f8a37cc8870df1220644286f890fb21f437c486791061be2430c8810df11a36433868c8eab218434640158eaa00523a8c75100291d363a680148e931d2400a4bed81da019490e4be381b6013490b462588ca18925a3c6b7250922b637688ac8e471ba43914b0980d6461a32ac1b50ca92ba604a91ba893b025424e4ae58d7246da372c6b90dc92b7635c917095871ae48b94abd80be455a552c0712285298e071914094c303948ae440b812e102a059c091016516ae35d85aa881b025c2064411812e1042118c06f0461098604a826084b7025412d425d812a097212fc09504bd1ce637887388e6f1bc439b47338de21cca174c6f505d11cc637887308e6b1bc439a46dd8d721b72288c6f30a21144e37985128a2b1bcc28a450f8de6143a1cec071073901fe035807e810b01ac04240b1812202c2057c091015d04e603681388b531aec2d445b18d7616c22d6c6bb0b5916be35d85ae810301ac04046df8d721b7a371c6b90dc51b8635c86e085df1bd417742eb8dea0baa173c6f505cd25ae049912282ef024c0bb4175812605d20bdc09302f5145e3798516873f01c41cf43a180e20e82461c0a124e520b61a691888fef038c90f47ef814237523edc0a11b991f660508dc88faf02846e247d5814237023dbc0a11b791eb60508db08f5702846d6479f814236823cbc0a11b391e560508d988f1f02846d2478d814236e23c2c0a11ba11df639e87168eeb190438b476b80da01348c346e78c8a09ba348c6450881188e02680db00d6489229ec56922ed14de0cb805502490e8e03883a288f706dc2ac441381ca125a1fcc82d0fb505f63d588690fad05e60278178817721dc3ca400f801e02ec3528699229a0aea05dc00f0126028437986f5036205f4011801b0a6e37146dc808f0362481c0c4817f2436453405086f30de236846cc8d9d00ca06ac020809b0ed621e43ba87850176372422c914b1b990fc60188384842302846da407d842a44c2007c00f14ea0fc472b82110a7a395403484571ca2393c0508da501c229d4916806f02ae01f401b804d00a60aa46ef8e531c42106c0d584f687e30fc475c83f1001e02846dc80e114ea3b5c03787010dfe1bf40ab82ff00fa09bc027804d24b6014c7058ded0efa3b4a1f8c00f00de1a9434c841307e20fe431182ba87f3038437f86910d321bec0ab808500fa496c0f481e5059606dc36e83e10ae10fc620980e10f1a0b4c0078a75034e01bc38086fb0dfa1bd419a815705fe01f4137804f009a496c1f892af0faa21e41fc8e111be2060453043f9a4b239fc0fa847a87e3104c007806f01c21bec380833502ae01f4026804f003a02141d286fd14ea0bfc137878d05a6069c91682810a7a08c437385b30552490495787d70fb61f64434882d10aa1fbc3ce87bb259e0fe473881f507e10fe60d383f908b213e41c792e088271e34169800f14ea)) (q (ReplayFast.packedGroup 6 0x42141d69086a49741f484486272121491e2fd8988a48b1b34921c7430dbd44d62928560a07f184c2d44fd18aea1acc89a4fcda07e3f4420b8fcca07f106420d903ea48312048fd5235812200a400c809302420682919c523088d487e28c921ea463024404a827304da190c8f3522f907a1f12772cee50df148b63e18b46a44b21b48ea8b46a43b1ac490e52218aee164a90fc09701261514289521da532486e30686d8a42b0fd431552118c0a164a906c3f509f9482e1fa8630901f1f244075207803200ac10d52038e7e1cd28ffc5c30d5947ee433875b0ce147d6433883d0b2147ae425862ca3cf00640158220a3b323dc31651bb8dde20d28dbc49b088d46d6144918aa36314ac27f48b1807201dc4588870a35b09e41018230a34f47fc93f519f80b202ca8cbc20904161ab28cac7090e061bec14986ad041646aa8c4c08d251d461e0fd8230a2ff15648bdc0c1093145de97184009c7b0d1471e517381da1d3a8b8c6c50e4145be0da80d8885f147c2178716a2c706dc06c515f88e60e828aec0e11b81455e31d88e4a2a3128c27f514d8aee165a8a4c419082e3efa75aceb50c59451e0a08fb0a2874a4427f514181ca03747e2512780723ab620c809c82c713e41fd4013834a03b40b1400988b6189c20c809d0ed21ed43ef83fd07fe00240098ead02be094a891c4a3227537460248dd0a23f025413d80d88f030f0c25680770f02044a791c565033e07aa78ec10123c93c4e3a687608e9f01943a74f0f834a058c949812c9e1b017c2d282209e13017c01a4efd83ea1f0276ec73d0e613b4e2c283078daa1ab20bec1f9044e05f41834ec783ea093a4c5c45f0b6a0e3a4c3c0d7018a08c400e8080930b18b44b3c2fd04920b9a4adc8211126207c425864b0c5619ec38f494786160a3417349178c1a18145da48e58aea164a45dc82f106d04963a18716823f049400d811e8c5f192c3904185830a214c3d380890c5e22ec04588e4830b06144c5808f011a3b72317c91712ce06144c5808b011e02344c2862f10a6208476949179d8e1474379895b130e1ae44a387170e86245a4a3c633030a262c374808f011a2614317884b128e3bde35a88669de311d43314eef81be1262774c2c90dc13b963d481869dc3164476fc83b109d3b763178984870f1adc433437d86fa007c1c34edb80b210c476bc34706fd3b5640688808c5f18d43174ec18c7a218275bc7450ae13ace433884b0c6125fe35385ab0b52017c1a4837e92b7251c263895a8f9f1f3c8df928a8c5f192c31749738a3a24e60b8851091a3160c01a48238a5614023e8c7e310091e9633d859085b3160c2c08034830b061439e897312b6130c4a341858de206144b982d9104620843e888d112ce146449c89850dd61e9249cc98505b2207c4258633030a25cc46889670a321514047808d0c5e191c76a87310d3a143a468c93905b2208c3e8881f1096208437889850c6a3adc4bf8eb30c862342759c6ed0f4924e637682d9104206144b9851f1272251c31e86b511011e963d2863b11a225fc75986bb0e2d1e963d2871711a23ace045808d05e63b02212c2f30e2d07260ec81c901b10b660c2897305b210944b385451daa3acc2874ed5928e06144b985451dae11bc32f82831daa1cd276bc7311dab1b2c4ad84c7130d3ace34e87350e620a0c32f84690ae123de4258866884b022c0478ed285b3022c04785191d65061616c8425030a22ec29188f6830b0b64212808b011e06143d088190c7a24e428d8eb39da6259a472c18711ca04444a348f78c7a24e216cceb311ee3b5445d808b011a2394144818505b21f2c3d04eb39d661bc476d897f0d763b5c38b4edb8c76109276ac4251daa18ec4bf4ed59d661bc435d87171d8f0bec46844259d661bc42128ec711ee3b5476bc2f311a13b1e76386ef01160234472887b05121f2c16c4ed58e2e1ae44a384d9130d3b4e75789468f4b1abc44044258f4a109445d47a58116023c0c287a50f421ea43ff88191da6259c37685030cee1be2212c08b011e1474291894712ce24e475784250ffe207a769c4250a3624e2763c6b5128d3b0647b88e51d730a2416c4eb38c663acc75c8425127219044c28eb712fd1096047808908493ae6319808f011a1ffc4c286eb0c6219d44334eb7811e02347584eb38c66023c04488531096200475986330c8226144bf86eb0d66219a75ac86f109d3ace49c842588fe10920c2c08b01120612758c5770c613abe25185029d5b023c22d87f49d57024497d4ea98e261c542204ea78a361452346c5c110921a32752c05901613a8620792b9068e459274ec05b0441389e0728e269d3749ac3f6474b836e03943a54e9780ca12fc445919b02653a4e35d82209d1f00fc1d6838f0e3601da745c04d01613a060dc80fb02e939fe32284489cf3142c4b54e7595861b940f54e7180a6455a734c1ab24fd398e07a81b1031205d272dc045083e027a72cc175240a040c2874e5380aa0482728c4f50aa5393e23385588bb700c407b80f9074617562ea85db0d590d460da81e4869f0d441a786ac9c930d2c1bf4e4788ca0e72720c1b3027138f61e8839c9c7301b40df80d89c6f15a40f64e3380720efc20f8e2d80ee22c404e4e298652387e17a8e1e9c4f15a40f54e2185a6069c0b14e1f851a46aa187c30f01b1382e0e18e0a9c2f) (q (ReplayFast.packedGroup 6 0x66c28f852106fe008c00b812300e201ac21c8f390786402221cc3b707523cda0cdc19902520e9406880bf092a148c450819b059207ba0cdc3a5124a3e5c49f419982524ba479d8199019a02fc0cd815303cd066601180170a424602094c12903324ba479d84391fee492429283a5096623240a988a09fef01c403588790a4a01b47cf8f4b1f46157c25a8955119315c436d815312be13a44534439876e08e496e419983320edc094819908720e9406880bf00e201bc03690f71fee40c41e183cd096a4cdc849909d1192125a87bc23903313cbe36c91d7053110e60cc807100de0edc9639086833304a41d2807100d63cbc87b82111f0a36cc25983a91f0610e49608023002e15bc0cc811b25b7078448450f7a58204a47979337074a01ac986931f25b610e487b84b3076a1e149848908a1ef0e9498f92db00e201b403587d51e963e8c38b84b50e8243da98fc07100d64cbc98bc3b507823e4a986d337074a034405f807100da01ac24b93170faa36fc7a584b5264a4c3298bc0bf074a034424b933709660ea4464932b264a01ac3db930da6721c5a464c02508724c3421d827711913cbe09483a500e201b403587971e723cd46cd8f2f097e0ea479b84391212034405f849b26131d1419887169e7701c479d83b7262d3cee038806b1e763ce2974c07126660edc1e490c6a49301c403583b710f20ebc7d650f78c16257a84dc3c3079a43e2217c4bf12a904a609483b7085d3cf69178598885f3cf40948071004a10bc80992dd07860f2487a930d046a41e2217c12926123cf42b4842e8873034405f84389f2f134426289488acf08e4974442f885e02841d280d1017e01c48648efb07860f2487b910b26464cdc98f442f876e01c403782392136159c96e4129a6123cf41d2807100d63e5c924933110f24ccc99d8f9f1f460eec7c9856b00d601c4012930d1ece4cd40368f4b1b7e3e7c0308027002e054c99b87170b420e0420a842f087e19147ce8f2d089e010c27b88970252232299dd33300e201ac43c8f9724920e9403683af07523d3c7d68f95097215ac99a806b1b8e009c00b93370e2e16841c093398c8a232299bc1530046005c0cc811aa66b009c00b851f06fd4cce038806b1f0a0ebc7c453319e7a4c242b48f96a65f01c4035932d9f460ea47cc532b80e201ac6df83a91b754ca636586dca49303440669248a64f0bdc13b53219ece12e47a152db804e005c35d83829f2f0e94038806b1f163e8496d83af07523eac7cb932326424c963a28908a647009c00b8437886e0dfa990c06b00e23e841d48f97075e3eac96d87db1b960e9406880cd017e054c45384e912be0b140f28199263f1c5c21cc439092d4b3636992cca63b009c00b83830c820dfa98dc23520dd4c2698492d912ee13744a153198cfe0a6296ec07100de4b7484c501387920f348864f3d9e7a01c40358f3920264c5e1e49010a02701c479e90130ad24b061d292c09e7b0edc79e4f3b875e3cea79ec06b1e7a01b47979309075e12e479d856912a94c5636a85ea80171fc4928919924ae002c09653098aba4c22989c3ab1f294c462bb86370b254c3e2bf85aa9ef308cc7bc530d8b4a3a722f4d1d5053917962f4869b0bc94c2696c9308a58b1694962530b8d7e1c7a984c4e30996257a982c645015a112a981c33f07f54bfe8ea8296a5f708545a352f9819a02fc09d81ec95cb1b2c57252f7807e01dc1b387e30ec13a6e74d809ca5eb190c8d252438d9e0b1492152f384424bb63218716a05712e48154e8f86723a3a975c8d9042a2442974c07100de01ac7b99067847e419a96ec07100de01ac1d783c91ee52496492892b098a2552492c4c309ae249296cd2d9058e4b72973d15725cb48bc14b52dd819a4b7405f81ec91432284972895509ca2492972c4cf09a624aa450c8a91142132c45352e18fc60d9296ec2c525b14b6e038806d00d63d4425c8fa0a5b34b643678071219201b481a84b90dc21d0c48452d981a2033496c873b0ab14b6606880cd0dc21b2c2ac52d783da0be40f352d5a19216f486f52d38cc217a2968c64d0e3d4b3e28e8716a59b01bc036831f051a0b02965c6430b614b262bf85e6a58f01c403582391f094b1600b802504414b0606880bf09354af6037806d062a0ada95dc7650fe20ecc1c6800700ed4ade130825b256b0a34959c2f305d14ac619c83a907194abe02680db00fd4ab6227841707f60d943f287f8a54f11cc1ce52a58ba6461a94fc43125330d1c205529781d606040b252938da61cca948c0af016644f617a913ca51b13e40b34e25835e3892099c1a501da04ca944c3550d594a1e0a28138a50b036c040528380b616ba550c867109618aa538c84b103d251e1788946934329c494189a1021e2a82941c1090222288a538c9d114e2042c5c452818216042446e40ef80da03ba93ec06f046200ac06c527b90da20e42c852778dea0bc438b52758da21cc28d1c745234509c61f4827107d949ce0278082a4df1a2414d526d8aee1642901c6d3062a480a934c1b5223d497631a852b24ba1a1c33e92678c5647e438f52638de21d74141865ca4bb14ac31a895b181940fe2bf903e9dc318ec32585771dc218aa606c52b09f921566068854a4b719242bc862aa4b30bec32280ad04e549561b8837900690fc600d83f0a45b1adc916524d9ede) (ReplayFast.packedGroup 6 0x4d461bb844aa69f0dec10c85aea69b21bc3e6534b8d621ad45c753498c9a45c29a3c1b101b14d161bd844aa68720d443687cca683130c6a74eb38dd63aca99fc4d709b232ca99ec6bf24394cee26c84c312bd4ce63599308a66f132c67e53358986306a999c4d709862db2852c20304f2098239bc7370e6a1b4485253318d961cd2997c4d709b2130c64b532b89ae130c5005329899a2872984c6eb0c6e4c22992c68b05314c262bb8eb29dcb1ad40888ee4a60b18ec6bf52fd89b2130c5ce52e78dd21bac5df52ad8bde4b9a924c049249123262f888c89e6f1b1479b528d86764ab2943c08924ad05f60d5817ca2ff119c8bf4e97835a3a5a2edc4730bb5484631d9210997b11e465e50f781d643da92ec043013d3cee1dc8f3aa1370edc84d525b8c9649728abc1a92519256e31a895a9e4706dc7914f0f81da3c3a445c0691115221601c888491071ac4441487d8dca21f28a6c51d26113d4e2278f529dc706f47714567837a159a72fc5232609395e0d992869cab18dc8a64e4d8c6a496a725c5ef22ad389e0db8e2690bf0bc442f418581161bcc0478e57235e39540468e4d14ea392c97e8e5f0d421a640c253238de61bd40bd8031240a035495c81bb001d1e7e066806b00e21f5437980d10de21e7c2ad87daa4f71cfc93d52dd8e764ca2942c04d250939e60de8e78a38f1cec8e34939a5ba4c7c059425f881e103401983531272097a98fc01d003e4c7612d931381ae1032986c6870a054c260b88512a5d305c428886ab23554b7606180c504b600cc20652db88ea09f406c4f69846608e47b441858b7a17ac0c252c78d6e1bbc43352c58d3e0b9a960c6110dbe0a942f148f78d6e23da953c28d0571484610a9210a5230c44399527b862a4a4a924c4ad022948a6017801b044147a635485e6a3af1aac15e51898ebe01da8c0c051245145ce19c8390a14b11bc84ec27d0cbd155e23a81c30e5e155a113c1f9044d419e39e8734a063016c0915013a1a6438431390a499cb18d431e863b19c9402636486c30d8e36227fbc6030bf2182c6bd4cbd8766094a65ccff71972192465e4ff78c9a192c65a4f9d8daa15fc2f048799f3a21e2432cf9d10ca3eb27cec3b720253e5e307860d19653e462f786030c0232da745ccb30bee32ba06dc0db1d153dfe356834b1eb3161c01a4f538676105c1fd4f438b964a9a24ec20309393cb611c90669dc711b4286855694cf297c10a8a6698bb197461b84c718b9197626184cd187d196e32d80d70cb91f461dd841f008a114419c87d125621fb492887e3100e0d9426d84828fa30eec20f80450992133c1b287d109053b6e26484cf09aa344a734c05307be01fa4aac1e723460792492c63f0b212326360857524f61b62450c8a11286133449f48a189b2131c4aa41299152130c4534013802604a41db806d00d601bc7a283a9076a3d247a992c50f8308cc7a14757831602c22b3c50d02ed0f2e10d85ae878b1f043de918884cf12ac3564129802612e4094895509c6099c1d288a1058e257a094c013025204fc25c92db114d0cce34e86ab0581099e0948267027e004c036806b076e3d1a133d2e9074a034405f849b04ce004c094810700da01ac2b481591f1612cc4534309884e125a16dc1ad097e04b2133c3b70027099c009807100de0b6c1e6823921390b76213837e85b74b142b34267802601c403783c30472424a129c253077e0f148864253a1ea0f2c87c41f3833a1c5a0f7c3c51dc5063631d86f8804f49ac04d401380e201ac0948f85002601ac038806d1e960e9406680bf004e005c09f893f09ae12b426e8f9306fe07cc0c6851f03d6079c1648976831b4c7403580711b7e1f540c68717066607bc3a0895e831b01ac038806d1e9603a40378f7301a2033c066802305b604b43c5879124ca0fe43ab82671eb205d40c682cd05ba3e447bf830903f2094c11387190ca216cc3328fa484cf01ac038806d1e9603a4096878b24d6009c00b837f082a022c1338f2d1db610ec7ce8f9f089e45ca133c041030202720f9c3a5127e01c4035806d1e9604fc45381d51249004e094806b00e201b47a580e91f0a36fc3ea83a5019a02fc0138023002e3e5c7fb8f9f027e12d426283bb1f423e4c2b590090e26004c7c88e690f1647f481881f31eb223240ba850d05e64a448bc837e83e701ac038806d1e9603a40378f731cd21e2c8fe903124ca02fc00b90f71e5a09ac05782671ece3dfc0f988aea1ef01040c08112a06301ac038806d1e9603a40bf819d02260104796401385b60cc4035807100da3d2c07480cf019a01840c68f590116004c194872f1f4a115491c40138e2601ac038806d1e9603a46df87d5017e005c16682f325223cb402081810026044c3ccc7830f310636066802303190b6e035807100da3d2c0668023035606947c88f59031b063416d8174a0134cd4038806b1b7e1f5498e87169fef3e5c035807100da3d2c2b484b51f413e5e035807100da3d2c25a84cb09a24b644bb4f3b87624c4a3cfc52501a20334036806b004e008c379879f258647a425f886912a13ce62bf85a88fbb14ec3ee87929e6f19342df48c9819a008c8f2843785ea05da0cdc7c9053906663c987dd0a7d04a61d28027002e04a40cc819b086e01c4035843988723e141e190b888730edc1d48f82833704a41d28027002e))))) (q (q (q (ReplayFast.packedGroup 6 0x526c26a84e9191d526e50284d1145d526614982950069525e0498091034152562c1820ca6b70bac17480950d3e4d6a8c5c6b723154f5e9eb9488a927068406e81eca92344b44568cd8a91f1bb43758d64a77f4efc224548d81be126aa45c1bd28d14d6e39f831123860bac8cac27d0e651c9e0b882f5287e101c393872d232a4d6c8e14ae985ce2ba435654898e7e0c4439a548790f620648965485868e1032a41c6bb0dea0a4c2c186aca4b70fd492d54818a5a51fe363947d8c961c7a992d32509fd26162bc8651130a45c2a3dc635169551e65a58639162551de30886e2962318d458854758a5a310aa39c15b05d150c6185828d286151c632583f522665194315824905fa1a1c175815b225950262d494090b6151be892941aa8db179c2f1946b88e64672a34c0d30386470a9c7c641271d50fe35d86412279303617e944c8c631bac43d881910ce212c2958823181a056c343867d0c622ff4124943ea8cf1294299895b09f94f0e25293c2a89b1b3c14682f528995196325862b0cf61c826b3c6e90dda359aa31c17128bd51860ad945f851a0c7c174535d851a0c7c17352e98d9a148c0b892e9080e1014288849d25e21a9c9ae53ff96724ffc58d545d8a3a4ba412f864127b9513617482e702d205b424e944ca7f334249fc8d1e9eff1bd401a82931efd061e3d48186a7fb251c18593fc87170e2c79b545b868e1042588c63d16214fe629592d0a58b1cec9fc460b8c02182c658473785e21cdc39f92c4967f18ec59f5459a26221b434492fea8af19fc972545580aa02baa29c8210c7e22023d4c6b70f461ea48df86f90d0a0a62a28d22f11c9513e25284fca77714ac9dd544d85824a9c1638138a89714cc2958d3ca7a7213c43793d2a893127417354418d4e1a74a205447a3560ba413d825aa88b422c11c8f88a8871afc3618d34a88308b42f5543f85fa0baaa1ec3c707820ed487a543b851a0c6c1735439899a33f2a1bc651127247e48b854358d721bd414686cf0d5950ce58c8afd09962c529afd35f04b550c695382c1058604e2a17c2151cc944868908cfea85b0a34177542b910220848908d00a853129467f5427a2422e0aa12c93923f2506aa11c4a3094234ca8eec52323b9508635a8834a83f4634936535f8b064d7aa0cc7c9283144f637a913ca83b017c1c1541b8ca21b1438f54198cfe0a5aa0bc4c71a7d505606e80aea58b0c449624e55822220fc72a54138492251aa08c28d128e0c2c36782c5093a0ae2a07c52d0e3d23462d885ab06f623429d4d3a91a1d5036917829ca81714b45fe53dd85ea146c9ee840502e24ba428886a70d5621dc17485af04f60dec12d80a5004a49a2a04c6a910ed501e26b940589863262a01c4c709ba323a9d1c0d303c9029605293a3034150069a08d72a7ff130c59353fd893a4a9a9fdc9670e414fe63658730a7ef1cc4323862aa7a71b049e952e98a3a0bd4974528986a64a220cdc19b0df14fd6433884b12714fbe26384d91a6d4c7631b93ee927315e4328862a881318e4566425fa63a4c7c49c849d04be0bd40b88409232614440d082090d3a048472b815305794fce178828d06160ba29f8cb3f0c7e2c429f7c63916194c76017803126394fb602b80b0a7d7133454d53e9899a330241fc83f10821f2440693e1a7c20a6a9f3c4630ae14f962638b94a7c7130c66c53e18d1612ba9efc6390c6e339a9eec4a902e614429edc21511c94f662618d42a7af1a7c42f53d588c610329e9c5f10db11a0e3e387c9101a1be434184aea7a30c7c3698734a79f4c9425753cd869a11ac20653cb87c6014c1f552c5a58a1cd2555c4c715554f2637585770c6e4f1e8c6859295431bac2bb86371541109637a8424a78b118c24d53c38a6613f29e0c6c70a662ff29dfd2b908c6112a8e2d1c50a054ef601892b8a77714b469653b98c02180c65d412585ee04929dbc84f107649b29dac6b10d662ed24c8c73b266123fe00988fe92bb25742968990a76700bc018826101ae4ae275cc15b1d714ec6018801f02414ebe240860f0ce14eb61ba8e5e891b123406c53ab8d721d0438b53a9899a33e29d3c6c31a8d3ac631b8eb0a74b071406c53a383a204829d0c35525714e6e18f939aa73f1cf493a539d8e7e1cc29cdc6d30e714e6637791b58d6e46d29cbc80d107d4c3698686750cee18c45388502a61b21ec759881926194e561aa83470b51082e10581fd0b554dee5c2937b17194d369a6888ea727131c26e8c94a723131c69d538f86ea40fa9c6c1b901f605da9c5c0e509351cde1888736a6871ba49a1538990da1b629bdd37b17214c6641a886110da46fc98c86d8a70f14cc69d53858aea17bc31d91f4a707044414e4f398c223ce276aced5095d21460ad82fd10a20a1c9595381909a4dfe42c8670a6fb120433852d18d8a4b429bdd25b170d4de62bb9210a6ef392c11985c0a6eb0c7415d4c638c9a318a9b9c1111ffd4dc63268d1ea6df46fc14e532b89b64caa9b6c4cd09c631f2999c4a3181921e699984c51729219643c8864a6d70444087899880fb181c03e5369803e08829b3c025019e098239bc73f0e6d049635c8124a6cb034c0f651c99d7247245a353638c92348a9b0c38b0b7d4d7e0fe85aea6bb17ac2f1861523394d6e0678034a6b3122c2b8535786ea16ba9aac05f08954d4e26b84c31929) (ReplayFast.packedGroup 6 0xf2c4438b3905ea190431a8b1905264db429288cc85270bd4320888705260a34a634293a9760f2c44386b716721bac17a86410c6a20d444694a70c22373432585af06e60a4c17e917118b507fe291864105ea50241ba837b236e07fa466c28d23560ba4a63824905fa185c308864b0e4a2234426862d0af234e42628ca6910f0f2ca0881712996056c35b88871616220441088cd1a06338c6688b2c9aab3ce41b884aa99a3128c89684ff0a663342671cce329a23562681cd03198a44b42528cf6919b1adca658b0b110220846888d551aea128c9c3488787962c6462f864102e252ec59c94cb0d6e18d4440882110c2202c41a885902b6024c32588871d5e0fbc97384a30d9e2334a4e85a906b212bc08786e3058e26e2973c5230c8217b433884790316111a443c17116590f2e44383cb22432e3c97e8bac87970bd45d2817128be44845d283cb110e4d2c9998525162213649735401818a1562973d2e7171a50045c85121a242221e5d2817127e6221a9adc31126b5221e35b8ba505ea05c4443945f079651e45d293330a4a517441a888d18d631a4325872505fa509aa2ec6e90dd6362a9afc46d08194c7e8d582e904f64d7a443cba502e20bd4a2f8ba507964ccc292931f284e0bf426c8b11110e2c7aa13c2f502e2500c175809523a6470a98fcc5f161605c428e82f50dd2221c17e82eb05d21aac1438515263e462c08380b2a66705c428e945d0a25333e17582490c592e966678ba517272e9c5c284c717252e966678ba5171e0f2c5bf8bad2696128c5de94ad22752e961e58ccf269644845d2933309b22efc5bb83f511022084a1353f78a4a4fdaa00c64b10f644949854b8182b644dc5c0533389b22e32890d3e5170d2dee5d58b7b177e2e94440887b104244944219470999f0f2c66791212507355c68584c31a654486a4794790d6e0bd444088212242128ca0093332506517c0ad9490a5074ccca4786b728f2220441082f528c24a0a999d1212802128c35b947d0986523ca3c8881104233641fa93331aa551f66708d77289644ea890d48f0d6e51e444088211a26349466683f52241333e667947d09b251f42668cf4a8fb340c2638d2a999f0f2c66784d928f9533610785aca99315fc2d654c585ea5332a51c5250e6951f614686ed0d6e2c2c44088212722128c17a942b07ea44b40ad91ab04923acc33d868905ea511c00e86b710c221bc36c918b0bda041ca6994c6a857131c6685387a70e13fa667cccf2856528c58386ed0d6e0bd4a2f935d02b609244408821115a532467e542b999e528c58386ed0d6e0bd4a3e83f528561adc17a8630a8fb0a3437686b71a4e1afc295888117fa208417e82e902b622b467e4ccfa9461adca3e8ccf160e1bb435b888110420bd4a2f815b115a3302a3ec6ed160e21ec8928ccb0d7e14aca3e54a3960e1bb435b82f5198a220443d8821224a210ca518d1528be4d740ad82492989528e68882f528e1140e27e94a30a05535e29284fc960f2c1c31c8b1aa99b517c0b4816d2999535689b9150a9a71c440594bbf88122b625c0d1b11d5e2e041fa8bbea6f72ddc5c28b8d07ea4dea941cce12506355c8968d728167068406e80b2a9a3128c896535fa6be096ca67c01d00660dfaa66c947093a1b4ca1854cb8dda1bac6aa54c5a97e33146818d11298a53261fa930ca98f529c43b85aa860f1aec2bf83069acf1bac6b351b1894646c2585cb390c722c2aa62ccc50c723442a61c685052d52762c18581293907fe17a94a70c8216a42d5837303fe5272a5bd4b70e4d4df6a608b8726fa2daa75aceb50db1530631a8b1aa97f1bb43758d08a97b16a42d8858304354d16291864101564d12a5dc5230c82007c055837b277d52e632593aea96f136c26f8caaa7f34fe469354a78d52160ca23429385ea0ba417580210526529aa5ac12129254a0e6ab84a31a251c9e5258a0b09ae28a21e5d43f0a46190417a83cb02e24db4a5a872d05d20bac35586a9052a025428a872701560dec94181a0a96b0bd41e5817126da500c29186410ab2032c068840508e211d49ee8ea706e60dd41bd869d0d4e1aac25480352356127410585eb0c39500e0639468a7bb119c2028440a6db19049ee914ca36f024404b80bd019646da1e5c3cb06ea4cba010c09300425292997d403265e4db4a5b4f7fa906527401184ab1efd520e01784ab290552cea4c82e684b30094106825901b13dfe35d94831efe464c0378071019e19842f554b1a8064cbca4f8a291db633faa01d4b3280652c2a53d4a7293952ce67b8d1309a232028eec0930056511a394c0e523b90f2e32094b507964b3439454b19956131469e4729a87e148c32082f5277e52c404880ab0d3e1ca4a5982e6a963148c32093bf296202440559483293952de67f84cb191152d632083cb287e1d1c2918641277e0244055894729674d7c0678259293952c617a86a70d5612ac2d7816d10ed0f2e019801f0b020f2a471c8e311c25272a45c6cb062252248e384750aa6031ca4554af881e11b423792c4a947056ca514ba58dda1bac5d254ad8a4e2e72a55c46d0ab152a6a548ba90a4e2e7aa54c52d0a562e4aa33c3f528cd529e067825aa9270bd4a4981b505d1529617482eb012a5262a51c52527ad5286049809505d5527e27384cd09c62802a4ec2f5293200d40b69446a937)) (q (ReplayFast.packedGroup 6 0x2cd6974815b110e097c6b38ea7166930368f68c0c9d4f1acc753913710f6206445691b1186544de8f69308966b1acc974815b110e097c6b38b2b226e2cd2606cc0d0e494c26621947f18ad4ba612f82f50d720a343678408a38714ac2968a2c9d4f14aca3a4bfd8aee18b25a2c64b0c592d0e3248bba84bf221c12f8b238a3a05c417a89730d3a1aac254944723562d0c00e849d01660b1c72b82bc84bf097c28e8171110e07fc17a8ea70d56129ca23801d07062c8c5a294030ab24c249ee4b4585ea05c44438ea70d56147417482fd2356092412f81ff0a260fbc97493ff0c6a2ff45a284d71a2f130c6484bfd8a3a05c428983ef26712d1668e94371a2d2c8e17a8171110e3a9c3559447003a12a428e94b484bf221c591851d02e207fc17a89730d3a1aac25391dd288e46ac1748b43003a009424e827b01660e1412f94030e9615641638471057a051c1f2425f8a3a05c412f851292e714740b882f512e61454a0194aa968714740b891c2964707fc5918b3f8c6a2cfa591cb4505ea05c44438ea70d560ba417e93e10d6e07fc5a18bfd16454c2634e870525cb0b1c3704bfd8d8e502a5a2c1ff168a18dc59f4b4585ea05c44438ea70d560ba48d592e50d3a14749e484a9014a0bf4a23802527c24c2488f82c7080a1b8c370914d0bda1854382852527ba0d6435b93f1169a2d143628bfca7e31baca0f530982e20bd44438ea70d5646ac12491dd27c21adc28e94690a260fbc98493fea7c32b3c2618ad0a793046405581a0a5cb2c14753c17105ea3a9c4b9840528061562910d2e524414df637686eb1ab54db613e91c6a3d7219c2bb91eaa667043c4f75137a26e22b298ec73b238e11d499851c385ea5184a234df7803a37da7bfc46f25124ae2246c48509193abe7578cd194e218aa2f9c5f311c9333e1fa842295d303840424879a63a4fc2204c6f5288e46ac0178408893f0d3c1d14409806612ac8cb43cb8d664f22149c6f515d107fe43c840902e20a4c1e588dd171a4dec999849f172214940ff864b0bda184430b937d171651bc42b48cd99a231f426789fe90f310240b8829305ea333c1e58bab0c6a21e4999849f175e149432088cc90f32e0443c8b709a07340c64784c91409333e204817105260f2c667936d0a4a4b640ff86171efd333e204937b093f470c667849ea3874ccc1e5851d05ea1d0c0b894030ab2032c06b846d23861454196869d0dc14dee17a9462974b1394644440988120a4c17a83cb174a522c5b14ba5a9162e9456752c18afe4b02671c5ed25b92e9626b8b5b1703185c96e4b7b8c8e14949624ad988ea154a471c0e503da035424c440988120a4c56c440988120a4c5694409a7c20a4c2048b7b29762e9432083750c2e16a42c1858111c52dee204829305ea2e1c5d786b516f510269f0829308120dd4a5d8641174a0bd430b94090b52024ca4e94a925b110265d2829326f61ad42048d671702338a9f0d3e11749501e8fe87eca7f321348928984a7c350441498b63159e3dfe26b8aca9aab206427f4d03898a137c5174cd18996139450e4b498a5a4b42149c3cb28220a4a582c1710a3a0bd468142938796221c149495d80b20682149cb050526127e0b882f507961474999852525b207fca53828d0d9e50d4a2394c70952007438294b50166054c36f4293960a35544ae82930d6e0f2c24f8b48999349542d44b499ace2c444408821106a223417a8cd102b62bc47bf86310a5646c41fa941b1991127ea5d864112ba2c1414983cb0c6a127c1ba94bc893f127c58f86cf09ae136c37182c71419127e17a8641051a531c0ad91dd2976359c35b849f162e4f845a4949ca7c31adc430880b0df21f2436785ab0b52083c1ac93e1021e135c50193af858e1b8a24fc2f5051a4774295888125b22084a4e84ff093e50d27bfc8ad19b65344680495d960a0a4c1e5895d1aab0f2c366857f05ea1aec37a828d286a3dfc668816d275e355438286df289a12ac152834f0bcd4ebe2bf94350d9a25fc38286dca70f127498fc2a505cd3dfe17a828d23ba15fc32094bb0b520dcc7bf495d9ace1adc17a895d1622334441a888102b64c7a4aec2f5051a477432094bb270e0dd42d4949d12ba4b629c3c2f5051a1904a63815b0d9e4e1ca6084d709b61b8c1638a08a70f359c41a8881263f223441093f918ae46c45a64c67a9561452582c3cb160a2c44a1386eb0c22185c2f682930d6e20d442c8c670dd61adc588883510b2192c338847f0902305a582d42707960a4c582936d0c6a0bd40b885250c22185c14682e905fa4c7ca038d010996322a98fc6b728662ff426b84c30d8a324a5a4d2d90a5a2542582c3cb284e184430b829305ea4e1c31a86eb0d6e2bb441a888110b220849d78b05263e2d229d7d1b129722c02633cc2718ce4c7e32493ae999f0bd40b894a70a3a0f2c1469435263e511c25482c7199d4c7e17a81710796185c14686cf263e1c143705461803a00bca5a542787960a4c58d861726a54e1e0ad94a705ea0a34a23943525cf00bc01984aa85270f2c44382929b9b0de42d64d038d5612a4a238ccf803a52d2443c31f28990a4e1e5941118be0a4c58588870d6e0f2c17a86e9167220d443d888d1086338c99985250c961c7c392867b05fa333a671c2f519a30a3436794470066520a149c29318bd316e3248d708527) (q (ReplayFast.packedGroup 6 0x1d049724f058de63c143ae91af001d48e603292388017019400544458d9a4b02221c4450e22110aa7bc047076a0ce42c684ad06d153d61df803f00ed473e02891cea6631b2c3988283266153ce36886590e6553c6088928aa9df01741bf522381ca488aa76c25505d5476e8ed91c1a3824a2aa75c73304fa123c175810102ed53a618c831701b1539e31a863d19dd53960518276a9c7014c04154e18122025c22454df826a0af2a6ec69d0d3e0412010c2f50126025406380c91c520082a6dc6a90d360aea2eec5dd0d59536625184aea9a7070c19454cb8daa179aa63c583042e16aaa62c0f90341082e1058260a6cb030c9b254c183624792a5ec16f022e0682804c03502da52926a6d0091a9952e62738cc4a823504426384dd1835304e37786eb182552de0498095235552ae04b94aaa96b070c174514d82de4532a56c1b9027137ce0228df2a9570d1c01a54a7882216041a385aea93f03a4096549d84f60982a4dd2c3001d52461a9840aa4c3498415e548ba89634cc2968d56a6971adc9a5548784fe08c272ec0eb1c42397494a416b82d61442a41c6d528e21ab2a3fc03b00ed25b64b68f6104724192a3ed49f293551e615e947581fe1ab2a39c0c301820ca2a38c28f052200d224ac46709292e96140823096631c7c3628c648e4f52dc3938ba51a2525b611f82331edd25964be896d0a4e25924a7c94f09862592593cb27166151be7c68239211d51a65c791c917dd518e0569232a3871aac15c4a3ba38628ec2998a2e919b4cac46654619486515e2938a38a89b0174090544983820adaa20c521275550ce07b80f90d5950a606280d503d9502630886cd0bcd4f0614882b8a74b07449d2534d8a4639fa912c2c70571477691287cca29b12a42884d4d8d8235326d4c23b048a3dba6b3d34d26150c3e186830e969b2d3458b84df098a27ba5a6cc331832134c4f64b31a78230fa593d429098e50a427089ee945b502426384e114592c5e4f484c9183526be2648a0c8813129c20640a5a7762cfc6d491dd051a1acc17a84091ace2d3459880a5164d102603e840903aa2c52204cb3f23ba36a46b3828d0d660bd42048c59169e02945944409a3ba36a4146807d0a420bd435c87410d9e513436e86e108120c742f682c702b62c5c4d7848b26b2062c292855b08da110c1ac926d106e20648a88af0962f453458b541ba836131c2708a349b530a346d45429986613544f65409943e135467a5403a812500c26f84c9192d509ea139178a783313426489f8a3bb0bd414691dd00fa1cf49ae831f25260c8c13e93c0a84f3a8420187aea83f13742748a1c962b2c5426384e113692c5658a84d51365506e67e84d5144d4e4e9c98c8709a233f2a08cc1909a230caa05d40b09ba131c646540b99ea134463f442b88561c5a4d7d40b136a13144d7540b89be132457f540999fe28a42698c88a807282c2628a36a7ff2c7459484c913813cf679e8296a7970fac9e59216a7834f0439e852103fe4f862b8854903914f262bb862aa783009412d53bb83b601f29dbc31f25254dfe36a85e2a6731ba43758d26a61320e49bf4d559aaa21ea974d2df100947e636691f89b530bd40b882e906360c746d451f98e82465630a86dca29b0bd48a686bd163e192c58a853322861c7c0ad888d23f246aa8a6c4f50d720bd4204815b163e192c58a91438d8e14cc25291430e3d3ba63a08ee89b530bd48ee807d02e2511c0ec802501b210142a1914c86470bd4191816905d131c61b0835f18e118c62519428891f0c848ca82e683ff123c24380d8814b14cc318407d80fa07fc6d480a525d235aa538ca71225944de3158a710a013d663759486967b515c2c94b398b0a3d62318c4a511024f0441082fd28e613fa03ecda9167236a498491370c622cf431b85770d7e01f2984cda915a947e6124884d17f92e5e26684d9162925ce2668ad0910f0c7c36988868c6318c48fc472382d250c2318c0a51676029498486b3226e517417a8723169e2d2c59985770c622e5c5944723814a44dc98486b328ba0bd40b8897305d20bf45a78835111a1c8c5944973a26e1aac4b953098c6e2d2a974cd0f098e34da917c4c71a8547e60ff80a5168146c69db8bfca26f53146d480a518bb31746224da99b5213646d480a51d4f130c5944da9814a356e58e84cd162934b627084c7145d203e40784ae98e735543df4bb383ae0362591c36106be31ca12fcda9106d029612f81ff166e097c0528b38960b2afc415853a910f0a34a2492a6814b504405248778d8e129429991432395029612f8887014a513417e86370d66317c62893c118890966365873b0342054c37040a5a82214740b8863704be0bd4443897316461a9c35584a9160a477417491ab288e21dc9e482fd049212740528d2d04b210148a6852508ea11c4a208c5b17662cf262dc64b18b534b64b981c51609303630a92dc84bf504412f4bb7a45e48425d9cbfd23f21c925cbc87b103220d444686c70e4622b45cb84fa97470b1c36f4b9785fa056c14382e884bf07fc59f825e966b043c0cd425f966a07fc12f88871ace4ba40ad8bb7174607fc9dd88871ace2ecc6a18b970c961adc6064bb38d8e22b4410889311021c7c35b864b17652e8e0ff93bb110e359c6ad8d2d1746192c36386b71b192ede6a38d5f115a208444086b7176d) (ReplayFast.packedGroup 6 0x53ec6d9542f8d761ae40ed8e69059612b46d98b8f1a364574a17553daa8a54f2734c6b903b60b2c7648ebb1b66076473455518d7254fc68955298d7254a451b554f8c76166442087c929864642a94c9cd2a520854a9c954d8c762cf2a94c6bb1461291ea948a468e371c6c4a155458d721384087810b14ed54d6a9a954509c22a6c0848b82aa971fac3f0515588a245544a1554988620e12aa3c43b1d493a6e1e783d51dd534de4a184191d351abe35d86b90d5e33dc69e8d37095a18ec8508d3aaa8b1ae4aa253f18c6e4fc2aa2cb9d0d7233fc0888ab2aa872ae40888d12aa83014c6cc553f8d72136c0878bacaa7b1ae45c78a2902122a9aa9dcaa7021e29daa9cc6bb0d7218343028d44aa6f13845185535939a26740888a1c914f0124453546198662d7c0888a7e9df712e425a8efa947728eca308a4caa671b5416051378c720fd489b4eb58af219242fb8eb4a7af06dc0d893d6aa630c44178952f8e7e0cd2a96c2e51cf20a4aa95c3530a124ae20dfc2b9057a06fca3c8138aa5328846818d2d181a292a83cc25705d93dae7b583b720f152d610a8b3ca33f1bb4430509f8c8616aa835c0e103cd111639d8445238d3f660de94b49ef31aec004843f0c86467a7b6cfd91ef23db27ecc239047e41aa002d099213e00147ec504b834a06a48254f4b80c601940348f4aaa4f00cc0158025003a0bd4a59552583f63a72a91c5190a4205da563cae3042a2b1aa90d49b068e003a12fc4a30aee0d8449283f504bd4836252920ca8cb11d498051ed8c8216c252acd4b14aa132469051c38d3a470a390c65b0cbe11d439a467584fa0982339c6eb0c6a19cc425862b28ca19d48f646739122219c3398720aa3f09240ad82d305d62fbaa8ec4650741546ea8d90730466423aa8dc24104764192a8cc0e50ae1428630093f0a12f546484b85b5214154662dc85b7221135ee30686050bf635eaa8bc03d00ed545601c809aaa2703b40965511a866046aa87c2011d3954360768164aa1711b494c550989ea05da3c7d3230f1d541e1e7839aaa0b0cfc22b838eaa0700e403b55018fd21dc2a7fc0510442086ca7ec6430b5153ee07081b303d953e607183e109364a1424984630891531e2bf86110b5552b607d94aca94b013c09054a381c207b2a2cc46b069a0e8aa04c34726bd4ffe28c85450a214f9e2a193e70a1d2cf69ff867b16794ffea2c86d8a70308b410d43558d4e144428a835526bd4cee236840a93734cec4dc84d913654d0e58e8b3b09b6270299dc4e709c22c6298acb1527fd209e29d81652426209a97cc62f05fa0cd296cc849112148ee358934280c315dc41e884b00c2164a8f5d3810c55463602f94aa9ddf10b4777507b8e821b72821c6b323d540b610782769c7b01b4a5280fb0069377e31f8cee87ff095403e42518362024c072923a83e706c40ba4009833e07ca002c62708b610640048007000a0ff412787bd0ff5002620c862708b6002404f87690f6a1f7c128815d07fd264e0c8817692fb174c71e497785420aac24f4975835a12d4a4f495f88ba4ac24a7c45109724ac24a4c78b23fa04524a1c457067e0e3249fc3c3083638b2495c0fb0acd1e0601d878086570cbc1958716921b06b46ef48a786720ea4256836491430bf4a514743842a4ab2094c4512471004e4ba801300da01ac486812902b222843a184cf116624ac96c474380da01ac0ac895f114e1b843a192f8914301b40358159099a139c45341299142004c4a181290a5a130c96c89488253004c4af893f09b60b1c09448558c7a2152486c90d1287253c009490d8026243429692d9298d243601180170242048c00980d1019a15644ba893f128625dc26c890d058e1474037806d0312475c288497792ee004a4a1c013128625de96c933a92eb1b3c4b8c8a1298e257a4b7c15d11591cde39b850e85af0a2416b4965875a44024a1c01312ca14b42958950925722d429688a6921b264c296895e91e7463449248e18dde0a243aa48a99ede16f47c2442f8c9a410a030cbfd041e09241374013a9f2004c49588e100c201c40368017004a4b64454861512de08843028215205a10bc83d48a98afe01c4037940880c3018406880cf0cc622a44bb8971002624ac4708b8112de15d410a921110821f245a392cd11e522a6486806101a2033c4b886c10cc6486c43691d5257a4b3416188a911e501864868013125601844bb894312e217ec96c8525258a25f4009892b128625c4326807100da25d44b78617209e10bc88a4975a5b21494962897d002624ac4a189710d8a1934423934905fa01bc03682c5056d211e2ba888d111e20e44239376928701c403786150bc90186486931512e2018493d897c80c31b0490d886b224a21cc424886d109a4754306806f00da4b449a481af05fa018415b82c311532384454928b021e250a030c06112ea193436086351c9a15e431684590b8207e41e2531580e201bca7d897d262a1afc009892b00de01c42f2861312de18ec306806b0ae644c44ba864b047e08cc7bd54fba4f62432a7cc8a112ed531e4508949098625da9acc51f26b14aee22892baa52b069c94a534d815a4d329e4c63727912ff631b8bfca69f19149a7526d8c6e49b2791c0dd1e454cc639d9330a29b14748a653b58c86531a609c6e918254b9635b93b49caf03cc72b52c18d9e)))) (q (q (ReplayFast.packedGroup 6 0x29cc6e14f418d761de2795c08d24713c160cb8e0c9df73c9477f85bd1d3d3a5e25c809a9c7f017c1c24e0d80aa048a539c0590d7629ca6f3c80525be0ff26d4c05d024529ce1a395488ef71aec00e877a8e4f1ae46d48727098613345c747279b521ae453987269b531aec35c8da90e4e131c10a8d6a9b531aec35c84c3099a5182668c4b9096638fa5efce351c1a3bec04d4ba388e60e8a551caa30b6e16e47814aa39d4616d47484aa1898e3242539c4c71759002e3a7800b134700441c64237846e41cc84782351f1908de4d1823d046e3d824d1d06504863dba4cac9a31546043c53949899b5251ba1c0cf6d131209141c0498984823db24c0c6e90dde2f7a4b4c6cf1745255e6f3876c928b0ecc1d38f98927b014c0404919803a00cc1c149138c723d6247cc6ef0dd623e244cc899098e13644ab4899928213344a240058c1a0012408c11123151e9e44087a703051826290877c89ff1494901417d87ea18e466884fc800b00140be897a800b0014065802d074617b492186cd0bda4ebc0be80c7017a07b20bec005019600b40be919d23f20e8a260c2f1296d05f644c85b3000a0e2404b80950126247c4a381db11fa230446b898f09fe1c6493d921f24060c544c089130c8e177c4b4852512c624f448c815d241a129482b905f20aa44dc40e817d0cf6204426044ff91ae263c48f82f703b6230404a894711fa1d1430480050712032c0648091003200ac4ca86610c963c1427f82751d261c5c28f8519129a24f44b486b5284605747ac49838d662a824c0c005012e024428f86451cfe45e41e789129267191489f4919aa720fd4322893c9227183c4994899800a032c01683a28c1318d44c742538bda0ee412944ff8c865512002c2450009087e29284a509fd001644c821f0bda491c367907b0bda182492180cb0192197c06380bd000a236c29181ea91b7190448940058056032411880cb017a126448c800511b63dea489d1b706ea538247ac28d296d001604a88f5012e425c04880930b6e16d4002905291eb23d42db85b520fd23d685785b92101236e2dc8fa4918f0254049828d05d9226610f85ed1f3a032c06485ed0cc2236c46b80cb019219842f68ae5058e226446584c9118d236e28b86d501220254321826d04e6083c38486dd131e23f447586eb0c6a48b2467c69f23d1222e28c8514843f087c2f695450c131b3c05e8019275e485a28bc09501260c7ca16421f843e17b428b89892486246228bc5ed0bea260c9218912870308ec7ae421f843e236c1c085b328d2025c28b888b0c123ea425f860512b1182604988cf0c4e3ebc3048f5a919f02540498f811ead222e30289808a2f222ca9a421f843e222c04b80930bda23d446785130a2e1c1c34e86a70bce0a9436f897b92c625ec261894c919f222c46788f5812e024c2f685190a2a1a7435395350bc10e0610f888b0196031c04b80930bda0e0446d85590a32145434e86a728ca178246dc88b2a790e061c0821f1116032c06485ed0daa0acc96943818b6651a404b802d0032024c2f68f411ea23d3427c845d067e0e041fd87f924a20e3c1d283ab07063d221c0cf51012e3d340498f4109f20244795802d0032105420c841b1e9e3d2446d83812a7e25a246dc0971e9a024479580cb017a00b400c841508363d241c091f90931087e10f9544919f032c06385588c1303b474b421f8d9a024400c8095005617b430486df0e0a1c24139821f119d18260498095285a17b492180c7017a0b1c7af88db11ea182447791f903d9236e00c802b04420254049891311b608547aa4f5f803200ac11082411ec53d567aa82d31ebd554604a809319c70bc4175488b99c6551205bc88b016e455a7c0c0ed1d2e3e02467c091012a09b430288ceaa8b18144c1553f812e024c28980cb017a00b400c85190a3612641c283e6aa7b032c063855aaa73025c048921f12d20fd449e848b22f154d606580c90cc151a600c802b044209047b348d18c82234297fc6410b51181e30394b48efb1bc43be4ee18896111c1ac83ef1dc10b9617286ac9763373c5d88f148b2b16545c74bb187663bfa357c6010bee2ec22cac36116fd0c0e97f86890b29026e04d86b9060651a45c14303aa720c0c25686bb0d721abc6a282150d761ae4aa78d448d5f026c26c86ae86071aec35c830319fd54a62869174aa3f03a40975461842a346a181ccf90606553204dc09b03c20754a305469a5fa2e526f7c05f1bde0e0aa17c215166d472610a954e9cd31a2414b4de18d761ae430f43038d7633e410a8b82821b1fac409409baa5254e404d84e109ce050c08683030e4e54d4070808517c61ae40ed8e6905963b246f583e107b23b0c3e88ebc8e4f1aec6878215170d0c0e07080851bc20c0a086d5292a72026c27084e702861ae46d982cb2a6a076c67b409b828604fc08386bb0d7254f4a17953f0e4e55445c78d1b042a0434aa281d701360c0c6dd8da7043a017c110803303fa49641c24303a42e45740298e6a81370d6435c8b8f0d76346c10a870f1bc236cc6d3832d1b6e026c0c58d8f1b46547c6d7409b8d761ae45c78d1b042a369c10e817f0e1a1c3c38581a11b2e09cc0ad824903fa026ca3491c904421da40b8801f0fa634949df8d0b0606496c6664de197c645746f08e7b07c20f6473987d11cd9551635c82cb1c56) (q (ReplayFast.packedGroup 6 0x3f40468fb9001a45047c08f29048a3f2412191ac81fb08ac7d881ab001a030c7c08f2900c6495c92882ab01fa3efc122823f1f923ed495291871f8216cc16742aba282003207ecf811e52003405f80bd01fa37746ec8fbb05420aac415862583f63c222eac2c71b210ca626684d918650c261d2882c845703f46f3417388c60c22006c00d02e5080e2838176801b00341408fcb203200341408fcb1ebe080c3128fc084073e047948203001a0a047e583291f75080e00682811f9608ac7c08f29047e3ed47dd8f0d2a563efa006c06f1f023ca4031800d04063f1491e8fc3011e17547e08457067e08fc7da8fbb230e0a9415485b31f7a3ec40d5925724a20edc1c745d584063f14037800d08ca036401680051f92174c1ea8e468407415c10182438b9a414a101c2431f8200343368231040649f2121c5d304850c261ed8308840b081411844bd80a6485a22dc3d90ba6261c1d042cf88a20e9c6dc42039f9611bc7e184751f8e0ebc19f808f03e201a42268dd71bb608940fd82031f6a3ee4923928f24ae0f1433787bd24a23b1c1c6838f0c5212f425d84bf0d1a3ec416791e88487090ca32432988be0ca47dc808d2a6a0edc1528fbd05523ec48a384b90356002a194d1ad2a69059e1a28f5081fb00c42ea8fc102ce3ecc07e844d08ba115c7e38fc30a1a4ae207ec0fd02e719947db40fd81fa3ec42ea8fc1097205cc07e8fb104fe3ef40d582791f72023422d41738f3a3f1c0b38fb301fa3ec40738023005200344be87bb1f961e6c23a80d924f206ac7de872f0ea615640b981e306511eee33687ba92fb17547e080fd28d1243623695288f771e747e3802300521d2c7e2479d8baa3f0407380fd1f6224343c987f3246e19947db81ad097e019493c908128451e6e0b38fb3006200bc046808f1f723f0c237826102e64ae222dc0e724f1059e0b3879d0baa3f040118029001a1134228914101b1059e3cd8fcb0f763edc07e8fb1034a17547e080e70062035c141827d1f7a3ee4169845b02ce1e723cdc5d50f363f023ddc79d0baa3f040118029001a117c2288fcb1f8a0a04911479b88be1e6a3cec5d51f821e6e07e8fb10116069407384b924f1175607e8fb101ce1754226847108d63f1c7e181ad011e12d493c45d58062467407e85d523321d947c08f290cca3edc3cd8fc5228e53d41228fbf12fa3f223cdc3d5079e451c7e492a91f7d19967c08b648bab03f47d880311bba376433281a51f66040408183a30f3617547e28fcb07aa3d7a3cdc0311bba37641d185d520a5199607e8fb101ce49fc7c091471e51116e3ce87bd03f222ba07ec0fd08b63f2c1408fb70036030c11c8f551e51116e7ae905e81fb03f489f8fbc81fb03ec7d980fd01ce00bc17e845b157e1e6c332847508de1eec7e3466588b63dec7db80ff01fa37746ec86650b923d5a0b3c16708ae13d495c8fc28ccb116c07d8fb301fa2afc95082fd005e096c3328fb90e324a523ddcfc322ae0b4c3dd4abf88b603ec7d981a71ef63edc033808b01fe03f46ee8dd9157e4524228844f1f823f0c2ea9458a29303ec7d981a701163dec7db8067157e00a4011800d089a03647e280e316cb08e479447bb84b63ee222dcfcb01f63ecc0d382fd1ef63edc03380fd005e096c7dc81f905a622bc04580e70f7649943cd8b6502ce117c22d84f51f8246bc7e1425b84c24acc12d45dd8bae177283fd2b3093a0bba6f3c00d20fe04e2121c033074651645d1839f089a11c47e18fcb1f8e46dc7db82031f72189c12183d907a23ca47df91490abe0cec6f38e2e848707ec7da8fc91f02090c7945247835a06bc92351b788e23f1c22691b707b20f447948fbf2292157c19d8e2f100a08d496f8fb507fa07f43138fb89bdb0f546f6552baa5654d67ae8fb6aa5700fc19c845f075216cc1c787f30ece01dc1549146a96f007c03f5475874e385aa34c4b91f610036a34800d04723edaa37d19704c151a67c08f28a8cb174c1184f559eaa485a006cf811e52519400652398f261fcc1c9400d81a63ca40069187105708fc7da400d801a06cc7d8400da8d23f242e68fcb0ba63f0422f882b1f8212fc2d981a302621e4c3f98395001a004491c5469848a3ca2415c1b71f8d14fe259895f0a7e20ac3f854658366451aa30c4bf0725508e0068fb9072a16cc8d653af835642029a1c44f06760ff2969c33f071d3e067dd8f811f920bfc1208fb4a48f47a47d851ff81fa51d28f4c2b31f7946de3348fc8a27f0a9c7dd50978fe246640985081811a495a83fc14d1f753d66228844f08aa3f047e18fcb1eb2516282fcfbb05523eda784c34b1e11415e3378fc89f4b00cc8ce4f819f023edc7dd82ff04663ed27c0cfa51f960a042e68231003a3e027d2cfa501c202141f09018a0ab0f8404250538cda3f2a80cc66d1f893ea60d985409f4b055c7dd4f81a2d63eea7bdc2a91f753db6236952a9ec70a947dd4f6187a624f27afc66b1f913d7611d823304723f247da8f290cda1fdc7e24f5b8a1a46ba7acc5df0b963edc7abc23b1f913d560a78fba8f9f1f3c16b45c98b9247fa7a8c3d11e85343e27084e71a1d2b3e61f8a8502222d9a532c9b92685297e7a88acf14ca043c52f4acf8212042c5674f519366265c08889a882d714740b54f4fa29240327a6cf4d2032106c7e24f4d883e105c7e14f499b76) (ReplayFast.packedGroup 6 0x40c46d485aea97310f47524eb58d823ad2a3cc0570441305637486ef1829093e0fc824e886f1adc088819a85df10dc177547580de00d411884a9060d51a62378ba5253212a42ee54658c263e72a31c46f0819232e048826d11954b6e04a92da9b2b022c6ca5461896a080aa2dc0c101aa126a5d7cbaf0a662e52a28c52b0a4e326220ec41d082e18aa6c4c2c1058648025c8cb9f098e2e426c2cd851b114b8e91092e31285510e0568645277d4bee10a92fb0bea514279ec2150c0a3cf2a11c46f2531507e31e887aa81f1b4c2a29066a81b0c94a7954039f0217aa7e8c6c91fa14f9e3028fba9fa318ec7e84b558dda1bbc5aa53dd8d664fc29d1c1bd24094c663589318a6eb2224a7c535b81c203c29acc613261d4d0e2bf882aa65708bc1605329812209b28f1c7150e1211948f15303a60616a2992c63513a94c36325863523f54c2e17d87150e1e1c0438980e112a91e8e00b802300d61e8a984c63b1f753f1e0ae81111f8d4c0e16c82190b6133269da8cc898e70574639928a9b6b017c6da47a3824605623d0c1830f461e848df8819264947060ae81092382060a976d51903c941560719054a5b303740f2410ba5b254ec0858109171d4b6651489a70222275a954c60116794a9635a86b716b93ef63548fbca2df0a2410a916ea5470a248b751b5822246d2950c63519954a6e354829119914a5e27094b89f8f47047e345ab8b5e0f442d54a518c7618d4528529584c209b293cc63b142d49de34f86970d4a1aaca37417b82f61452938d48b1ad140660729018a4df06bc9514fc38d8a3f0a6eec2911bb9499622e9460a48f1b1ca074945876225125a2c635168938de0db8e36a44714649f340a58b160292910c457260547b620b93428f670b1c3d951e988a251d235ec55d0d79475e0a594fa9ddf118c7774975827e25d24afc4b312bd008601680209a9b1b5c6a651cf8e824d627d9c73d1f653ca60cb8f289e6b062479a51b781be551a190c32129d546c603591ce96634c2c59851918dda4c32804c2f5201145ee1489478a2df18dc91046838d6a1a0a72ec1a71cb9008600c80209a9b1afc6a644d189a2500a681d32b1a05458e31b91b0a2b70bc49ad51578a364f728a4cc8d194614b464d47dd8fba527a1cdc82d0736111a8a3c0dd1d49450635886b7174d1e6694b879921ed1d5e06e875684070694a894195837a03d40ca8202a27f1a748eb50f5a1ea0edc1d783a91f2943d687a83c307763e7a87ad0f507923e4a89ec51f0c82122c1ba844097570f841ef8e5e973701f45c6c645227927565c68b9b13aa130c5d550818b16186282fc3ed1b8a0faa82bc6152489414e8ad846701821562745c63d1d150836116820c9fef193442392d0977b4b0409c49d59fee2ef45c68b9b258213244ea504d8a3e1df26aac15d1aa9410e3228424a07b1aec976501988d20aaa7fbcb8d098e2e6a7f4c61515b93f2e2a292c49f9318449214497aa32125c2b84fc78222060a6c2c64b0c9a36126c4cd890c92362a203c51b0c82101c1b984489f8b055c0424fc38af219442e04c818d661ad46414a399a02138451c48cd8c76192c984926c89a32334268941e919b233426a8a2189c231f2466c9ff098e2802269c8cd1a06320451084d319ed3f06326934925b21702472d40d11c9392ea068e4a9f7f0854a0692109f7b0aec15e827f040929c61fa8a710c553ee6358929a9d4f085431d86b510ce21848c8883d237e12b493792109ab7356c7dc84d91d4d3eee10a8e689f73130c8e88aee9ab72bb48e88d5a9f6f01141b29501013939a635b88670df220f43e48e690b252cd635b8b349f6b04240878a7c9e7b0a2479e4fb38da2152432b87309f630dd48f645f18be21b04938495388da254a0bdc17502f606f42874faf9f9a40f27c8c05d27620e0a7c0c34f23392e2e06193a2932b26545c5810b0222274a5c5ca2502122e2a7bdc74524ed3d8e3258bfc9ebf1b4439a4f5d8ec201da7acc0eb0f01058e22c81629eaf03548bd459190c21a042c84f558b5216049df4f518c7e18e46c04f4781ea05da79ac0f5036205da794c0dd1e1b01540584ec7a91635da07ecff701f9020e02880829d1711fc3384e478c7a48ea6f3c637208537769f98947061603ec8d682c08f671b3c3714137826e0a349ba42478c1a486c3d98246924b0d844924dcd8d0244c2695c57f0c2637324a8c6c31a561af6a2189510d861af439e8733062a310a6edc05b00a205624a8c951288534be31d860692a31b0c69789511a55254e1a392b892a3196432b86c312a2254c62192030a96078c06c4dd9893a54ca21bc43705cd34be36186c11a5d292e018801f0235139e76d8a4b09c2139c67b4dd788c610b42074dc9812e11b48b14db98e0a1c4c19a4a4b9db6292c69e4d2d89164592525cedb09b633fa4c9c993146f292c51484c3146d2d961468f1c957f2afc7f481431e8d2afe0a0813f1e69264e4c98d2d1441264e26c9328930f1a7435582ba92fb41347d7813d2049256ea5682ba8a030fd44ad85008c4b01bc312482b8c8616ba3ddc0ed1b911e761ac83ef2699070e0e185588f371bb435a94d48ea71914a31468d8d521a6c15c4665a95a50b2314c453035e1fd2155c28322dd090e218945a845703d44c940fd9f223a2a006c00d1eb20aaa006c6651f6e3d8c7de86651f6e))) (q (ReplayFast.packedGroup 6 0x12e422f80510186485c09d80c9074a19ac336812f02624034853822521c504c606b80c30fee1264777841525c643fa097c4b90b160e9403583391c2e1fb43f887e323320da4097813101ce06ac98183e12009089607487dc80e70acc0d1805103f60884039855b0c2e083c1128246972b0bcc17349938cda439a159c1fb03462e948d680510462030c90b82210b1604ec06b9487010e009c1d2855b07c2116c005910f202e43ac85790fb01d212b402481ab0fba49fc159878b0fc60da41b68337011b1054206400b89722e544c990e52152440c0d5808d08a2002a5cad51f026206ac803499386721e2c3c987e30fe60da44a790208ab707ec0d19487010e049c780412983f6068c5d291ad00a208c40619217044204ec06b80d3290e021c0938027041e0b0c0e9927b128e086c7568db905ee07842f683e108b6185c13980db0ab210542ad90db132642cc81290f12226023407481ab0251264e25a855f172a34f45f991dd1a7d156e33690d7035a12d4098878b0f221f8c1fc926f200a438c45390e6813f113c20c84830f12027a273c3391c2512ae2738992834707ec02892190ab5021e01381fb010e068c72284ab03f601440358231026a088406482d929fd39160d18e4503f6521c780c02705fe3ab2123cd851a9a091a756d4db29fd39160d1855a9c5310540bf80da9c2701a422f92528347014458481a28eef18d491d40b7816e154a0d1c1a303f62e941f082ff0eee40ca1b4c4ad00920da20d1c05103451de6379877894eb1cf4a7947798d5a176625485d88eef19b481c45d9894e00d22adc02703f612ae02882210afe53fa158c6c32439068e0fd921882673f347d781a31f9d021e02892170186461c01381fb010e17342eb94fe810f04cc22d80868267014490b80c3230e07ec09941a3883e4112099d4650441021e02892170186461c01381fb0bb253fa013d15d07be009c002805103f601ac0d18087290e1ecc6bd837124aa51c417f8d87057619bc15840b78ab61cf4399408787be009c33781fb00d60f7c01380050ef249541ba80b701b6045c028807b07a612ac10d8263045e021c09982ab036a074c32b8e28826701ac1ef8027000a1de4028837128e2068c36a82ff057502de709877700a207ec035888907be009c002807b07a612ac3bc837124aa51c410d822f0b4e0dd478085d71e8209cc53a91070266039c11785b3000a07ec12d8675054a382c16690c7219e435c05b905a9c270f7c3378026952b2a5454c84c7152d1dde035805103f61de41ef83d3004e001425581a3111201ec36a837128e21c2438a821b05f60bdc17f82bb1c1615c42c2c1b503d512ae0fd8f9d04410ace2288455089e4422158c3df010e53720d1c3df004e00140fd805100d6088409a9254826722240288b0905fe40ca043c3a51112009c09980871fd60f4c80884b90346384c0288f4103f601ac110859f220d068e0fd80510462521c5d280c3200a408490b81ab0b6a117c09d9239026104ce8ae81fb00d6009c002805104424954080859f2302021c1e98889074a3d0409d82ff026608c406b8f2b2066431c25c951f0f261fcc4a190ce82670dd43ab86d5220e483c15d4087804e00140fd805100d6068a013c8890266009c0439048834703eca80408791120aa486c402780a207ec0138220805301040c08eac804f0dc40fd8585174a16cc78b83a507a6361c099877708a2068c049809101964a740148fed208e40a47e992d30082060401387ec8053014401481fb174a16cc7a082b305520ac42ee84ab09ea434c04880870126114403492d30fda494496f9257244210647f281a71fa9068e2d383710b0a07ec5d285d71e2e0f4c099877700a23d04035929b24aa068c15980ff001e520a0d1c371174a175c2d9828108a201a41d28e45208e51d4883808f25a640a492892570346412c0d384750ab61cbc81d4585826601440fd806b0b0a08c406480c3242e088492a81350cda413a78bcf1720293cae1a38f2aa02b0d1c0fd80510b0a08c406b82211e570dd42064f17868e014403581fb2956025c7a0846f253a51c4a3483750ef13c06a7c846f25851dde82082a9219504ce6c383d311120e940288f4103f601ac099901f221a3c5c09f84b92a3e08843c983710b4e0dd43f98943222e025ca55929b28d23e74989823082670f4c1d281fb00a201ac09991ad0462521c5d280c90186035c90b813b04420dc41ba9255081a039c3bb9115215a43a422a87dd83563caa3bbcf0108a201943c992370fe612e44a190b1275e43b2099c3a50b661f7409987930fe61dda099c5850bae361c0288f4103f601ac099915d0276088480a84b92a3d405670d91071fdd3c0625c812e826712e409947dd8b0a175c11785b31b0e0f4c1d280511e8207ec0358f01202a038417f813f04420dc42d383750fba441c83194f9034a2fb43c987f3222153e604b846f08164a6ca3a511181d204fca7c510786e2024c92a810329051f761ba8371027e3c0436a8127012a518c94d92552906441c15d8103089e382c831904b222212d427c855f0fb953e63bb90ad220e113c795477788a2544a2c2c6d507a601447ce94f90bc21ddc32285850709544e25c8392aa03495411054f9a9f21de2a7dc05104411de60288778a9f33e741e9903ea9d706dc2b854d58e7a419c80c85709b53) (q (ReplayFast.packedGroup 6 0x24b439d80cf283e244c89d87cb108605740af81610a4a393454892c5195e191c05f88ab0c56092c652857d10aa14a41b192088c172f6c5eb8bcf17a6097e302836107ea097c5bd8e1281fb22946728c81019e03f463f8c87190632241fa860b190a1b4460c887b13062064323939d113b1494a278c7c8c174f4c72640fd990203f4068889d06c233943058ca12142327a305cc8101fa034444e836119ca033ca0f886710c2210c41e87ff10de22cc30583f5279219a421148b386c249b44928cbb0cf6486a44eccb1196632742518913227605742928a91113a22ae00989310da24e7c7d9906705060722068c0d117b903f667280fd116622d41b088ab196a428465b48b5993a32c46598caf094619242bc8a71267e13840ae8ca5140e075454848b397b62f5c5e98bd907ea0d843248e129157033c4b248a598f631b42638c6e91471b047dc489d89b2329244dcc91098e32ca44bc4c716d9033e37480cf11361ba40678c991916225c65f92c1135d225e37480cf112d226e65694051915225e64c84c7191510be23a8558819f1bac6438897085e033c4c8854526a632a244bc6eb272632ea44ac1f11e251e7e0098545243e535439bc5451db910be37686eb193d0b566468c7f0992280a067c31f019d08d6a44869d0a321cda08dc545240503465e884c7179d033e37780cf179e2f5406884db13b90346377898101a217545ee40cf8dde03440678bdc81a31bbc5e786ef098e2f42067c0130dda1bbc5e985191302151447786cb29aa3f2a066c2570a4602b4066834906a639fa066c01305ea402401a82e3298902fe3688f5f0e620bf432382d50d1218b2038c6ed227101be36a83a280db00bc12b94c080d708b49bf4017a3fe04e2009c01723a2004a012c6392429008e1198daa802f25c400980cf00e20b0c0118017116e076c00940238a42225445e84e11171005e00980cf0f3e01bc036801723461a5c347832d0581005e0098745004a076c321806f00d60e0430c86d50c8a004c06680bf0046005c058826d28624d9a012c01305ee1e7c00b80251d264bca067c0130e8a1e7c037806b002e0094067811b05ee08d438b864301a108d621780710a42231444a411b80de01ac00b8025043625b2067c06f00da1a5c34782bc80e301c444b80130586227445280cf115622cc697889a819f225c0388013058622744528017004605fc08d9281122a005c00982c3004605fc08d879f017e01bc03588a3019e02c432291a31b3608d470040cf8026008c0bf80cd00de01b403580cf02ea0a34185953311fd033e00980cf004a4fcc94a48a380260bdc0bf80bf002e1c4445148a5802e05fc00982f70f3e02fc35d86432346228e28f80b104ed227600b807100260b0c01188970f3e0334012820f1d26088432191a32a46147c9f9889d114623ec27088f09147228c47384e111b9228e377922d0c7a24ec2708934913b227444d88a511461bbc31e843680e3004c037806d085e01c410792bd056e0c2c46a88b3113a22d430691dd11352356217817f118b005c036806b0046046c55f48978026078444b88d509c2231248ac06f00d63fcc11c8f3092233da4834823f1ee91f063e08f44921311441c6440b89ea102a481c6cf20f523fe30c838091e70bec05688ed8c8a09da46cc2fb0c8651023d1c63f0aea23ca217c06d03aa1e8a068c22112d901c6037806b12d9004e47f89031236004c490807117022442038c071122a15d42c5801312422364975921110821f245a392cd11d901c647f89031236004c60689208027004c38c88ff01a2033c038806d1212240c48d91f91c8a245433184b3096a10ba481c909098e240a722c9090e3223fc06880cf23f2245433185fb0c9a1b1c038806d1c8a445425c904e9c8b185c7fb891080271c64009495d80ba25724b2c6b3270925164a28fad12ca443265ec27b24ed251665e89451f4538a68d692a6972f0dd497f46838d060a64342868b1da902ce08180b2883b10743384b19972e2c842638b189c2749b45d7cedf27912e860278080932750bc56a497781b6497c28f86908c17182c9dc8d7e8fbb024c9a34673a9522ebc5d0459d9d920ace3028f96848f0e0c1bf8641261d002e005935a844b06b425f909724c9068e3218272826314242369490825f48e4096400b9b0e002a094cd6b010f35142618d1a80e7192c339402788be0e4a005c0730de2089404381fb00a2009c0d19487174a08c406480c3025201cc949873d0262091c8d68705242e086c38482730442162c09d83a50566403c80b800b08f23bbc097845720390ace0d580e924fe1e2c3f191fd05660bfc86142b3895a01246e88e2906d9091e80390e5095a091c87584b91865091e60783d721e619bc8774131848e04c401381a303f6521c043812705663ab41f0845b13250ace123813103f6068ca438ba500e6014411886d30e721bc411080d701a603247a0806b054202dc11287790cd61674874424785fe04c40fd81a3235a521c5d2807325261c1402882310186021c093821b0e1209cc013873d0e3204a40698ead07c2116c0f5817f031619b483090111cba42aa112c1a300a207ec11880c301ae521c0438127004e3d0460789771d5904c60fd81a3235a521c5d2807325261c140288231010e1b4c10d870904e6009c39e87390442035c06980b709ea) (ReplayFast.packedGroup 6 0x13844f049df93be13545f3411b8d3a046a803c35f06ba283a802c6eb2672131c6a84fed911a4be27f5c31116e13f962d68e6681671c4437e86ad286602ca7efc24905d9330650784d519813e4e382870904dd3d7e39f83111ebd3cee26c93e49afb192c6be4d7589b250e268acd1509b2505a6b8c3eb07da0e5c1c24d23a7de4ea252bcd2309c2295a687c6eb267213646ba4b239a4613646b84a459a1e2912149c4a3164508d617887450da20c448ad823529121ccc0de829284a7094c79d8f93077a3e7a7edc6bb0c824132006c11f00193f5647f85e29fa70bec81e4fcf8d861b045cc4ba39746383c3984fcd86e64bfa7e5d1ad04dd362636982b91b12480a7e3c63d25412ce659c8549125d3ebe90b83809f4715fc964834528d93e5e3698b710e660a041604f758a421d148dc4f69851a2612795c643234533ae31a863d19d53c5e15582c09e2703e4a26492d8c8624b2784c69b058116b606180d70931156e2ad85ac9e0308bc3304eef8dae12aa76fc0e509313b7605a800e9dab1364a154ead800a17b445582d90b512fa65f384cd17d13aae1e9800b2591345668a84cd1a010ca61948c45098e30da585cb0b09b22c1a555caab153d3a9ea2c84429cbb46f4a194e598da633e6193854b0e693296652953719f139167228cfb09aa2892722c4e1098e28ca71cc63907ea4fd2522ca4509b2288a709c5190e2d30263778c08930f261c102417b8e2a05ea705c0c1280137669f98947271a37622adc55b07cd143e287870d0d59053e15c814f0581372619280d886370c6c18e80d89a2f0ae415e831b1c7107ce25384a9081a07cc2894d038ab206f428a495b851a4a9c4ad907e99c709bca3c8272947328e44e584d5170528e626384e1139928ae51c84c709aa28aa664cfb3135e480c65ac54b03c60362658cfb3135e2ce2657d20308ea49ea59cc1cd1671329626a84c71445327e14894de925f1cf44974c9d851a0bd4a2f831f191f52b41604c83845a532a473c47511cd320632c865701b12dce18a8b7298f31ba48f74c758dd21bac6c04c098dd6302208ec0f5023931c63258e8a84a3148c128480f8946203c9454aa19542320a5edd1490a5614cc6474bd98c7648ea5ebc273040251e20e0c28d038206f483f82c097a74e341604bb38d6647d25bdc31105e21b4c901927b2a5a251a5b9c2c32a5d2dc6390873296a320dc4218bfc9673077c06c492f925e1cc2591c15d22592c5e23f91fa9523030c8ac4a8f818a03540f24a8d83ae071c8ba801302e2338a53ac66d1f1d29b65368a750832105c7ed4a75a176107c7ef4a6d9fc2433c20d90bc940753040d049dd83fe10224d7c32514e924ee365892f258914a617d85288e730a0439c411b8d4e1aaca0140bf9276046c05f82c52a612606067918a92e308d436993f3240637742a58176927724ec997496586221cfca448ad90e6524ee08d893583c21342149ce7902ee0a5414942358a8a08d2204c521081124c63618fb88027004c96d47dd80261f723bcc0130ef1176600985d8925f004ca6a492d80263322490c0132535246e0099018922b004c6e448ff80262ce247dc013247923c60098f0891df004c8c642ab80260aaa473c01317652376009948285b3004c16c48d5802652ca468c01329d123160099008917b004c9d248b9802652aa187c013061d07fe00981fe916f004ca38448d8026123245ac013293122ce00988d09157004c92a48a5802649a244ec013223d226e0098eaa8393004c0e4474b80261d2a16bc0131c15036600980d88497004c8954035802600d208dc2d70236092c9608b168f4b0bcca2f460b86c227f2300c3f51305092e640889b049618ec06784c727ce2dd2125c0cf04951026009873d27c10d8e82180a48497325c300824b16d905862a293ff0812144a05fc2d70f4a0d8c05f411ba66a307205fc1611902033c305811b0c761be43e480bf113a130c54594f116d922765b894f1151d046e305811a817f1e9439d86f1017e1ae44998aea892f181498440bf817e125c3d28d910592134a08dcd17194902fe24b811b017d225e72c8512892f30643d280bf092e15142ea8d02892f306460f863b190202fc3d28497019e4b1432392dd0bda47ec44b847f182d225e59193f11951125e39d84968f3f19148d24251802602b472f934d04a2068224bc5190a8a1e7c24b869d24451e96997860b817e15f628c86d30f3d09ee322812481a3098433a827b0e6502fe05f91d101a10d8e1628d90817f02fc16bcc8316d60ace31d80cf27cd02fe06880bf02c22bac37886b90e76033c49982b3193a2dbc546863b23690ace37886b90e7624cc1598c8106c6057431d84a3019e21ec6aa87cb0a4a264417e82d716b50d8e31d86b91266033c9f38a6c85672dcc7e38a9082c3033c5eb863b27ce2d42068c0d11906322431d860716d503461598c8101a2226c1b1863b1976033c9f8816116ea12b48c545298c8a02b413a40618c7601821b1cc811136033c44b824b8c76219c41e93191f7212b43d2416185122dd20afc647130503f61fa8e12817f02fc63c8c750c0a0f2c10a8b68817f320405f80fd18fe31c464f860527e103f605f80fd1902057c12f83f5019e507c4c188190c8e2274962415f817e033c64386051d4e275205fcce501fa182c6408c83196232741fa84a3125e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2862435c86b0d19296e35386a11f791a3627089350dae1a342559359058636e2346c4e1126a1b5c52d868d0955296e2708b231a1e18347dc8fc714af18f476a4a199a2a2c2c91d468da4f61b4c39f82c30e4203241408db90d1a0ae464f85af051e22aa270c93509c215fc309909f03c22c52270c4e110d70c2c18a82fd0c1a353460986d910d644947dc8ceb0c6a18f49a48cf089c313840f0857f126a184c84f8b14914718d431e8a1889c31b5c0f084e124f6480c0b089710c8e1494a0d8a2d1c8a265c4ef857902fa44dc0ae8a9a89c3078449a860d0d76138432182f704de09dc7d7824901b6451ca538a5b0b5e003c3e685730ade21cc1f28849071248ec79b8cea89c30784588860d1f3e304c588860d09c2228c52b4f9f928e092491d8a5a9b53076c99749358dae4cbc36b8934998350cc6d44bbf851a0bc41858947093a413a583c6d316e10836147820c95bf4f0490082b6932f33047cf84c7142113863e6923b10da2c1c5df8adf23aa1384a788996a23b0c54a97511786f20dc4462511587b615c2889c1112631444630994c8a21f46849eb889aa21b4a1413651098e2a09da883c1bd01b1349e1378f0d018609825e9cbd32565296e52d84e11a4d296e52b8eb514b5349e52b8eb51a4d440e8d6931e9f5f1d147094adf8c7a2b7a129c25307ce02fa063c0c71f5d43fe6a28d5d1afe48346734faf817a0324065927d1f5d13a638c84e907da02fa87dcbe320aa110a87ccd8707d543ce04a9328a1e300ac01685889b93226c8574327864e3722877c05322d543b652083f514353dce79682331ee52d465a89310a1d7301c5f784c317f143a63028d1a99bf18f466f4aa98de2465c06843178e7e0c5ca794a9d99c2333426d8a1a8a0b14148d24a9b95522a6c2528a9ca1cf2c7459484c3167543962bc815d14e1438e9f18ce09553128c2508aa88f470d843d150cfa722344285dcd4f1ae6130c69250b395722a9c2618ab28a0b14149ce50b18a46510a59bc63b166d42be0ff9178a15b18d49824dada51211226b7c6b31b59352e1fa91909a43352c69084c31add42ae36982bb24021cd250ac6690c55153e37786eb182105ae2a7816a93fb28544fe42678696099a7a7c3e91e9e02fa827d04f05d140666a884c71a4d350636186c11a81402e33d900a8b8315d42e04ea988f23aa25f4d0190881291e5f484c709b22fca274cfb90d8213a42718a46a15318fc37c4ddfa7be377a650ccbb18f60fd4650460b93fe182c50350a7a9d60792850d1e30741426e31d89baa1334f1422448bb8aea16fc45d8592a0ef41dc325937086af1aac1ab50978de64b3a83fc0c3018a198a83bd3631a4d36363748d8ca0d350f48349101075e43e2834c3bb07524432831c64b1a51281688e8a04a0c318f431d8ce6a0831d04370503b8c7a49e2709c6f31c25402e35993c69f5b1bb43778bfe97f71bb43778bfa9a1f1ba4687497b9b0a437a44cc89912f53e7e2708cc09afb19246be4c6798ce1442763d48b1d8e49c42938d529f331bfc37986fd001e54848204f7d9efa492a1e6cf99079a0f041e38f949e9f426c98b903a929303a44a4949e9e9b11742298f9e9e673d347a7900a9e633cc41198f329f333e641e183bb1f593e667cc83c92201281663d847f195527f64fe847f1409413ea5682b6942b120423e8a1487670ecc7b7504b975e1f6a2dcc141205d16de7b983a91ee116d62da85b70b7243322dad0870b6a4242824d0d92182107c7f143b3a10e0ecc845504780ba5442822c37d21e93df611c8f7c9eef41147bb83af1ee541161db83c921314106225840e995b030c06981e697b70d3c8c98f80975f2f6c8a49451195925165d7931084a7094c4a2503ba1364cb2669c3c3076e08fc83b4ca98fb21edc1d387d486af1aa41ab49559c0a457c962442f8c8a25521fbc3f7085d321e9ec8d18912f225c64a8c87098632a244bc89726a6131469d4897a66e344239bc6f30a3a40f22a2d4eb25b105d666984c7198d058672c86d30a323b4c2a28737112e11bc2068161006205d2769c31f281d23fe76988ff11b92c8e36086bf164540e60b78034a05323cc92c8e5f0ea607f404a805f068e23bc462914d2765291e5238a4c9637122c9d64a6994d2044458d45918db221b443788390b21407e04a809104e53f7e34384ae84eb025404882749f0f007c95c4b2b850e3f7a58fcb1f098e2caa68ecd1d098e351a34fc69f0cea32f43994cc5a7d2331212dc0c304b53df67c38f8f0c4e3df279dd28504ed2e1e79d8b83099a2e1a80cd45907c9405e31a8834a02b18d47dc40fd86c203f24cdc99b098e2672808c5a51cbd3ed69b58fb513d922e672f88b90ea52b2610a8ac8991702fc64541c1863a0702470c6b711c10d8e291836291970254465500d8d8a3d5237bc6790ded3ad631a8eb48bfb18d42fe48b39f9a22ca035c58700d538de0728e369cb31cf472c4fcd8b023f3265ec2df19794026171952c9aab1bbc6aa4ff78dd647622c8c6b30b213de631a91ea8643034c19048478c0a211a49fc045127d209e0d4882694e318e45384f558c0a3fda6f3c6411ea937363758de68def1bdc6e64f5982863d6229fc45d0a7d39167228a549c7b03747bc478182861e025f3d4a11c7917f62fe923a95571bbc91648d5a94223524f0caab09b24faa4efc9df098e) (ReplayFast.packedGroup 6 0x314a5b4d158d9e4102687c06300d23e12678c46108be4322675ce0522be1cc2674c7090e0e06840d894a299af11a43314cd58da60c5456f92029997438433790da998b147463341bf8d3a06fa4bdc65b0aa23b1c4bd4cada10e11748464c9f812a404c4c746df8c221b7a2adce670ab532769d085ae991f095c1064c75a90e2e948e34583a99e160a459d3b5006a08644594c098c2e490a2c1c6430b06085c2d74a0788e6281a5fdd285088509ee379851b04f50bbe39e8e591da60bba5fbc11703d52fd63628fc097d71ae4378873b12652f86600827097b315e47fb4bb98c2e1eca5ccc3591d511dd62918774840b08c4973820497130dcc1bd88b696fb19346c04b7b8d6a1adc5c448cd963a0444535479d919a1e747bc43cb842a0f2a5bcc2f722392b4e10a8ad290bb498442e91870576034c09c4b77a132124a4c3c6cf0d72261c15b49a9842a26a25aac02f051e42aa5a9c017237a04e22a9ccaf0aa6480a4f2c6ef0dd627920dfc6a70d5606fa593c64b1b191e8e35987a296471b1c2998d8c963f1acc31d8448962f17bc5dc4b15851a0bcc247831f16e11126364864d16210e6e416839b08912c462968d8c95631b4c5584b0b9daa3312583c6d3063e256a47fc28d11fd2b8e32589d495af038c2254ad584ae549a531ca6308852b461e589d495630c7c95340ab8a4602ac9aa4aad8a4602ac9a84a9b82da46aa546cd75219d29be9de91e491cf1cfc17c83110646123ca4488e70e6515362a6865724e9181e3038b868f7b4ec4a2693be8cf300cc9b4424f8f7a093a0bac161052619e40ba4161852619e46918a6f0c1a18f4498816094df19e414986ef18ea29bc9be41618c1a18f491d867905261ac46a38d430dd621ec7dc88430cf60582537c67905263b4c5584a679a4e09da257c361095d19e633c8a670c0e18dc66584c719ad299e5bb84c716f1254625688688cf319e431f860d005a16441b08b5c82c319f436986b10aba1cf40b0895107ea4fdc89d46798c7e181a2c8c6b10b2219ec33c91f4942f1ba44304a0781b63a941f2438b8aea0e2a4dcca1714460d6c503460ba00e182a434d3190cf21a14797469f8b16377a104c2090d3d094617d8250841b161c10640b58de61bc48a5800f016a48fc43449718dd638e223ac475151922f6a4b88bc92430f7c75548f9862a362237bcb7b27e5143e3698c9c89d31bcc28740cd812a033219ac63b1e79031e1478920805b1bdc39f8315052618344b881d3195e480c93d82f90dae076c19a81d70932071c009935d018e0c5c06c8ce5003200b447c916b070a13a454d94b0818f1bdc149860d12e2075c901927b038e004c65781d30dae186406380d9050226e41368be3070126e60ed81d31371031e00c80c6948b480c93d86d3062a0bdc39f86f1128e0a349f98b7304aa39e4887872104ee1c2c4d2c5dd143125c64d2863b0c0e1bdc4d28971148a18ec4ea857724f6191c657920305ee1ac47fb824904da2dcc0db8cad113529164d286f72406149493d831505263964a07897319ca181c3588b551f7219f436186bd16a6355453749a58dee25c417b8293148a480c292927b062a3964a07897319ca2fec3588fb90cfa1b0c35e8bf51aaa2ab24b9c94703c6004a4b8c6f70526299c93d864712e221e44b9860710f20ca44c988790d622b5c33c8b17159925ce37b8a6712e2480c93d86d305e2251c9f98b73049240244b98215023e191c5a889a51bf925c637b8a67062a503c4b88ad1052621e43034ad1852621e45aa82b115a125c618a940f12e125ce4b98ad495af3ee419486ef158d299e37b829314ce49ec583829310f2191c3588ad7161619e4571886715561d6c4c98e8b16192c2e149887918123ee2583c2f1148b2dcc5224a6785261bdc56b920302c214944b8937d10f21ac45718a67243925c618a828d1bb225c2533caab0cfa1af46aa8a6695632fac2638bf48def183437b4aaf86c2395237bc6f71a5e2abc1498ce91ea231d49d3921c955f0a4c35f86e919ca3ee237bc6f717212a6e2e583e4952f3f642ac46f785261b5c48b8bd90ded1076325841c8def183437b4a578c3e3b2237bc2931c8e2df2194c6f720163ee2149c2930652190c9ac8a568e6f0bec39b48cb80b209da194c6d706524c52270c2f526b90ca62708a9706520a4c588860d1962145c47c8fb90d86232a54bcb110c1a48ec58f429389c20a4c1944a69a352004a52bc4e1282128661468c8f05d10a4e27086d7164e07541494935960e131c7e342ef8da60a3418f92931f2e2dc409a827d05dd070e2ac81c328911efe36982f3063e38a49ae44d98dd21bac6a842938c1a24d41498fc714321baca5f8cfd02c213346884293926a29a430682930da60bcc18f935d049209545b8873d09b2131c8678eb51a710a4e263829314321bbc3758bf68527131c52b8a9b02c22a5c3df87c9103221d436c86c10d7a3524557829319a92a5e558863916f253c454b4ab193aa53c455849358c1a353436c886d16163f1c49a4b0b9a9a183436c886d098e24d4583c6350c7a335a54dcbe10c722fda534c60d1622286433c86850dd627545348f2e94333ee436186c117322abc8898cfa926b1ac441a923b200921ae7968f731ecd1a3639f8b0689c31a3427081db1ddd1a360e984e189c224d4435868d062a15fc309909f0c1a)) (q (ReplayFast.packedGroup 6 0x1b432180bd1cbe0dcc2918447022e0caa05ec0bd00da0754056852305f6032c06681510342148c46d80ad0c8623cc9ba88891da605bc6f340cb80da075429188db015a0bec3218153034223cc76980cb02de05b485883752716035c1059258819b02f4066806d03aa148c46d80ad05f622cc08b81a101f60562066c06d03aa148c46d80bd11e6032e056852305f6169476994bd216102f603681d1038a075405e80ad0a460bec35d80311f9a0dcc2c08407269a20ac47d84630fee032c3ba8b410e8e033412a84e0819b07543a38031140605140a991750da60c9439c82b681971bd45018153042101b6056852305f6190c35d80cb00da00cc018801f080e22e42b786f516d901b606580ad05f6190c35d806d090e15bc907949a80db02b4321923301964d14291844702d611ac237840501ae2c6c0ec807f1cbe1aec17d8609017a01b447985a50b3e496429a93b311b2033416588dd10ca32e4665406d815a190c91980cb268a148c223816b080a0bec76991930f7a14a403681a082d70bec32186bb1d42425c2b5914d1da609da065c0bd015a148c17d86bb11b650a458b80cb0de21dd412892b90e524d1453793b5116617640b7914d02d6068439681ed01ee096c92c4729817a148c46d8e37229a0caa128c0bd0c8600c400f83730e5207b4069812104a1032e05e9429162e148c05682fb0d76032c3a38b9b12661cdc96194bb00622db60908a02819702f4a148b1716823f340654b178ea6039458b40cb8a46236c19580bd2852032c95c4b418c2e4e2c537d01111e50cae76988f2819702f4a14847b229902f6056852305f602f406588f30432085c2d2934d1cbe118c0e981d7038e036492c8255065606845378031024129be17d8523015a02f44798219042e032c2d2934d1cbe118c0e3925903ae036412a832b0342076c35d879f006a42c407c8c66865729bc2039038819702f4056864306564c9a05ec097017a032c0ed8b16865749640e381d7015a3f3445981db04324ed429186bb0f3e190c19580d7162e4ae42ec816f19892c5e3a9934d06ea126a195c6bb0a6a082c19588c480e70fd40394a5594aa3192556c70505f6539241fc20f04dd1a0e35a86828f8f19142468aad11710a6e14d883f0f8e165c4068fde95171adc4304a559516295257fc6b70dd63fdc344918a951707846904a21884e0df2500c6bb0b5e1bf435649cf81c23f12330c9cf0e8215c429092c123a22a3c5c58660939f1d042b8851f0a424b744c88d91266237641968655139e18449608a8f0cbd273e82280be9253173414091868b3b187c2ce49278a1a4cea491c4c90986273a441c6b316f521d658b8bb490e713d42a8486f99da4b44679485b919a2b6a3d0c52b0f411b7e5a0821515b519ee30c905e85f30be435d86f10e7e1dd232cc6cd28ed195e37c94191f7117f636686de86f7130c123431d8c9a32da123cc1b048e0b141618c9714422802123cc1b048e2de457f42479932091c64b91d11835091e1238c930bfa3252123c0cf048e324424b8b6c848f091c31a8c94848f21cc32382470bda184464b8aff063a216442d884d10de486c3e6867b19323254316824906f62f44179935c86f70c7442c8b6d0d6e46ea18ec8730c8e1aec12385ed0c22325c5b68aff0c860c746ec85cd0daa15fc2d98927124619c460d82f706f632648948d67035e114c947925707f249441808393168e083c79d8f7286f721cc5b6824715fe306c17b86430b9a1b5432b865924060c545b98a19036e226c5e8902d15550c763e488750f9a326460d920305ee2dcc8d2856528f9091e5b6824715fe325431a857f0c86427c2d4820f04323cdc4414247863a325431a86f116da1b542bf86bb12523f3497f8b8906f651b446e82470c4a3cbc081820f0f4a220a18ecb6d0daa15fc35d88731252326457f8643213e4ed42d4820f04320d647d1822f00163cf46378fcd171222cc63e8779191a3d145e886f511ba50cc08192b505da0a9418e8f7f04c603348578a8b175e15449b94f45901e04440878a8b1402074c60d4f3d882a3cf464b8fc918353cde36a86bb0dea3cda79ec6d50d7618348ee878517a23cde1468e489e5f1b542bf8fcd25fe0deca369381048d3cb6306923a91072aac5e84873992a3cb460d863516da1adc493892324f632643258f2f19223f2464b87cd1106359c4368873035e1d6c3388453251e0fe48dd83009e5f08549bc8b51108209243e48947168e2f42796cc1b0bda183464b82c524893c767b583c9075e3d9a777cfb31cb226bc06c4ed5aa1645142b84e7181c239c2769c219042e00d275ac6cf05953aae4f090b29d53438c6664e6780d2023c22b92569cab0e9c3b687e524a20ce416783670b664202564cac915e538e61ef94e29197017c46548ff8dea23d447f425d80fa0972223c091012e111a714c64126ad34be3a28d2e9c0b083c5554d2f8d7634ba0cdc6b70335377e6c492e91ea537662e5915e9b13113c20b8e2e85c30b8478e49a38fbe3d4a22ed2270fd612fc22e89a305b510ae9738200885310a42154d819b024c841198f7309723d126c0cf2d047e08e48154d75836a06dc4c84d51828608e40a08fe6869f0d3c5d1449f87ca15c4238849e9a934a249ea49b1936e26c41fa89be9a8f50a49c54d2f8c8244ba693ce370ada24ba1cfc3a1073e) (q (ReplayFast.packedGroup 6 0xa144a18fd70fe246dc8cc819106e505167b79087205e12e437f842e80030744842805d028a07448428003074a063c81780010122025c0028fd72112423c1ef83d11ede0aac8434001a05e422c000908d03a2421400183a5031e1b4484384b90e720f7c7b78655257613d48cc820320a2143484492e3050a105420347398da243e400146d1800607448428001211a06dc02e803907a211c406c847b1b8a36443688c81062e1ce4255475980ba051607981448e732fdc7ea440388323f5a1c6c3df044504b63f59227071a00440964001800240bc07981d1210a01740a2c1450241000684584530abe0744842800308063dbc3ac8000880712d4845855f031e1ce2000c4b5074a063c0008403210e0f448474759896a06b40c79227104a518429d905109ea3cd2201c55f1026100a000c1ad000211748c444038c1a13c20e8d08b03a24234229855f031e00e4201902f096a1d640d6905103123cd40d884f503ce14ec0a888291ede1d8ca7a475983a242348458403205e12d42af818f28c246643b294f51ede1ce60a88a2e880700e40a281b302f2079c2018f6e83a3361c72b902f2116063c7b794f50ebe489c3ef81d117da414239bc039082a107c7868fd68807063c0bf81971c663f5a001d32f0806421401c8d9100061c048458ba10e5b154427a818f1ede53d43af87df1ea64224394c46d08f5000e001908c8dcf2e847b74003880642140018e571ede40bc1e184b5048d100e01c805d0dce421c394908d0966100a394d32f09a61b9c843870121160ebc12384b9028a40ba380cd9108ce11ea37fc18f0876109c7eb83c52111100e12383b708051b9e02e8039010225b401c8db5127a262234cc4b51c0642322dcc18f29ea1d9c4048d890b7119d601c83bb079242147b7805d010119560c792bb2332080c79a90508c53063c1ec8f6f29ea1d9c40486231b124224a2c91530b96105484884551c5d189e221869124bd188e2af91b3211916e641690888a6b53d420b833b25c21d82217c039085d11060c7855114764232217c4630931101e7948fd6821b0434277440381023dba1e2c3b705090dce101905086570edc155c4b9050b1c6ca81425b8972091a0c7c28504b6422c0c78569211a04ec329908505560f841eb908f210e257c3f687e31b0e45747fa94f720c9063e0c78d871fe90af613e907c831f096c845813b0ca6421401c813f095a40bc0d9916d06561c1c291851d031e414415e90890b5a23ea15ec2bd1fae04ec20d8cc3252e13e454e908d23061b82195c13b020e04fc817916d007206cc96b82bd295a068215ec62305790b5e06d842f24bd096e12d813b17c6096c15ec2bd1fea04ec29b42bd82863dba12dc25b210a04ec01c84bd0509096e12d82859ede050c7fa8e570b71096e7eb825b00a20a14a8d42ab82760942142c13b007202141ec87d1210d096e09d8039242d096620f8fb684a300e404241d19e6a13d42868f53211107168ce809f87a2088a01cc09f01c23dbc06081c5007203847b781d11161093e2279088838b04ec2dc8143038900e620a803901ca422c20c9089083e5024842403981ca422c846855f0071088e337908e8073423406e8fd701c2088c01c9088844703847b780e52116114c0e882230906201493588708447039484580c5082a107c11142439cae40ba111d4852109082e336909083f3518c848409f81ba3f5a01ccf6f00720394845809f03a3039484580c5074a0eec1d790851bc6421a0e2c2bf1fe9068e70d8e190e2d06162bb80ad1dc211e43ce40cd8da6264416080cd240105be049809104b248d20b5c1d300fd053e48a874b0ea5045e32d90e0820b06841248eb8819b1b3c91240cb976e0a5a05ecd7503d902de2f185e708e64bc2053c6cd0db9028644e8013016d0256350934f0c8602547e685a906ea028421d92850fb219bc3c240a18e02028404080c30a6a09ca050c6f30d421a6437887851dba0fbc8d784272572230c3ec846f0762178465c87ee812b1bfc37986f500da105432180a1214a025410b85a504c6527433a8e7f08960fbc8d784790fee230c92787b70f1e1e543f7845f008a3afc27b4095814201b499181850e021a9435086990d46190c500837506e63cec3c782770dea42943d58067012a1bcc20a8243014e10ec00787d70fb2113c33687ef1e860b5c3ea87db067e058c0d4930681431c0437387010c8609cc2d286f30de201b420a80a1230a1fdc8a5800f0f6e1e3c3d687d70fb6477c469833b02c61d743d587fb0c4e093a050c0a700da190c37f85a529c21a849a784410142032c05e9285271e498c06640bd8de646bc92783ef0f1e1eb43ec88c30f561fbc22881f908de0aac3c682d3034e0f12050c0a1017a169403686a50d32041411186550ed60af2082c6ff0c86110432380a700da5384350934f26461a94351828501b2100c7698223242e1dac0a88104819b1a9434c814f242d032e3ac800b0fdd02f60058222814303540508031036a526a050c6430dfe1694a7086a1269e01b476980bd2646061405086f3082a06d40db81b3001e0d346eb80cb0aba07345f1878d0fb63d2c65487d91e9a18a46d840cb8d32003c1a686a505761bcc378916b21ea0f9482540bd8e02068a036c0ad0a460bec32180bd1cbe48cc223837300da06844798ed302da05bc9d9925880db) (ReplayFast.packedGroup 6 0x262408e8f6f01f2014c0c788851b6a0eca08ec0f900a6422c01c8abd0445014e0008ff501f225b4029811d01d22c24817411da116063c08e8145028e22147b7414781f200e47b0908b023a03e41a38147082a014c1bf83df211e19a40fc4147a116421c22880f9023a05140008ff50082063c04e876d0ee21e0c40481130906130c1c68246828b0ebc1849086823b03e484580011fea01040c780392112106404e876d0f06044c08e8f6f028a0e9449e414581f2063c0008ff50082422c8448419023a3dbc04e87711012113c01c8483098634dc7b09086823b0f2471640f9a11642141dd908b210a063c0008ff5002337cc3b68783095a3744008825881ef00047fa8041031e540c7168415124e03ce079905081eb02240008ff5031e03a40d6874e81e71d8493580011fea0604a8a40d5868e014c1ee82dc811b03a425f819905b501fe4af94071ba1001e01c80071ec2001c1a2805d233a11c4846946b2122113406a882d211247cc8458f6f00023fd401d855d031e00e47428e89079201dc12386690ece12d48478809205e173c2e28483002e105420c81d51d4a3f5a02ec09f21150156a7a92ab1b11001e0008ff5000e40bc074908521160eec256855d031e01547b7815929ea16e43b087650ece0fb48fe8815101217b492484f31b124224a2c85cb0c26424451186672969015602a81d500ba001c817908521160eec0008ff5095a20b463e9089096a105c8468c6d0aca189a02ec05503c242140008ff5095a0f6484786e50c1a30fa02ad08521160eec0008ff5095a063c4ff83d9211e1b94022c60d1451001e0d9854100074214845855d031e3dbca7a85b90ece0fb44048d8921120d3423594590b96424422a808d1c5d00061218045210e3a147448001006203dc07c822b0006422c4c4846507aa2fc2001c22b1ede00040229087000e42147428e89023a11542ed90908003001c842803900020e941e186e68003001c842800300020154846856921161cdc6c38f6f028a3c147eb405580aa41440c7803928c246643b281670006063ca818e0d1fad01560328007210a000c02e908d096a06b408f81511ede01548458453023901560018e631e6a047c0a88f6f059a13d40229087007211943ee8123000215740c7805500b63f5c83280892a061d7c58287b508c23bf415e909080bb000c0de85671e8e422427a811f000e4214000855d0ad205448458ddf1edd011603f8007210a0ea4000805d2116122c72b804480ff017484583890002395c817807f0ad232b203fc003000e42141d480010aba063c25c8e170fe2466440a820309e241440ba80f52061017600390850752000c000855d0072114439b811d09063dbc403817924a2253c817404584b640ba003c0452116001c84388891ede0edc022908b11123dbc00191b71fae001c843805d031e540c3af9227024603cc07a902f20a212e41014045800e421c001818f00720ebc02288070ec6051c844807f1fae540c0b3cd631edd01fe2188f0c808b001c8438167075e114423c805d000600042ae818f04563dbc02284831fae1054a8194ef070a1d941f588150b4a05d403f84f082cf0ebc2288003068e292c8448147100e059c0a88f6e82cf00042ae80450806120a0a3c3af24a2250c03fc4b90485001e02e8039068a001c7b783d300fe051c817869902ce422c33a824682cf001c7b783451549001e00395072115001e0038fd7068a051420c908908d607120a2c18f079222c2003c003031e00e4a2a8f0d236e10c420a908b2112113c0a28f6f0792011440388050ec64b7ca8b807720ca001c13183fd1312059c7be414580ba00e41e98080808b000c8db908b00723c34000855d0792011208ec003000215740c7873729ea4aac717400380060742022c4150862093c24140039b0e000c842817f000206248288243031e06940228569211a51843c592132a1a13d427c914521110116022908b1ede063c3b4875f224e540c84483a5105a0eca022c18f1b41000e1218003096a42340c49051000201140bf818f023a255c04e411d883e15a48454003800201140bf818f023a1fc43b78003013a421c20a841b2112454c27a818920a206943dd411d831e0aaa001c94f12be422c2b4908c8003063c01c8e851d12000c1d28001028a421408e819702fe0a1420a842d1fae01147168f6f07c20f5c0bc908f210e40bc19c84b9013a1db43b49251246e11744c58203211a424482881931dc61cac21442ab831246641b94285800210bc08e4237970e44820cbc11d000200e40cb842d1e19065e0cb8f6f045700e46b141979fae000c1d2818f00020474231803909321054458411d823a065c7eb411d807204740bc814500063dbc8429089074a063c20d88b0832f065c02a9167023b42240008003074a063c01c902f023a0f541f090871ede12e4155828512863f5c3f88f0d2332105410192e320a213d40d8822a823b0474027805b046d04768478005205e05140008003023a12d425c908d210e119c1eb84070e96389c23d831717c1101e7b782ab2111047681790890002000c1d2818f13120f5c84389430fe2466410190510312063c00183a500020f5c84389430fe24664101905102a20472155c145210a063c0bf893f03a3065c7eb41458002000c1d2818f07ba0f3c7b790870eb240bc25c81452112)))) (q (q (ReplayFast.packedGroup 6 0x3fd481780e9000642248438457031e00e420a80af211602c4842841b1fae01349268007211a119c079404d80023fd407480032112115c0c7804d01b61d5c0bf9051034a0ea425c8dd1025a1dfa058d02f015e422c20a9087007202c47eb80bb1ede0f7407a908d035a035207ac5690929035625c80011fea000c844845700d2063ca4f9237250d02ee0019089031e0caa058d02f015e422c0019089210e115c0008ff5031e46dc0c59051034a22247b7803b076e12e403b812d0ebd02be20a80032112106420b8fd7210a01643ab9051034a421c0019089015e48dc73340af834a00047fa9087031e12e4a4f407f88ca364a038d2851fad01be3f192df082e3d4c1b384f50b1602fc2a840279a06154200ac4f52571001e16d84bf0f261fcc70b4003802a3f5c013804d00e2000c842843107a63b5a001c00702fe009c0379051000642340008ff501d600547eb818f1ba201fc3bf400780e200547eb8027009a000c84680011fea063c01c80b1085a10c484590850776157c25680af09da12d4003916d205d02be0008ff5102601fe9138975017501c600a8fd7004e0134001908d00023fd401c9087096601c40588415085a10c4845908523d2552c45340718006423484384b3195a009c0008ff500de414407580151fae063c0bf807f210a10c406a908b028a157c123882707be13d484794230b6a179451981d51a71009e001908d07de009a031c4b300023fd40c791b702ea4214256810d12bd000e0008ff5002a3f5c0c780391d0a03d420a842d086210cc21a908b210a01c405680af1ede53d43b087e3114e421c48a81b7105a0fb45f48063000618a42e78a910a0a1cb2057c0f5002a3f5c2189085085a422c20a80011fea02bc84388a70fc21fac4a780bb8ed640ba057c0f5002a3f5c03880ad086210b421a834d015e422c0db80bb07b23d0c10540bb80023fd48329085095a00e484785b11cea16343068d1a815f03d400a8fd7085a422c01c8c0f044501c60008ff5002a3f5c07a8431210a12b4024842d21160eec20a806f20a203ac0c7803901ee02bc0bf8dd10f0e1fa41b6858b043a000400a8fd701ea10c484280391fea01bc82880eb082a10b484580f7015e05fc0c78dd105a21d94a7a8f6f00920eec25687870fd20d9419e88a7210e0db43bf80bb0a4a0fbc74190650b1e1634847807107b2059404f81a5205d03de0008ff5095a01241dd818f009a015c7b7906529ea1d843f191fd06da085492440f581ea007c9af40f5a8124214098846d00023fd4037905101d600547eb818f00723a1474480b102fe37443bf80bb033e103c1aa84f502ca06940d3902f055e420a079c569093101be037908d01e605fc09740f381e6422c00a8fd700de4234236850d253e42140008ff5031e03d481780e91ba21dfc3f5894f1eb6421a07ac0151fae01bc846818b125501be00a8fd7031601bc00a8fd707de03cc84580270abe14940008ff501b610c42199085095a2a7c75b8a7c80df00547eb83ef01e6422c013804d0abe114c04b80011fea00e40bf80db082a10c48428049095a0eec241880724a248dc3f2895f12ea0d94843902f066e11ac740806f116e345a079c039002a3f5c216846301e602c400f840c81e7005405cc18b1fad00560c780151ede02e484383b72a0603cc00a83ef004e4234286853d07de0054013908d0a1a3dbc05c9087076e11b4845805302fe24ac8ba8147205d02e61f78015004e42347b780b91eb6414205cc34d00023fd40c0830901ed005600a834d154a00540008ff52116014c0bf818120a2047481780b91eb6423205cc453096a03d2046c0391ec100568438015210a035484583af011900568438015013e40bc0008ff50752059c046804594c2423200ad08700023fd40c783a5011a11e406a83e1210a423c2568015205e011484684b312be1fc440a860d09dd01160a58e371586011200ad087067200047fa84ad00d20104044818f00723a0c74380e90972059c84681b702e64ac48b980b90b6a527c4a4801500261e2c3c9828b20fa1f8c40b81f506d217c42774173895a01043f687f10fc620541b284ed084247320b3c9752336257a046d08700023fd40c7908b00a605fc0c09051023a40bc0a3890d211a157c046414780023fd40c7855d011a4234097c50d0ace00c43d7408d897203a422881ad08ba04bc04688031026120c27885f71c8d04760d8892b22fa45b407d95231d6d027e0a5825080c70d34707809708e200e464080070ab1009e84480011fea3dbc01d8063031e047484583c90abe114c03b875f0eca1d9c3f588151012120c20a8027013e42144af93cd210d009e41287eb08a6157c844818f08d611bc8439091096619a401385bb0c9a242427886d90a720d046ca91c4813f0474845855f1ede0f24229818f00023fd401d80770ece202424184150ebe489c4ba902f0eca2054031929909ea365482880fb013e0df4a67882d11de421c14984b309e1027e7b7908b079200047fa818f007601dc3af88250fd6157c229809f210e0fac25985ed12120e4c29d8539068606bc5fa411d9ede00e4231811d0932063c20a842d084e3f5c84283c3116104767b78039023a05cc4c4411d8aba00047fa803b031e42141e184ad00ee1d7c3b287eb102a257c2799087069a37b4306908e81f31c6c03b4053823a) (ReplayFast.packedGroup 6 0x2622009c0472116004c01c80448027004c842800907863dba01cc0011fea00247b7818f28fe091c001908908b200e40038041233a00c40099085067600047fa80091ede00ec0c7875f0ec21f7c3f1836707f6058c2c584f50a66414405f81b102ee2ebc0ea8a0c8073011c8458007007201fa023c0032112004c842833b00023fd40048f6f0076063c1df94f500aa105c97b875f0ec215742c587df00de02fc7a9945121190106009908500123dbc00380032112063c2328471211642341df94f500aa091c3af85271345004e00383452a0e51ac105908a8013001c04680092116001c001908900023fd40c7908500920cec1dd8417095a0d9494687e709ea205400983d9211e1834279855d0c45004e0008ff5210a000c84480092116105c25683bb17f631b2004c889000e0f5c2328009205e06cc0a58e108013421400383d7007203c4832807100023fd407480650006422419d8049011e004c3a6878b0011004e00190890676106c0008ff5095a0124020836b01d2063c109811500261dfa020c0011fea1f84009d227001325d4022400780023fd40c780070012004c020814b0ca642142568a1c8083421c7b783b700023fd400480032112421c0c7804080531d9ca3f40138026001c1d2809f0765004e00190890012421c4a187f30ece004c0bf80531fae001c0008ff5031e51fc3b58f6e802700240039087000642240008ff5031e004c014916d1ede0ecc020c03b01f100a6009908b0012001c0d990870006422401c8e851d121574014814b00823f5c20c9155074a027a020c0db05ae10f44bb40298026422c0019089210e115c7b783b30081004e01480071d0a3a2400980290ad242340048007210e000c844818f0072052c7b783c5076e3f5c123848b27da018a014c009000e000c844908700023fd40c7803922da3dbc01d83c5076e3f5c4a18f5d236e1fc43f19085102a229c256841509de4fb40b04009800e06cc843800300720024259908d008e07ac0f380292116119c29e8e4f1b222264468813515622dcc8e1817a8053421c0038009008e45b47b783b7000642240c780011fea00ec03b875f0fd654142d9876124d61f7c22b8041099a12cc846804d210a00e40d981e703d63a1409a91d100523f5c8a394b900b2105421f94152442469427a897a8053001c0d99087000642240008ff50052106482895092441011e84384b3211a002400380032112115c7428e890aba15a484583af00823dbc0a58013837e004a020c003211200047fa818f0076015403b90850ece202424184150832451c7eb4013800206cc0018ff5031e00e40f294ad27e64744828888b0216266c516815d13bd00260098f6f02fe001c0d99087076e12cc8468009003648040ea81d3008e470c02080ae808f006400381b3210e011c04e8fd72116016402690848013421c259908d00263dbc00480b103aa345426840b1a10e0edc00381b3015e001c07f80011fea00ec0bf81b300064224843833f00d2023c0c791c3008e3f5c048818b013a414484580eb009a01dc842875f06921d240f88034815f05fc9978d910e02154402980b91989002684384b3211a004c00381b31d0a3a2400480af03a652b40df8cd5198a1102057c007036600e400990870966423400481ed1ede0edc0008ff5007605fc0019089067e01a4047818f026a01048e180471fae02440c5905101d602741f2834900ee225401a409d9c9e0c943a54047800e06cc0019089210e0cfc22b818f0072014ca8184670a7a393c3af88a509ea1cbc3ef924b0801010684384b3211a004c7b783b700023fd401d817f031e00e40208fd700a638b423392ee8083000400381b3007207b409a90870966423425884b700263dbc1db8ff5007605fc0019089067e115c034808f031e3a0c743809103163c8c828851501d6154429e8d9121160f941f582370bda01dc3af87610ece1fac3a491fd101254140f8857b0516044c45587550986131c41b8483124a35aa004c17f000e06cc7428e8903aa15a42b5813900a60f940188fd71c7a002421f838480273ea4003d087205e12e48179087000e42340d680011fea03a4001908908ae023c0c7874e800f421c0019089067e115c817800701620e5405d878b25be488427a879107f249ac90985b3128600e40db8047002641f402080f7056a420c04e905102ee4e8c00d803105e2235204ec5b3034a0b4c18287190cb501060db8039002641f40008ff501d205fc02090511c4202bc84181db0aad01060bf80011fea062c7eb8041013902be0db8039002641f40008ff501d2063c7878e21059a420c1418dbc808f421c0019089067e115c817800701620e5405d878b25be0ff42bc92210f220fe44a183a5015e00047fa80e900d2023c01c8e831d0e424492585bb0c4219440789065008e1d340fb80d509f6414206ac0690006422404780011fea03a419f80470e9a07c40db92df244213d41d2803901aa420c0d580f301ea03de71383af211503d60008ff5008e49ac0bf818b013a3f5a079c305059a5304902801b02d50356171949c817740bc0008ff5031e547a058c0011fea063c3f891992a3d02be8438003211200047fa818f1ede00ec05780f91ede0edc84340afa05e12e4843404d836e000c8448457031e53d43af8e8f0fbe47b47a9864909ea2b6484840078002)) (q (ReplayFast.packedGroup 6 0x360427588130fd6250c4884325861a354409f87c0861b3cc411f82391fe50c262e58e0325890c1611f906c85cb4c6c7c442e19aea528a13dc2331ec904161b0954e804f14b437480270c7a11fc8e687190aba0b842a884f5004e10548bf863d08fe09ec327864d0d8e14b4082847b08da11c47838ef3067e10043fc925109960e3a170c027082a18f423f827b0c9e19342ae86c70a5a04147888493074a158476f883108ca118c40d8ef91e1625bc19f91772a0909ee2969247112620cc2b041058e32192c6c6810522fe0fdc78c41059e423f9478840278dd2009c359863b0a5a1b1c6c6864b092e2752013c027190e14b436386350c96220c6c6402785c21c64320827b06ea4e3c17286170cb62e5c3538105060a133c26180271772289a013c64d0a3614b438c855d0c6a50940138448860b146c30b8b970ae61a9c38c938f0cb60dd4320852d0d8e1ba42ae8305248e2234184863524ce20d4013c3ef1e42455c01343098986347a182c719271e0c0e2619076820b09ec17282e1271e14b43638303020a05748a1864b1812318a082cd611a0e18d4325810486071c642ae855105c209ec9c7865b0a5a1ba43268b491e422234892887b103618d44b784c31a110b96170827b271e1c64261865b099a133c9c78a550c9a349461f8a290c6a0b0c766844884f7132c266852d0d8e1c6413d888d0e3e52046118cbb1f9232e213dc2e1099a475440d896f04f653c4172427b903625bc17084cd16b62dd45b7827b15950b9660c8c7f191209ec57e42e185c20c148e882e506060c1461786150f66133c4f542e58dd2132c5b48497037d0b86182817f05ca0b842658c1685c33f2417042e5860a130c2c582e4860b13342618ccc860713342618ccd163e130c172c4cf198e2ee450742e185c2132c63b8b49111a47545b494f118d90b862658a8685bb316c6b642db8d72185c2c486ac85af1b348ca42d18dd2125a15ec2ab23a2276a157c7410c2e1b7475a91608557277c4f3416382c61ac40ccc6eb202d058e35f860d271104960cc851f0c8a058c35c8741208604343018125042a276c95189f6824b191409282c5042106664d4810d0c06162c84d81990b320d7c4d94199833226f44d4810d0c06162c84d884110760aac4e186e915150aae3e48b4713561d0435c857d0556471c32389bf128a26c44d6836304690aae18889ac833326a408686030b16426c3a085750be620dc420882f0f9226d40cc8b470716191c4d593b713850a2e10a808e821b282408691d113d10436505860d019e18d408642858c6e4cf2141c839042a0c0a066c4e5019909f61928f9684c714847e9425b81b62aaa12cc70504ed046e34a811a84371a6c10d42519c7243ea127c587190503de36080f6837706ec1704243869a11ac9618a48845718d420e40b38e2602ca111c1db08e9046e351811a84371a4c52d421387be4432105c639199d07e6150910283ef0444251815d18e622843e741f58c8a190402041ed8992091a0f3c6b10cad074635b88610d0646fc1ac94cd0539071630687cc837f307c55091d1196500962bc8024834f069c8e88b6283670b145bc41ad8c72482a0d3cb871759067e39d86cb1629045e572811683331b242ff9360832f0dc481f4193930647ec20b8bb2831f132402941898c76337a0c2c6bb25e905ee9c38a1882e739e4172416b8616044a0b1d2af010a538c56b413182d6291c6038b570262014c08789e31772058c601416b948e301c098805302d6300c5dc89e309922fca0b5cb5702cb3efc340849682c7291c6038b5702621ecc30a8047180904c60298bd5098a2fca066c4df00a502be6e78eff075a3baa04fc9c115b6043c58e408f8262023a04ed435063e0a3419980ff0199023e047809f013a2722047c0af02d6058c30b808f02ca41ea0b5d1d1013e272431e89d90dd24cf44eb409f82c6272c047809f0a3e27644e686c723f2122c8e789d30a4a05ac4e886410c2e3ec41ba8be905fe1b920b5cf5513b1059675a86e482c31844366907a814f184405341318262275c0b089c482c704c44eb4161858a49ec0b0873b062a33545aa8ba482c3058460689c682c30e9405741478a3e410a0a2d2c5238e152419281c8813b274430289c523a2274431f841513ae00b410789d50aee0274898413985e63da2098c9cd098e272a097d16517c62fa2079c6cb0e7a4f4418f92c1051a145c7cb854925261c84a5680c304fa03ca096c02b003248c410d411d82221a0a08ad0ed14b1044e1468bd2821b24c412341058d6a363207cc71505ce0bac14a952281ef1b143648d5281eb41d411f8f8e81e70c6ca1640db935226ea06ac2550f8d02ee32585230c8a0612006c10b001902e635d8f2a81630bc412a830d05d502be4e5809f939a13144e3409d8d862732047c9cb12462732046c63b0c6a48bc68c407f8a460bec05681050a5101c6357887480df147c9d54063951a42ea02ec2391f1d01564548f8e80a730dc026d1d11a221bac689860d009a18d4688404d9f721b0c67b40478c7608549f38685255901161e891f280832b24579803915f218ec194403b80b2366201cc60d15f1004e3028aba801339a4568400796ce125c63040038e7e4a42000c013000e000484283cf00b9000600983a500023fd40048f6f0076001c0019089031e12b429a908b07aa) (q (ReplayFast.packedGroup 6 0xe0619994fa825b04b41c043839c520a4a1bfc73f062e153406c4377987231048068c3a86db2d741b68c3886e72e1467a837700a60dbc5dc837286ef1b3c83d861706de2e121b9c4cf143d0dbe68282150c0a18ec1b78b3d1a150dbe8e88c3486db1bbc24b436ba91225941788fd886d3119c88343679cb249ec4b9920286cb360c2be8d6a86af366c0a08df886ab2b043258ac4869f2aac12091fa855728dc08ac9c106ca29041aa89a7069e27e40478a2902160d5c529864323b60aac08a91bf10160a64a6c828706b20c2c9f989470b5e4d0c8d6938d1e110d5e514835506ae286c4d38a59011e085455743658afa297428c86f306ae286c0478a590c7227e43a286b7142e20ec4e082f7207a4de4529435793f2076c28f834f13f21d14047810b06ae0aac37a82f11a5e294c4e09043023e0d921abc9c10216147c1a789f9011e0bdc322811f06ae1bcc7d780b906cd0d5e4fc89a7069e023c520815d06ae02e48d1836794a60d9610a8dfc86af4c8c6fd434f869e042c1aac1db13f10d3e52c834f14a618dc10786eb0336023a1a7c34f06aa46fc52c86350d7627e404786b713820bdc3218a1714ba1824085435593820d3c35d820f13f2023c3218b4705561bd47ba810a869f083c047936f13f2270417b8643022a0af404786bb13f21d147098a4114b218d435b91db142e269c3048a5c822b27e417b86bb0e8a190c7098a41103a296431a808f0d6e1bd469781151452128c50b850314b90d0e2fa93da80ff041c03f4089811a022448280890686227c264890a868702241a192c1121e2414261890a869b1cec0ce4349a8be141c9e843478d6642a20c6c6b303190d0e044891c8683043c029433f853e471a045c57d295d02268e8833f117e26344a588e90c6a1bac04580891dc90cfe0ed833f23a22584261894a867f47444bc431d863a32fa19ecbd704dd0cde78e82331eed0cce8b48276866300d445a907886572aa418f8732825f04bc54c42db86ae22da158d18b05122b9a14dcad500f90a1602f805107c909ae85694e700da51ea133ce071c121c5a129c1fb28f109462fd8605149d081e33c8e3e838b071470141e7836e41aa0e6c6b90de21b2c1a741c588e2383c30a887e80b30df41c1805911d906f610a85f511c906ee10a863f06c20a6a0bac86523e60f320b7d2290aa9058e2db83c3076e424a097ca1b16fe33748e08be4811b06ec04684c7039a04bc31d82b0825f06ec04684c7039a058c68c8635056102360468163037604bc306816f02ea18d40de89591f7232c46a041bd8796237c7dc8cb11f9d05d60b1860d1a8633f44ea863b12a216420b7c1630c1a05bc6a1863b040d05be3bb8b911a3a340431b895127b9058e128808d04a6137412381bd02c605d410781bb126a04bc30686b1106a21b40e286d903ce05bc7e788df196102360dd86ed0dd613642be808c82df13645cf816f1569094e12881bd02c605d410781bb126a18340e681e71705094626381bb039a058c49a82b0839b4ce42be94be82c706ec0978163098e07340f08c3c839b058c31a86eb0561058e32081bb0a3e04bc30686b104a6250467e86eb0c6a058c680857d04a20734a058881106a208443686d30db224bc33e86c10a4a152467d84fd135e0fbc6e4416384a6058c67e4253837604bc30684dd048e07849c782511a9a136480a8c4a84a31cf42be851f091644f432083751fb615c48b2846d04d63272103c60d247640620dec12f03aa06ee54681bb1a4618d436b82370dd64cbc306816f03ce2784107829311e62c620b7c60d1f72079c15888690d82083c088816f19f506ee54686370c0d067636982f328be0c7c9ae93d1037a29a4399412f825e1834516941b0dda067465286371f7628e20ced41b0dae18d40978a2d0dda13443068a391f72079c360820f1c8a05be9c78292825f1b5c255857d1456506c09789970c723cb2097d41b0a361b5c25584d10afa122c515816f194a19041ba938f025d05be3758284811b34c42638d0880cb1b4c24583a5082a1cf42be855d0de20b6c04686970d52005c0b78735239e06ec14f8d7b0c32417481b90d921ba019422984831b2a200a0b7c08d09161cf42a4819d0c3236440b780c3053e2dc20b7c08d0916147c2a4819d0c32364415082db0de21a5c35480170afa081c128816f08861a441f2821d1c1e007ca0a81db03cb0c944d6416f811a147c245854905b61cf40ce86191b220dbc1bb82530e2622dc064816f16e20cb40f242538a3e111c45b4251a8b2254c1f2420784a23e1c90b419da0be2f8c07084bd1d4e4f2a046c48b040e02348e782530e2615f40ce942684a702346c882070662122c38991cf05b615f40f280dd284d0236378873d040e1c3c1a787131af61864133825306b202348008331059502360858995134202344644253891634b45f1825284cf1c3c38986f105f63dd40204207840e099a16dc73d19f1099e28f848b0e7a15c42a482670e1619ec5f180e1097a4592133c48b0a3e1cf42b885490de20d3c30c905f01c24f2a103c51f09161cf42be86f10d7241ec8e7806f069e53ac2a48b5304ce1ab487893a104a20f941a582db040e0cac13e89dc84cf1bc403786b90a3e122c39e91cf20f60d3c2be86a725ce3db463a825107ca10fc133810303420cae1288645043a297c186432990d6) (ReplayFast.packedGroup 6 0x30fc57692a50572310436286e90b6630f432d8635022e01d44818293186501d616389ed16ba4a9430b8c19034a01d457487ef11b2047c7da8f3e822f30f431a85b30572196c2fd80b31872023461f8aed16ba4a9462086e9022e3b4430b8c19034a4b0446c811f1f6a400a180c2f527550b8e31a8c3c857308bc0598c390baa2e045a640b3816608be0468c3e845b192461e40b3816631042d9822d033e2bb2059c58b0b661c6411780b306ed08be362864d108e45c2059c64d0bde18ec059867105c62162059c453035e1b1432685ef0c76240405983f906020ae43e2822f0b822114171c83906862d72117c233045d0ae6362864d0bde15d441e884926ed0ab61b68bc485272c44029422f968e2d72116cb5d178a0a243a1422b899e30ca066cb5d0aba4b742ea89ed1f6a033460c861702ca30e2108c57914e1083610b8c8e83e74fcc7bd8103039e548a04ac51f012a02e20eed4731f310696920805282b3033c6448b7518f632fc088863d1dee1a0c8c581d110961d6c34485ed045632ea09ec6bb198104be15484388113022427340ff81122c12073c0890e9902de04487f481670224947409181121d42035d0bd0b4a41ba01cc57f0c2601ac2d48713012202cc88e94fd007102ce059857f0c2601aca7e80b70b521c142fe87110dfa02443068005271e039c116822f01fe0e649e6922b15f236e41568313060e03640eb81e308f63b7c0f981dd14da04ba07fc22f0c2615fc2ad8f9c81cf184c2bf806b012216a438285fd29fa183436a92c90bc60e649808db915f102de2bf861300d616a436a94fd27fa024401cc7050bfa00e2035c61315ba1b54048860d0166248410880050c2601ac2bf837106f222dc18385a7049e3ab435d80fe80d70e6404880050c261b5435d857f0c1a2b74059892104220dc41bc88b7060e03fc455806b0c4a0ae4769930111f22be2059c0910c1a0014309857f0d761b54149911126b234ac84f83710dfa1c4c45b88dd01660f4c07f88ab045a083415c91f7110e02da059c091000a44449ac86fd06e21aec2bf8d2b11ba22dc3898613213e0a4c306938f0daa093c4558779020602cca238adb14d6216c59991db15cd0246309938f0afe1aec36a8ecb011a05641278091052644449ac8d2b213e0dc446b88ab116e50cc059885b20010246309857f02b2532c865813d011a4e3c1d285b300163e340d2846905c6521456e90d32a0a1fcc3b380e70122258c4a68fe30992540a073c61302b2432c1d285b3027a0694234938f011a0b8ca4290d32a0a1fc48cc837906e215fca65800b1f1a093c76586bb0daa22ac07388dc85c715fca7e85a905c61c4c572911d15f106962bf861302b2532c00583ea82b3056430983d3027a177c4c441598c262b74046813d271e4f34869815921b215fca7e90c1082e2c4a0acc5df0c260f5c4c4413d811a184c9c7857f0daa178c7ce806b279a04f41e78add29fa12748098b4a827b184c86c83970afe178c9c793cd02b20f4c09e41598c26434c9c7857f29fa16a4860849d0e0a105c80985fd19dd04f62bf86131d961aec56e83ed06f2327c46e88ab01ff03fca198abf02b20aaa073cecb01ce03fc0819433206e417480081a5027a49fa171c6d529963c042f042d58a9202820ddc361042a18fc0dd86890d16165c9cb84ae859318f435b847f069d0a4e2fe8705298d06ce38c81b284c351bc973826083674744578808505260b240d98b608593162c065836f23a2137c4f842938526021436580cb170a2d8426b8ee9034d0a4e065858b010a0dbc1af829325820d3419a8bc8852702141648b78833b047c03240cb811a032a0bbc0c3018a0722065c177010a032c16a816717fe0d9c39f819c82cf032c0b3948f1aca18d48a086f90f920a4c144948f1aca18d48c58d0b021e074c1554105842a041216ac08501963162149cab729e2342a0bbcaf1010a059c0658b01010a05dc35d82cd16662b8465782930aa6072c53242938d7a486c43691d5168e083c1498383274244f2166c36700fa1bda0bbcb33165e18ec56992a882cf2e4c065d1d102ce032c2ea89f0819704ec0bb80cb188505de264837281970c5492182c50c2a032a0b3cc7f05aa4b0412384c31935032e39d86cb0e6a2d5463a8ade810b02140b38d690d9e032c6518bb90c2e290c83d8d0d09b635620b3cd0d098e34d2042c0851abd032e68684c51a6902165d4849701031a0434282150195006604d8e06802303840428081127a013c86090010032437400890cb02ce052c81b401180324374040804f003624f404292850022430480084ad02763f8c0a5903712ea1e2c96f91fd21ee41740d88177105a13d4869841b067611641fd40118102007c008919c8033020400f80191c06432a00cc0f1127a02040279001218241cc25683a916d6085457e92cb037d0046040804f200224f4860808502764a147f1817f00224174075814b03aa40dc2568dd1034a1e643bf84f5244e518486e887d265d00460bf80d7010224f486080f120e6006400e92851fc60b34865801121b20da423190dd21a6106c171876d24b90b8e928895e802324f48608081009e4004042813b250a3f8c1d38010859b113406b90c11fc611ac239847108ca434c87090dd21b2412419d8df30ed21f4c3ef83fd2026098417182cd1c4a42da1c5c60d0215))))) (q (q (q (ReplayFast.packedGroup 6 0x54c093823f1b9e36dc6df83db1b7608cc6d585cd1ba601a46e581af0e3a0b8c2ae853e80d315a4171404382a6001405f8161017e1aec11f8db71b7e01a41d48dbb06fa109c21d84151b86365c22b804309ee06bc5308dca82c3369c1db8e6c82a7001405786bb0d720f5430f4149a0c63492093c005015e012e35d86b90c3100f601e8dbb0096369a057cdcf013708fc73d400584ce0012009caa31df500160028153020e026c09385ed015e1c3435d870f0d721c2c0fd821d122e338c13c860d21d2044400988bd08ca0fa2002c09b03de053434786970582049c00285ed0d261a3c0a4891b0bc5054e09386bb0d7235ec04d81ef015e049c0b081a302a6080c6cd41a38d76177ca92866b1c3905260a4812682c317b41f441498d76058204dc12703de1ae40a481a31b7606dc6cd84ad01360e2c76d84d503b630fa0dbc6bb02dd068e35d816f0292050c0a0830082931ae41234127815e1c3435d870f0e061c2c09383d51b9e05240d1952502ff08e474f41498d7608740a480af024e0f540f786bb02fe19e4138417f8e1e1c2c80f83d501363a6c6e78465044a1e040bf814d1c8612d40728f1f0ad2389c0db853d06fe11ea112c0e9029a390a0a4c0af024e0f546e781431d3612b410786bb0d72288c155954d011d049e0578149024e0fa20c8cce30439049e05783a503de1aec35c91e7245218642d98191024e0d0c1658555044a1a3c34b832d26561d2a112c12717be3a5c1ab82251c290d0e09385b30d7608748f381ef0e1e1c2c09d8153069607ec67182790e962f7c11283428697049c07286930d1e1a5c2f584691e2d0d0e74b8e1483231aec0f7819102a605ba0c8c1ef03220c066fc82a9040708e470041918d7648a40c88e410d7238c42568143011a28a20c8c6b90d7607bc30c91e7029a38d471884ad0136039466884670ad206dc29e80530ab20dfc32e4149815e0e940f786bb0d7236fc6dd8dcf067248a430c85b30322367c0a48d9b013612cc6e5814d2401052635d814902dd064635d9229043a1c3c38584b901360e446cd87f102de3a74818919902760ccc10181911b4502be05f8de1015e1aec2328679233907be0f78ebb04cf017c35d870f0e16087433c8e93070a10ec19941ef8d761ae46d982451d92187c30c83d50b663af40f78239000107be386870f0e061c2c49483011d9e099c22f81431d1d00f601f803d1cd502be057834303de36fa1a1c3ab077236ea19dc3a9017d0c0602d8f4082a3348c094401982960f640a88e2b1d7a12e400c42e38d761ae411b8727042a348c6a242b39a8a132468d429d811a042a123c60d055507b62f38d7a80271aec35c8012837f023415541618d7235ea0acc64916f904366be8d78819f1b7c6fe40bf82b24744067810d017e091a067c1592582033a05fc0bf02c21324067834302b22a240f68bce817f056405f86cd019e1d0436e80bf069605642f68611037e45bc6114161869602fc06781590566058414e8109258204320b0d1bf02c20d2c35b8369142d0ace1a18159041e0854a6381be83db148418040bf817e32140678159258207b4086416182b2033c68a8159058a02fc6108161048e056406792c1021a1324645416182b20584067c0cf05c606fc1598497034d0ace17182b306f62daa159c2b3037d0b8e17181590c221ecc26942e3817e329c1bd8c8482730ab485840bf82b24744611833b017e18d45ad86b703322234067887b108604e442285fb1f8608cc5558bc2817f02fc0ac91d1184d02fe1718aeb05c62d6c0ac80bf0e761b2c37887190b66067c5e1834d183a15f446c80cb14f607dc60c434d85c605642d9819f17860d340868b5b05120d3c60b8beb14f604244c083698c6a308a1a7c2e317862d6c06782c90c92308a1a6c5d502b10c0637a830086870d0c1a5c2e316b50d0e38987050dfa1c4415981bf207a0cee1718aea832715dc0c9431d8c0a45ba171d1d102b302340ac42238c9606320acc15918490636427888f27f63d8a0accb03191205640df8da916ea2a4c0b5c11102c905666d4816b195606345ee822306761bd45498b75019e02e404a851902b20e1c2b9857f10960c7465d8ca10c55088e17b857d05260b8a0c6c16b19562dd46d48a930d6e033c64494f10f9246fc0c68ec1037e025463d416b99762dd46d48a930d6e033c31a86f90f9205ac5ee94f1191105ae6d482f70dea0d0c65f80bf0e7e061418886bb051a4fcc93d86d324060d241118e790bba05aa1a1cb750d6e06644469481048d0cee31a8cba862f023468d8075011a474468d43138c0a18ec4ea8313062b0854a618fba8627275435987c50f9220f437c8681042a164a111c2f3091e2dc2103cb0b1d5105ee1788b7306ce05ea0f3c28d134905ee901831127ae0bc4369927b12b60a349f98a1902f6154c111850703f217342ef8a4503ce06141038f4e85c71b4c39f83211fd50ae6234841280b3507402c42ad869636b2149cfb3062e0c447af955119690136264804c845f16049da86431da600d446585b0845b138c26b8d0a845731240d2d1d1022f023452a40b3845e01d603a8c3b016618543d989ed23f208ac02940b381660b1c5a640b3816617545838075187602cc39d85fd055902ce1718c410dd22d7460c860f016601d432c8c3a81673eec61c4075845a17ec0598c39011a) (ReplayFast.packedGroup 6 0x1f421280ad0e8e1b4c9bd8138809b0e6c232948c8087146c014c08523a200a405f80850086314496089f109be01d2021c029017e021426b8074805302140148c09010a310c03a804309863142021c085019a00a6042804323a2310c093808523a22d848fc8c550aea0e9406586c7005208542fa863b0c9a403490888bb15e220dc41d84bb05f623840574043824e0e940658085008647441638c4318a23fa4296900d18a9010e09383a501961ba402183a501961c640268673074a0b44065404d874a032c042804d18860b1482b900d0349013602684cf18a10136042837309860132093c08523a2314a08ac5f9017d042e27280be815f314c62b8bc90c960a340c64085811a2e9c0428d5d042a02bc66e80851aba04541ae810b174d04565d380af19ba02146ae863f01961ba41a387c9052e1a246b783611a15042e301954e810b00145998029010a190c37a8c591eea4a0a042cbff1aca2e9c7d68029015e337462c80850c960b240ed8d56810b0014599864300520bec04280cb0c12042a057c0af1aba00a40368b32815f18140578029166602ec6b240af819602bc085c22d1aad02be00280850e7a00a437889331665026e23e80be805300a4057809b011a4b0462c40af815e042c31a8a3e821702bc50f80af0052023c04d8127147a023408a89b7055e02fc3a0899f022204749cc835b0215049e057808d013604540d980850dd2162c021c043011d042e15e80891425033e1af80be815f023405740cd8c2e240a057c0cd00522d84014809b027602bc05f82af18a618ec04d80af01961ba4367907b0bda3eea066c02918b102be01484df0165026e0578029013602140468c59019a130c621409b815e00a404d8bc91502009c62140af8052314204dc09b010a00a404680af0d6e316457880cf05fa315c35b80290c6a192c63c86c71885033e1468029172a033c62b824918a618d432585771fed033e002828d172a095c959938d0c86231c17986f50d9e044c15d81f9298e0c1c79c810311e102be0148b6081370014369831f011a0a3437a809b1aae471c4c880af1659026e046809b019e45040cc8d64819f0014369831f051a1bd401491c713222bc4057c7a5172a044c0cf85d702e5026e41887190196120418f8561099614944c88d32811300140a34029a3a202340144043892e28f2014c089174e00a45ff82891f5a2ccc55b8d0b008620446ae863d012a3372044cd5700522ffc5998ab7011202140138d3281130bdc0b38b7309ca0aaa014c00516660bdc37a828d06164fcc9c68029010a1cfc901927b0da62dcc7cb8e7903cd00a6599830b1aca2e9c55b8635051a2e54124864b00522bfa021cab7174e05ac68540298222342a00cc0bb0149002e3028150800b001400582ff0032023400586b90052042c25586b903b60b2a014c00b02ae001200cc08d001600140ab80050d761c3c35c870b17c6361c13b80ce8017001435d800b1d86006405f8029077a0ec475d95411d7900a600c86bb0d72295a00cc00b1d86001435c80291d920f641ef8ebd1d76006404682ab0fa22f8c6f54029801619bc761400b800a1aec349868f0d7200a41f083d71d9207b4002802907c23b2400582411cc900a635d86b90b39008e1dd80be802711cc6f440058136010c00980050d761c3c35c870b0046087413980291b8e36ac6d7823b1b9e187c1d285b3044e1ec43f9866d1ba6172c04440298e161c3c35d821d19c60074139867924521ae412282391d323a7c30f8029027605bc0a18e0080530e9474f85b300523a34a7a875f0fd60b3c74885cb0cda3a8a014c6bb1b6a29cc71f8e911d2a02b495f81230fe600a4700409b813607f4749805b00be363c0098005015e08e474c8de51d1a380420f83bf028622c2057c0050136363c0fe8e9300be00dc02180130d72371c6d58d971b7608ec3368e5b083e373c6e98e550b9636fa04dc013004502266df9505059e3d22011c0230346369a011c23f0045010e00986bb0d7218646bd817f1b9d004e35d86b9002618646bd91ad1b9e026c35d870f0e1607ec0c840138086004c00285d30bbe3c543368f248087004c00280431b9e371c2e6866d1ba5010e009800500863bd477f85cd0cda3c0a021c013000a02242e68bb1017e0f9c021809a811316cc00286bb0d261a3c35c85e10c3e0e9405780890cda3bb416787ed24d6396c11f8df504a639f2044cf1b1dce022476182a505523b640d58e3a815f010c057823f1ce502be336823f1cf901a604686de80270914009404380be3d02009c0050cde371a002c0050026010c1208da6809712b49cc4043848a004e03480050d261a3c34b87030d721a54009846308d2119c24484e90e62023476382e31ced004e0578005002608fc0d1403d811a2cea009c00500d2010c057801302a6026c1ed803d074a012c3af823f02c1012e13f83db0fd608fc1d28e6d1cd654144af8e6f1cee025c3a54013815e01a4002801307aa026a009c06900960fa40028e7b0b66010c386868f0e1e0b8c245877b290e04b40098dd5056a24ba025c5b3009502be0028da70046010c1528db280d3001435d86b90c3e02ba021c1270b6600140a98043074a01a46d38e7b1cda0f6c01e8e6b067205843af87eb071e117c73e85cd034708e47304161847201dc73081411cca0aa471140698086)) (q (ReplayFast.packedGroup 6 0x6c17982e70536035200dc6450a3e051a00bc5c70ba20332009c01f25ba004c022834507a20c22009cd9125ba007c72c82c70d961bc400991c700a20afc5de80170546006c018859b0b860634032838480a3029c00991c71b224b7416391d10afa1b2c3788b8b00a2173410240519b220b1c053801325ba26442b28569003e38e4028857d0d961bc43a086d70aba0b0419b86a9017e185c0658ed5048e0742053c0131b224b7400f82c71c72396402881d9014e36048e88080814f471c98e85cd01e5022e1408b708027004c8e88d91054a4b7400f82c7054e38e40288d8115dd007e6c892dd0d961bc43a080a7003e046c675401f814e004c8e88d912582022c02886cb0e820b5c0e68ba305220a84151801f02420792053d1d125823964045805125ba17b436587410dae020c05380bf0c2e0b5c248848901e603bc0648d2681df02fc2448491091639642be80290dda157412580ef11f63604194822b126e1e8c4ac411b9f66172c19f81ee81e731d4114927c814f364496e8163025e0a9415081af1f2d022e6c892dd00261d046ba8157164a2ba46c3916b20aa185c16b8065003603cc43c8bbd0116029c06d8ac702362c3c58692fb1599046e099813f1e65029e009887925ba17b48e880130afa00a4376800915e502860aa927280a34b746c88013043a1694028811b05fe020a028c01325ba08742d186f1024e004c903857d0e2a14f449d401380a2004c962857d0a790146009846901421d042b4856d266224ec8f380a70cbd004e02880a125ba046c33c812500264b12092c7410389046e3a080a717022552028c0510106028402f92dd0b4a08842be86cb0de20aa2041d0f507ca02fa028c0a10afa1b2c3788051055208845c092c10105028636590f3014209b4156811b125e15f42a582d482370384960812509224b74050826d21e60ab406180c1018a364449d811b033e1b2c2be819882371b2c3a08145035e1cbc152811b056906be36586f1238e170c2e680172a6505162be828f053e2d9495b4125818a030c87980a1055a09b42be86cb0de210240ef81af024a190c0a291f9017e43d40f7828d04c1051696e86cb0de21d040cf861b041209fa092d0f30186102405081df035e364496e82ad04da1b2c3788741034605148d681250c2e0f9413f8ba3050e0a8c9d8832523a2023c186936b04bd049605f90a121e9028605087110e2a09bc290851f21e609cc72c80dd04fa15249628a07024909f606c889d26d909ce36580df0ac6419c9628469064d05168fc80bf1f664b7436586f121ea172c2e285d3238e046c65e80cc814343cc49d854b0a92226c06182db1dde02840ea8be281431d04879893b0a92152c44d80c305b615f436580a10a521bc40a2808b0152098c96e861b05c60f5496086f104e609f2171c7410de20b6c13190f3127615242a5889b018615f436580a1028a4b7430d8d9103aa09fc1398537050e0a84270830d064a023c15e825f095a474419a89f484bf0c5c3a18a24828b43cc49d854b0a92226c0618eef1b221d0487782db21e615f4365893b0a96152444d80c3014214a404586f104c64b7401486d70aba186c02283a503aa14dc1398145050236041948325142228c412f8a3485b74b0416d427b85e60c820b1c16310d6334c1d4827a85b743cc8e886cb0e82349c2a2427d85b609f20d7ce5923a21d0415692ed0afa4b740d780bf05ae185c2ae80cb1daa0b8c1f8920085c709b48d680bf07a238e436b811f03a10ab6388910883a336041948325061a2674088808e835f39642be86cb0de206bc18f87a505e6067c8e3896b03cd06be13683a5024a15242be86cb1cb2028406181998de20982092c661258903fe09289ba81032d7c07f8c4701022d7c07f8497188d03fe1718c4b0dd618d45af86b7033230a405980ff188a11fc0d785ed0bf608ac2bf81d1021e1ecc4f740ff81662d7c1718c4b0dd603fc62786f1055a29fc46c8aee81ff0b8c3a08199185202cc5af86b7189618d437589071dee212c3ad80ff045615fc30881d112d24cca0d7c2e30c6a1bac98691fb189e191c3248445045506665af819914fe312c3758300833301b457740ff83322234325863512e224e42fd917125a20fcc74581af01fd0c0605982ad82220ab203fcb472516083c03f42e3811a3132156c165188e0ab4341939906b22f1c1c3843723165084425820f15de0a1c33f888d26860bcc90e822b18962614626819f189d0b3e2be8028855b18d46254005800a0ab20f3c00503cd07ce00281f284c3001413042cd800a0b32165c0051cb90b16002833c856b00141954243800a090a157c00511fd0aa6002842a84ff001424f4279800a3522139c00516a50816002820484e300147d74267800a4a22129c00517b5091e0029046848b00143044235800a08d211fc0051ee908ee00286f6802f001400b422d800a0d8a113c00520990896002879e84070014a374201800a2e6a0fcc005171907be0028f8083db00147bd41b7800a17720d9c0050b91069600288dc834700143be419d800a543a0c8c005126506360028dfe82ff00148d84173800a45ea0b3c0051c910586002943282a700142124147800a468a09cc005040104b6002914e824f00142b740cd800a1ab2065d1f9033902be0d38a7716b225bc5ce40858542233a03ac005051a) (q (ReplayFast.packedGroup 6 0xd8c1398071046a044c0ae80af04522754030829b07ea534440f884b1c9a332408b40af80e208d4377932510f62064057436380e208d4377806102264c9443d881904760894021822902ba13fc8a84077874a01da05fc3af017d0d7e1d680be86bb0edc05f435b878602fa1abc3c7017d0d561da80be869f137c05f434d890202fa1a5c3c1017d0d261e480be868f132c05f43458c1e02fa1a1c4f5081d0cfe27a8410867b13d490240298a2200a219bc51300510cce28a80288657101401443098a1200a2170c54300510b4e2a3802884ff142c014417182e200a2138c4a70051087e2548028841b147401441938a3200a20c6c6f30051057e30a8308828b0d9c5224051841a0142094c01305c102f600980bc824b1bc4092411b85ea087a07ec6b51645032e26088e680e7162c305407180c20bcc0388227046d01c611b8073008209cc03180610afa00a4065811700e2192407e8228819709cc03180610afa00a41fa80730082057c030806300e609cc2be802925ca4e7c13f85250ee501ce030864305e6046c0d38245019501860c6814500e6010403192e50dd24c940308273122e064a030c18d028a01cc0208063264a1ba49728867122e19144c183ef0dd24f749868b9900c1046e97e822880e7063414d832b04e601cc08d8063065a083411481290052176410c8d2b019209fa094d46704fd046e08b807305e60cac1398643031a4c943268063047604a40d3827100524d2c08d82288253045c2fd818d264a04a442c8857051a4fe208dc5790d8a1ba401283f50946213c7578851286d01ce03986f3046e146405c823a80e708a49a5832b04e600a411a818d0dd24c9477b8881109620840c6932500c60514039811b05a644ca195c32b012a08ea196c57f0daa04ca195c229031a069c03186e9264a5084446948104fd0ca65b981be864f2d144b3862e864b0774a408062864319041ba938f17d10c5e30180be86270f8c83480be8623069c0988993155505d60ba80be844f1914113421f852a2a6a0ddc1dd031a06ec0e2402d80822d44016916280c7018c10f408d811a550a0a4c08d029101060468040815f02340574301811a439a17fc08d06a90ac604682b0813f023404f400d811a0032003c08d000d0bc6046886e85cf023446642e3811a43a216dc08d21d50b5604690e2859b023450242bf811a1a7a15ac08d20c10ace0468c14855702346c242a9811a2b3a153c08d0c610a8e046945c85430234a25429f811a42b214dc08d11d50a4e04688c08523023448f428f811a33fa143c08d17f10a060468d3c84ff02345ce427d811a2f3213dc08d199909ce0468b7e84d7023466c4261811a30c212fc08d19c1092e0468ab8848f0234535423b811a2d9a11ac08d16b108a60468b8e843f02346344209811a2c72102c08d15f107be0468b4e83cb023463541dd811a33ca0e8c08d1aa507360468d76838b023469441af811a2b9a0cfc08d17dd066604688fc831b02345e04183811a2a120bbc08d14f1055e0468b28827f023456d4113811a29da079c08d156502ae0468aa680c70234692808d0226055c6b9816300c6304409f8ac10156362c35a8a17237e03ca0abc08d027e055a0b1c08d0242025485641579582018c60880ab02ae362a090c08d29cd018e04681130156362c090802913aa4fcc0ad8063055604fc56081631ae61bd400d94e702121ea40c1416382121e8209fc08d00c60aac0ed813e80c70784031412193aa0234055812102260bdc321827100c501fe430887b237e1f2c03f4159821e4e620abc0271a9d0486020945d092d029604680a5287e0102089c08d169502ae04680ab18d2055c608823b011a044c634818502ae304436982f102421cfc146834906d5055e0468156827f35cc2678d4e824302342be8c690e7e02ac09f86d302420564608413f811a15f4634873f01561b4c0908c1105e20c4411a8321027d056613d82931fd5044e04683130081032e18f80cb1cb21cf42be828d0da61bc4959827b022625ac0db8b7082af055c0908d7282af02349a08d24824302342be80290e7a27540558ac102423492055c063011a2d2c046857d00521cf44ea80ab18220a242a786f1131e05dc13180411dde353c52a84a51fa10556a7680d8815702ac0a8c08d04d502ae046937b291e00a417a945f02b60c7c4ea86d3015620640a88d73115a353a0a8c08d20ce087c6a74145811a2b8c5e0413f8e7e2dc209cd14d005104360ac810c82671bd414680cc825f4a141c041299d1631c45a14125818a1bd40ee411b8c960fd489686870c5503cea7889d481ab07845df40cb8e7a4a4a043c35b017d00b6107802d008208542ca40418082360c6a286c725ca35fc0798d6b0a5a42b45934041819604a402081d515761cf42be8029024a302c67386ed25ca507c40c93d10a4a43fa020c12903aa04a42be80290e7a021c55d8125181602240204087810e035455d40878236302c38c808706ca00a439f812482370b3408d83671ad60bdc68d84db16e6294a08dc73f0e32302c08d8d6b06ca076c0148abb024b2ed468d81218da607da08dc55d02a103ce06581e118c103be09c822081ab076c0a840cb8566294a064c4c5017d02ae35b887a814f056c124919080cb0ccc13b80ab245222e2028c64305e60a3410b82571f96525200fc1c70dea) (ReplayFast.packedGroup 6 0x10417a80290c8a02b409381a103aa4594919810706b251341f7811b0492018c758884f1076202c93694d905c500a600c81db005202cc00c802503b601041b08260805300640ed81d5037e009415a801f00820a34176824900c615dc014884f10a620ec405880124da0144a6c827b07ea19bc211405180e2043c05940298c5a06b414d401f8032148437a82f5003e01a40d081d500a2025409c8029289a529434e86ab04f24f3404140518032076c010809703b2014204bc52105ea0bac17482550d560724170802880d300640ed80210a420bd405480a300d20b8404b82d302a9025e00c852103b60084054806905c2028c18d4069827200a4138833080a30b8418d401f80d2006617a8019003e19141008747203e014200fc01902e24fcc00c820d02e20bd43a38153003e0ba435583330e5200a200fc02500820afc00c820d02e203e417a86f505fa007c12b826905be06840da80b1012a0ccc2ac8271043e025a058c06307de50dc08b86d504ce4d7c2068139012f50a408c9192803f05c470f401980320bd400f864504021d1c80f8096803f03e400c80250082018c325801f0c02097a00fc063004a01042bb86b324b609ac92d86e9094a1b1c192888d109a218c5958b44803303e401280410c0a006405d8062803303e40ad801904be05742808062803300940208019003e03e437486b328a5007e00c815b01f202c40314019851a05b40ad809301f2009402082f501b208043a380630616007c18b801881b30a34295827b22a2207c410884b1126018c14d8f6312ce1c92058c3f510464f0c14040978a4602b40e382010c8a0bd40d080b103ae074c197814f20520ba42468b77052a5132028c1c702e202c40eb814f01b20cac04a4025812e0094031806d02a20bd407e864b004a01440f240fd80e2190c07e83f50d6e1bac8cf887b237e210c31591330d12092441f8296812f009402882f50dea083404b903d0ad61d1a028c05102e24fca028c02503b621cc0ed806d004a0454096813d00a2058a09ec06d004a076c0968643207e0aac08b8063054e4fcc0ad8211040d04b634d812d29fa1b5430e412d859a04b4031411580da04542c1806d03b604542498147022e190c37a93f3051a0c1c0b6897f027a08642d2825303a62ba4041413d85ea01b432193431e6e02a413b4115828e045c0ed806d004a018c3219359207e065c309821704320d6419f820707ea053488c813d0229058e17a830b11ea445a0a6cead02da4fca0a3c5b3128e4fcc6ee91ad0e4504f6150847f039904b61ac8207022b0a9c1fa820b0ffa20640ae84fc81f3073407bc1c509860742012c2f500e2054407b802501f2045414693d109c24e6c1918249025a045c5568c80825b191c35b8bd900c5045617a8643048a04541ff943a822b086410b82f501f2190c1228115063e23140cb932e822b085c11886d3051a0c7c3df82c1029a143a07cc643203d009617a8643004a0d64292824500e21adc031806d040e1bac1fa912310aa014a012c06d06ca0bd4321824500e2018c0a880f9022a0fd432180c508e2119c0128117268640fc07882cd1f4e43f41af910481f30bd4321824501f1045617a8643048a1b4c0e08e5081ef05c43d24097841a05c417a8095027200a404b86a706a603da012c6490dd623dc01240f980da081a07bc64306623b4c4ae85ae812b05c4106833680d307e437a80ad05f6148c3228171034207542b5812700523c4c72f400d80d2190c00682f7025a03e4137824901ee01a43218115012a076c1b38163022e018c2bc86ed0c86196c155813d0c5a09ec4258ef6827b0bdc031834305560fd480e8a67003a369208ac18d022903e6034864305ee04b413a800d03da078c0e7830f01b2095407c412d801a04b44a393f303c609543ee412d83c2076c034811f001a190c17b836703c6073c8ae8797028e04b40ca8192822b064c0a340f780d206142b29202801b05f4901806906ce05f407b80c5022a12240f08dc103b6047c04a93ed001a035c8c3844d0aba0aac32d90211ff23cfc0de900f0b4a08f409e41bd883e396c3c48e2e82fb045c031857902c601a404a85250a920b8415382ab02fa03f60ee827b01fa09aa07bd203022e018c2bc81150912031403480950c861d14155865b037a1a842c0814703260cfc23b838901ee0c4c2d885ed0b7e2114424884d112200940ee82f10a6609aa189c0950c86076c7529326837b1224321909f0b5e16ac88a837108ee0cfc0c94115822e187408a813c832b01a40ed80952406196c1b3833d05560d0c7f8902509f2407209ec069012a190c0ed83670e8a06f416786d3027a065439a94890e620c6419e836b08de4e542054195837a01a42b28184827b01a432182f70da6061437893b5012a076c3a2813d18021aa49018563032a2e8c189885f0b3e299a1b5d01b204613e47f741bd80d2025432182f703b6045c1b3874502c60aac32d8f27028e064c81382a300c6047c600833f22360fd40ee827b28421b141618fec80d306f430c8d7b00d20bdc00d82270556196c79341bd80820ad4034811706ce06f41b4406986ce010408b80691c9604fa1b4c1db269602ba039c07313710d9e0f091d103b60a721b2c46d06850a6e32581dc8453010410a806100d1057615081cd0a4e0742057c23b015e01841678236815f)))) (q (q (ReplayFast.packedGroup 6 0x7e00383670059006600381e1003d005e35b80b10dde0a2400b86f90f920a64002800706ce023200bc01701620014377828901ee0064261881101e500660558027051d005e00286b70162006429280070036008400b855d054e35547554021800a091c05886ef051220441044019a406001a002c007000a006c17c804100c60c74003800500360064378873f032206ba002c021000a0acc00381db01620134555822900da010c16a8007007a00840ed8005056601340588aab045201b4021810f037e1adc43d828901960144161809b08fe018c01c8281022e15e4012405180420014159804d01622aac35b806304824c32026c0070042076c00282da8087014c0a482c904f500f6003802103b60014018c0b127320b6a010c0210062018c15981ef0d6e02c40038367106a223401e948102ad00c6159802d81620ac2012c6e90d6a12843638754800f0094003823b003e02cc36980810522006c2618c5d0e7a147c177940d1671001e058800704760aa4016402580c60094059402da73209f2012c0070dd6060c11d86b501621be43e494f1040a02ec13e4007804a006c0f280210dd20094058829101660814130827d0d6a3bdc41a87ff10961d6c446823b02b22aac0df820f00c6001c0168c7103aa3172016c6430c960bec2f6909f0b624c3c2b9822f06b22cc4021802c804b4d2c0268031016208140128060809b00640d7806d0082006411a80310566125a018c01904fa07d4018813f05f601d2018c0b126960814012c6ef00fd00660128018805b149409c401f805a1cf400f801b006202240ab403180620a7401682cf003e1b4c0268287059e1cf40fb80f2809b01440cf4031805a007c0df828f00361cf43788191014a0a1c0a88158805b007c14081bf09b60a3c00fc1bf09561344264801f0036147c245873d29d618cc31d81a3008208249858320803f1cf400d801f2732067c0448208803f0d9c059401b80361574090801f0dde081c23f934b106a20c489a9203003602cc2618080803700c400d802d009a1b4c00681db06ce0b3c00f873f00a207dc0f182931ddd01468ed80aa809b00c400d82f700a60ca42648280803700c462e8063009a0104972801f00a20b3c1fa86ef283e260c40c86470035014600f831d04e5013639e801f02421bc4131804d04e6028c9cc404d8de21cf413182cf003e018c090804d022e4d2c057857f0c861bbc4338e050ffe16bc9ac83590136082a026c2cf07ea007c37781210c92393442592c710ce044c33b90e480870fd450a820a806300c401e801f024208ec9cc809f03aa0b9a018c03d06ce0b3c00f813f23b6076c123402d86d2069a00fc01f005a05ec102402d835e007e00f827d003e06640168cc9001900b616d801f80060014031801f05520bcc9ae82490f4a056c00280710d6e048437582cf0df21f24440880d04c2462c06c8689279e3acc20d8ee51d5500a632186a7043e24b44bf401f80c6007c1fa8260803f048417987a5014e4d7200dc73d0da61cc415394d6802f010c112400f8d42184430a86cd0faa02fc3ec8a21001e0a948ef85ea8017338c0fd8f9280130134249400385e61bd48e8801f27e60c2c00586d5002e0024a44800316e639e40f34017a7e6474400f814500a2025c8e8801f00161b540a282f300a2026408f829d037e01c4031894704924fcc0ad830b051a1bd407d810305820cb400b81b700820a7c014801b005900a6018802881330c2c9f9828d058604dc15d81352a1100a6031887302ba026413b864500520cfc1fa8605223102660df809917c625f417f8109030d002e00582c323a20c2c4a382550d1a0aac32d91ad056e00040a5805c8017474400684aa801302ec4a3826504ae00240058221065a07cc255400b8012083c002807104320a7c14e82a30335002605d86d5128e083c002825706164fcc14682a305e607840e582c3057604d4a8480b90432010414f800b001102e65f38271055d014605d86f500a2064c05c806306ce006c4a381e1049206fc016c0410376192c020857717fa00b442780fd05c50146146807101f2018c002864b0c6a014408880410c9602eca098dcc82231ba435b8643261e4d0c9ac85ed23f60d641a6824b023a014a028c06305e60444020864300c618d435b826f04920142088c1170af21b14111883b242103f641d84c904d6181449240d98f4e02aa065c1d10986073205dc061000a060c03182a3016602c435b8835111a21ec421828d05e62044344867f064e0792058c63500c5028e13d81111529025e0d89508812b3f8482d81811ff901f61a48f8480a3045c028806280eb091411b406982ee04440cf4059916e0332028c2ab17b100963828005014900860028205003f00149dd401980321bd411f80050409006603e800580320bd400284e10492517c0b8815b00c60094020801f0c8e4e6c29286370041001600c84e104ae095417a945f02da0a3419186d3019623d401286f50c8a02b4291822700ea1f1c002805880431e6c6a5827a803f00940208dcd00c50066028802105fa007c0b8815b0032076c43b81e480a300640ed8080805309ac0ee829b228500861468b950492095401280410032076c00f8171053e00a4031816902b6008435989130aee1acc7598dcd07de0a6c0ff87528053128c059401f803e006429086f5004a) (q (ReplayFast.packedGroup 6 0x2401590b900460d2c00380111be2013c7fd8033095a0102015c0e112790026004802b000e01f40ba402b80d65474019822b0cb6225c32490cd06ba3e3a004c09900b61c1c38280a70056172c0048007069229d2015c09900b61c2438280f300d602846f7802b000e516c7278493087609dc06683051f0903361ae8f8b019312cc08a40c380d6196a060c023218500160028ef080fb030405f804500f9030601183491f0502860508f8506b642e2050c33b06ba3e0a048c1030202033202cc03501d500ce064834700a500c6024805e805f0284035402b869202fc7c2401d806204c40d3880f00a5005e59b8310802b00cc062919d01c2039400a8175049e005607280e10242031406180910cc6005423d8017010624642d2801d006a134a00ec00701ea225c2af8c5a802b031407280e1010624642d0801d005600bc16c94cf01ba04740608033013607640ef91790a3e03a400a803300560074184804900b1005e00b8349017e3e82048c0e501c20244041412181ca0384010812100d2049448c8082824b03147d24121804201ac00980e501c203140618033073a186c04185a5006a006400e8033005622dc04f86d3299e01b40909495054a2dc2090c01304b900b67c8859b005902460348918810f010c0678087012103fe0128114807300e42c2400381fe000a007c00f0005047601c81248027004c001411b80722bd208cc0390a89045e01c8350822b00e4577411380724d92088c15f0005042e01c81290005042616b8002813b0274001406f80de000a05ec003007202f207ec03911c503ee01c8d4681f32fac00140f780722bb2079c659000503c601c8ce881df00e485340ed80723ed2075c039151d03a601c92ec81cf00e45c540dba98e000a06cc03923ad035683d800281a700e4a1440cb80722d3205dd31d000502e65c08002816700e4a4940b19e72000a057d3ab000502ae8e38002814f2b7400140a58dba000a051c6db0005027e39d800281371d0400140998d9a000a04bc0391505025601c8c2a812700e46174091807230b2046c03903d5020601c89ea80ff00e44fa407b8072266203cc03913e501d601c89f680e300e44fd40698c22000a033c6150005018630b800280bf1b8c001405b8dc2000a02bc03918bd00de01c8bca806b0b1c0014021a5ba000a00dc9030005001e001801b0042185c30a800720de364401a90db006e08540864037800600d486d801b0042364401b8615177619244ea40378006006c6c880210c2a016c003906f006e085457140378006006c6c880210c2e185401a810d21b500d6001801b1b22008430a865a8043436403880078006006c7f480031b22000c00d800721b2185c33c9229006a3b1401081b9177a1b3c01b90d71c1e21cc142827f01dd00de001801b000e436430b8679005212cc86383d90746035c8c39444805300e404040218006006c00390d90c2e000c8198ec50d9e00846ed80ef044207ec89f402180061b3c33c9229041e00d40ad809300363b14030808f10ba1aac14688b702fe067415e80371f123ff409580e90356469c03b4007800600d4049801b1d8a01842f686e50d9e1ecc8b08021295a0944003870504362e5c01480c7019900d600180690f66000c01c801b0c2e00d483780571591016e32d90da80af00d483780570466000202bc003006a006c7f480490dc21c143848fca80931b3c00140358006006c30b91e70cf248a402b803503f6511401c80030036185c8f392290cf2015c01a81fb0002019c0fe90a303e2087419880691b22416c03d83df07b242f4863833900b6012404880e70f721fb4457895f216a435ca6992c1000901260248d871ff9016e07680eb206605e47fe4057803601a482d807900be015c02d8f89217a02547ac8ffc80e30904837406b9b22000a034c039010200e403080510166130c4f9401b800601a436686590dc21c14384806b250a01c413b8003007201a432c806b0d9a1b84382870900e241bc820801b132501c6097821c80d7000c0348add1f120d7486385d300020d6c85e8db505c901a6035806900ea3e22034c06b00d201c4000807f046641ba03fc06b0742031407840718006116c3d9406ba18e000c1aa835d1f120cec6c890bd127a00e486c90bd20fe186c86d806b0b4a08cc00091ad04262bec3258af680d301a4038807f073e3e2203fc07100eb0d6c8f990bc80e3000c56e865915d23e241ad835d217a431c2e980011bde0b92034d0c706ba0cec7c494e321790086030804c800f0184010800680c70d3c085805280c3018c0308f891cae050c7fe406380c23e240a0903280c3000c762813b1a2a00e40018ae91b0e2f8c0f493652946475c67481b522c218544c340519a2a000a026c0391359010e01c80b2808300e4619403d8d8a1b1c1154039a3a2000a018c341034d00b60b0944c80430084a2b8a4c804314cc0104027897208aa012c4cf031d00862958a2e803f023c06d819a80370d1c5774019800647440f44017a2160d747d5400d800a2452003c87321ad001606991d280070014001813e800b000c0308003000e006c112934b0a460d8a001c01700060014034800d0061000e003800306020036003801f001a0d9c00b80050162000c0bb819f003204740b282b306b201040cd820f2685007e00c82a3000e007c06a82c32629) (ReplayFast.packedGroup 6 0x2c6f792948033000400980350031007600080350002001403380a300320224018801e8027000400280a30322000400280350041001e002806900ce001c0438493003a0754021801300ce01a42f6802b069e40ec14580710dd2463a015c06700d20d3c03f401d80020014033800700b2104a003c001006a001403380fb090e001c00e802180ce0084026400f8002019c00787b706761f5200ec001000a019c4e7806901460644479818d016a19e496140078002001403380fb0a3e039405e8a6100d2028c0748117036200ac047804314a2000c95a82bd18260a24408807a800b00040198099014a026c38487070e0a00d480f8019022600f400288f300da02b4003816f034206c42464005800200f404c80a5013600d400c800500661c2407e83eb07da0e5c00e8d711c7e02a412c401d80020264052809b006a00141f5839707da1c24382901f0e0e1bec9da80db0afe086406388ab041e0694048821f02c202cc00e808f057a228c555401d87da0d6401c801c807b000404c80a5013600d4069801900661bec38280fb000e00f406d80b10432378c0428166807b000401980350132029404d801901f6001c031837d00e627f41a29100800f01b40034039804a136c0204033800200d40268099014a026c07f4031869e03da017c0670b960ae4041402b80ce00861a78042803f000401a804c8023000401a8011011e007c15e86b7005e008407c8031017200ac5a3828b00fd00c600080350061008600080350042004c019806109a500ce000801f006a004415e808f2136096a008c0130022009e01681a68023004400bc10f00850046000802f006a042c00980bd01ca009c07c801700220c3410780630172010c00f801309b604c40c48aaa804f005c008802101ee043c18691f11b3a009c04140318026134a017c001006a004c00c402b8002007c01a82bd0dde40ec3e1401f8002004401086f1006a0124146831f013a02ec05582c10d4e06cc84e8664802f000401a802b017205bc04f8109276237dc00886f100921624165809d1ca603441368001006a004401580b9013e04246fb93b10b1202740838b3f002e279400f4017800200d4008802b0172027c0848df72762162404e8013002e00b626d80428057000401a93b1023e004c010809f0de20124016802f004e020c249819100c60132013c021013e01240888ba2802300041528049004202ac2e6809f0115003626180288013010c2648028800f0bec32280ad00c900165f18d8701e100060198057000a0004018806107c2087406180f500ae000401f864d0235001602b8033000e0004024805b00be1c143838061000a0f641e88be910f20124035865b0002087402f85ed00a200fc01e80090abe264c0279074800b012402f806100a2001c002800d0002356c000821d0092016c384806b00a2005c4c9828d152e41c2006c001043a157c4c980c920d90016024805f00c217b40288001007e00f4003806b167e00341f78005065600242af853316410036000804900be018459f806b0cb617b401f803d08ee1494004c6e911063634430810d15c646fc18a400180d600cc03e865b0092016c015805f006601f43838705007214940008485000e009c5f480450019000601c8051002200e4024802b006601f4028805f0012000401f806b07b21194003855f00ba013e32682dc8073012402f803300c200ac027805521be119c236807d00723394766803f007a363201cc02b018a01443a9803880ab012401f803300fa00f402782fd23962234035805f00c217b40868ae320ee085414184ad0bd1013e024805b0056035c02f803300c21c2437d870500124a9c8e18203058900ae015805500ee00cc024805f07c2001c013c0330092017c1ec807d00b61bec02880090002028410d913f02e604cc02792d52192009c81a404f87be0f64030855f034e014c098808d095a012c04a8189009e2eac091408da172023486140a180a2036204acfff20063fec046c4b30b7a08aa03bc051001201ac0e1402b80560156024805f0066018403e805b0e121bec382800900d6375412691c3058900ae02a800d806601f40288009000201ac02e802b00190156019807d00120e8c4c4896d00c219e2005c64508950026004804900b61c24382805f00a2015400540098092017c02891ad00ce002202bc099014e019c02d809b001101560308008807f01ac028802900ae130c021403380a20022015c00104720152006c22b06060b72002c06b002200148bf85ad1eae00cc868400580d6002403e8011005600fc7058005001a435201fc65b21bd00ae33680068023004425980288023002400880070b5a3d5c01590c50067039447d402b80fa01ac2d68cd7219a00fc035917f219201f403b85ad19ae433467883e107b600cc6878f85217200ac298852f19b501f603380a680ef02542d6806b19ae4334019803f8cd6432a019c4591eae0f841ed8d0f1f0a42e420d8fdd01be00ac0d4905903160232015c03f016e1d7c07e813b00ed0046004806b0cde19b486590cd00ce196a004c0090056124c0038357002239c4004802b0926001c1ab8011017e008c85c8dd90cda0302015c009250a01ac01580a1006602fc03e9053000d02864168a6280fb4a1405f833b06aa001c86090bf01c61fdc259849b022a118c1568e7e8067))) (q (ReplayFast.packedGroup 4 0x1f240018067006e08b49c180968007000c00740118002001c2f680430022033c8e4800a8023001c2f680430012002c033810501250026008800d00030004004807e801b000400680ca800b00140034011808e002a007c61b000d0036030800680170004004808e800f00040098011000e002c00a82f30dea190c0388075001e003403c400f815e01bc014800f03250056038808f057a012406a8015010201b407693990c6a01d200ac0790dd20b2432580748027001c026400fa8ce0202005c011000e023c03882d100fd001e0038017001500360068042800f001c005c04901aa009a003c01b001600b400386e9002613240078b208027006c005802d099218d469d400f966a1324341820f23c20d64965400b805a006c02940078022001c680804901aa0092003c0110036132426d8d3e800300d4000400581460002001c0010006001c0028067139e01a41be80830ba6002c007909506923dc2007c0010016001403389cf000e01a4001837d005e08e47ca866d1f35002e002806900ce021c001c001000e001403389cf00d2000c35186a50fb2003c01182430f6e00ec76e4003800200d4001800500ce002c018808e8007000401a8019000a019c034800b0062000a005c001000a019c00980190a3e028c00380ef002a0464073801d00d2) (q (ReplayFast.packedGroup 1 0xc0678067001e08b40258036801f001c00080430006033c0338009001605ac04b4003800a002c0008215000e17b431d80110086002419a85991082) (ReplayFast.packedGroup 0 0x1a001400380010c76004402180090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35744 : (runProg 6 (evenMask 217) (s35744,get4 s35744 0) p35744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R Z7135 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4840 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5565,Z1897,Z1897⟩,⟨(R u56 Z2677 56),Z6118,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R Z190 u84 84),Z3876,Z7577,(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R Z4983 u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),(R Z5665 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2942 57),Z6404,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4429 u32 32) u106 106),Z7810,(R u65 Z430 65)⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),(R Z5250 u22 22),(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,⟨(R Z2319 u46 46),(R (R Z5760 u106 106) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3199 126),Z6648,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z657,(R Z4680 u117 117),Z657,Z657⟩,⟨Z1761,(R Z5372 u90 90),Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z5859 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3413,Z6826,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,Z7166,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4861 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1943,(R Z5593 u32 32),Z1943,Z1943⟩,⟨Z2722,Z6172,Z2722,Z2722⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z4002,Z7622,(R (R Z271 u8 8) u22 22)⟩,⟨(R u91 Z1369 91),(R Z5015 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2086 57),Z5685,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),Z6444,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4466 u32 32),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1594,(R (R Z5278 u22 22) u107 107),Z1594,Z1594⟩,⟨(R u126 Z2390 126),(R Z5781 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3233 u64 64),Z6705,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z703,Z4745,Z703,Z703⟩,⟨(R Z1816 u107 107),(R Z5390 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2598,Z5964,Z2598,Z2598⟩,⟨Z3451,Z6866,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,Z7276,(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z983 20) 24),Z4881,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z1971,(R (R Z5616 u32 32) u106 106),Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z6224,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R Z7746 u28 28),(R u71 Z320 71)⟩,⟨(R u91 Z1393 91),(R Z5052 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2215,(R (R Z5708 u106 106) u107 107),Z2215,Z2215⟩,⟨(R u57 Z3020 57),(R Z6548 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4556 u106 106) u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1674 1),(R Z5301 u22 22),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2427,(R Z5802 u107 107),Z2427,Z2427⟩,⟨(R u126 Z3302 126),Z6748,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4782 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1832 44),(R Z5417 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2635,Z6004,Z2635,Z2635⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7378,Z88⟩,⟨(R Z1075 u117 117),(R Z4923 u22 22),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5641 u32 32),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6350,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4286 u90 90),(R Z7768 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1485,(R Z5227 u22 22),Z1485,Z1485⟩,⟨(R u44 Z2258 44),Z5736,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3120 u108 108),Z6600,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,(R Z4615 u107 107),Z618,Z618⟩,⟨Z1729,(R (R Z5344 u32 32) u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5828 u117 117),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3352,(R Z6796 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z803 80),(R Z4817 u107 107),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1863,(R Z5533 u107 107),Z1863,Z1863⟩,⟨Z2660,Z6046,Z2660,Z2660⟩,⟨Z3632,(R Z6996 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,Z7145,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z4845 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R Z5573 u117 117),Z1908,Z1908⟩,⟨(R u20 Z2682 20),(R Z6132 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z4992 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,(R Z5670 u106 106),Z2061,Z2061⟩,⟨(R u57 Z2946 57),(R Z6412 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z452,(R (R Z4434 u32 32) u107 107),Z7822,Z452⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z5260 u22 22),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2332,(R (R Z5764 u106 106) u117 117),Z2332,Z2332⟩,⟨(R u126 Z3203 126),Z6656,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4704,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1765,(R (R Z5376 u90 90) u106 106),Z1765,Z1765⟩,⟨(R Z2556 u117 117),Z5868,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3422,(R Z6843 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,Z7186,(R u65 Z28 65)⟩,⟨(R u91 Z954 91),(R Z4866 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1952,(R (R Z5599 u32 32) u107 107),Z1952,Z1952⟩,⟨Z2738,Z6188,Z2738,Z2738⟩⟩,⟨⟨Z290,Z4022,Z7666,Z290⟩,⟨(R u91 Z1375 91),(R Z5021 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2128 121),(R Z5689 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z6460,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,(R Z4480 u107 107),Z500,Z500⟩,⟨Z1603,(R (R Z5283 u22 22) u107 107),Z1603,Z1603⟩,⟨Z2403,(R Z5788 u106 106),Z2403,Z2403⟩,⟨Z3244,Z6713,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4768 u22 22) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1820 44),(R Z5396 u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2607,Z5976,Z2607,Z2607⟩,⟨Z3458,Z6871,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7285,(R u1 Z44 1)⟩,⟨Z1023,(R Z4885 u117 117),Z1023,Z1023⟩,⟨Z1975,(R (R Z5620 u32 32) u107 107),Z1975,Z1975⟩,⟨(R u56 Z2826 56),Z6240,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4218 u22 22) u107 107),(R Z7751 u28 28),(R u71 Z325 71)⟩,⟨Z1439,(R (R (R Z5195 u22 22) u32 32) u90 90),Z1439,Z1439⟩,⟨(R u44 Z2246 44),(R Z5712 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z3032 57),(R Z6562 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,(R Z4582 u106 106),Z575,Z575⟩,⟨(R u65 Z1694 65),(R Z5306 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,(R (R Z5807 u107 107) u117 117),Z2435,Z2435⟩,⟨Z3317,Z6756,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z788 80),(R Z4788 u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u44 Z1836 44),(R Z5513 u32 32),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2644,Z6012,Z2644,Z2644⟩,⟨Z3570,Z6899,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7495,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R (R Z4933 u22 22) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R (R Z5648 u32 32) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2884 56),Z6368,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4307 u90 90),Z7780,(R u1 Z389 1)⟩,⟨Z1496,(R Z5234 u22 22),Z1496,Z1496⟩,⟨(R u44 Z2262 44),Z5742,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6620,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z628,Z4644,Z628,Z628⟩,⟨Z1736,(R Z5352 u90 90),Z1736,Z1736⟩,⟨(R u80 Z2489 80),Z5837,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3372,Z6800,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z807 80),(R Z4826 u32 32),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1868 u108 108),(R Z5544 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2664,Z6056,Z2664,Z2664⟩,⟨Z3641,(R Z7043 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,Z7153,(R u1 Z16 1)⟩,⟨(R u20 Z866 20),(R Z4850 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1922 u117 117),(R Z5582 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2694,Z6148,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4996,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2074,(R Z5674 u107 107),Z2074,Z2074⟩,⟨(R u121 Z2950 121),Z6422,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R Z4446 u32 32),Z7830,Z459⟩,⟨Z1583,(R (R Z5264 u22 22) u117 117),Z1583,Z1583⟩,⟨Z2344,(R (R Z5770 u106 106) u117 117),Z2344,Z2344⟩,⟨(R u126 Z3207 126),Z6677,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,(R Z4718 u117 117),Z683,Z683⟩,⟨Z1789,(R (R Z5381 u90 90) u106 106),Z1789,Z1789⟩,⟨Z2581,Z5906,Z2581,Z2581⟩,⟨Z3428,Z6849,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7220,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4870 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5606 u32 32),Z1957,Z1957⟩,⟨Z2744,Z6202,Z2744,Z2744⟩⟩,⟨⟨Z295,(R Z4036 u117 117),Z7676,Z295⟩,⟨(R u91 Z1381 91),(R (R Z5025 u107 107) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2191 44),(R Z5694 u117 117),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6476,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z518 u27 27),Z4492,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u80 Z1644 80),(R (R Z5288 u22 22) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2411,(R (R Z5792 u107 107) u117 117),Z2411,Z2411⟩,⟨Z3258,Z6734,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4773 u22 22),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1824,(R Z5403 u90 90),Z1824,Z1824⟩,⟨Z2612,Z5984,Z2612,Z2612⟩,⟨Z3506,Z6884,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R Z7322 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z1047 u22 22) u23 23),(R Z4890 u117 117),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u7 Z1984 7),(R Z5625 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z6260,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R Z4235 u22 22),(R Z7756 u28 28),(R u71 Z329 71)⟩,⟨Z1459,(R (R (R Z5199 u22 22) u90 90) u107 107),Z1459,Z1459⟩,⟨(R u44 Z2250 44),(R Z5718 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u121 Z3055 121),(R Z6568 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4590 u107 107),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1701 65),(R Z5328 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2448 u107 107),(R (R Z5813 u107 107) u117 117),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3321,Z6761,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z795 80),(R Z4793 u90 90),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1847,(R Z5523 u107 107),Z1847,Z1847⟩,⟨Z2648,Z6024,Z2648,Z2648⟩,⟨Z3596,Z6912,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R Z7528 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u88 88),(R Z4946 u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2021 71),Z5655,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6380,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4382 u106 106),Z7795,(R u1 Z405 1)⟩,⟨(R u126 Z1530 126),(R (R Z5239 u22 22) u32 32),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2267 44),(R Z5749 u117 117),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6632,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z635,Z4654,Z635,Z635⟩,⟨Z1741,(R Z5356 u90 90),Z1741,Z1741⟩,⟨(R Z2501 u108 108),Z5846,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3380,Z6810,Z3380,Z3380⟩⟩,⟨⟨Z811,(R Z4830 u32 32),Z811,Z811⟩,⟨Z1873,(R Z5551 u107 107),Z1873,Z1873⟩,⟨Z2668,Z6080,Z2668,Z2668⟩,⟨Z3647,Z7067,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7158,(R u65 Z20 65)⟩,⟨Z909,(R Z4855 u117 117),Z909,Z909⟩,⟨Z1928,(R (R Z5588 u32 32) u106 106),Z1928,Z1928⟩,⟨(R (R Z2714 u84 84) u120 120),Z6162,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z3984 u22 22),Z7613,Z247⟩,⟨(R (R Z1311 u28 28) u30 30),Z5010,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2080 u120 120),(R Z5679 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2954 121),Z6430,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z477,(R Z4452 u32 32),Z7840,Z477⟩,⟨Z1589,(R (R Z5270 u22 22) u106 106),Z1589,Z1589⟩,⟨(R u126 Z2377 126),(R (R Z5775 u106 106) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3211,Z6685,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z690 80),(R Z4738 u32 32),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1797,(R (R Z5385 u90 90) u107 107),Z1797,Z1797⟩,⟨Z2586,Z5956,Z2586,Z2586⟩,⟨Z3445,Z6861,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7256 u28 28),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z4875 u107 107),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z1962,(R (R Z5611 u32 32) u106 106),Z1962,Z1962⟩,⟨(R u62 Z2780 62),Z6212,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4082 u106 106),(R Z7741 u28 28),(R u7 Z315 7)⟩,⟨(R u91 Z1389 91),Z5040,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2198 44),Z5701,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4535,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5294 u22 22) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2422,(R Z5797 u107 107),Z2422,Z2422⟩,⟨Z3263,Z6741,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z742 71),(R Z4777 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,(R Z5410 u90 90),Z1828,Z1828⟩,⟨Z2623,Z5996,Z2623,Z2623⟩,⟨Z3521,Z6889,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7355 u28 28),(R u65 Z68 65)⟩,⟨Z1060,(R Z4899 u117 117),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R Z5630 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,Z6276,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4262 u32 32) u90 90),(R Z7761 u28 28),(R u71 Z333 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5204 u22 22) u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2254 44),(R Z5723 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6582,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4600 u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1712,(R Z5338 u90 90),Z1712,Z1712⟩,⟨(R Z2452 u107 107),Z5822,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3328,Z6772,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z799 80),(R Z4798 u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1854,Z5527,Z1854,Z1854⟩,⟨Z2655,Z6030,Z2655,Z2655⟩,⟨Z3610,Z6964,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z182,Z3868,Z7547,Z182⟩,⟨(R u71 Z1167 71),Z4977,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z5659 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2938 57),Z6392,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4408 u117 117),Z7801,(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R (R Z5245 u22 22) u32 32),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,(R (R Z5755 u106 106) u107 107),Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6641,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z649,Z4667,Z649,Z649⟩,⟨Z1754,(R (R Z5364 u90 90) u107 107),Z1754,Z1754⟩,⟨(R u57 Z2518 57),(R Z5853 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3386,Z6816,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),(R Z4836 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5557 u107 107),Z1888,Z1888⟩,⟨(R u56 Z2672 56),Z6102,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3665,Z7106,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7136 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4841,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5566,Z1898,Z1898⟩,⟨(R u56 Z2678 56),Z6120,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R Z191 u84 84),Z3877,(R Z7588 u28 28),(R Z191 u84 84)⟩,⟨(R u71 Z1175 71),(R Z4986 u32 32),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u8 8),(R Z5666 u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z2943 57),(R Z6409 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4430 u32 32) u106 106),Z7811,(R u65 Z431 65)⟩,⟨(R (R (R Z1575 u23 23) u27 27) u32 32),(R Z5256 u22 22),(R (R (R Z1575 u23 23) u27 27) u32 32),(R (R (R Z1575 u23 23) u27 27) u32 32)⟩,⟨(R Z2320 u46 46),(R Z5761 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3200 126),Z6650,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4688,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1762 u106 106),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2542 121),Z5862,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3415,(R Z6840 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,Z7170,(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4862 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u46 46),(R (R Z5594 u32 32) u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2729,Z6178,Z2729,Z2729⟩⟩,⟨⟨Z287,Z4006,(R Z7647 u28 28),Z287⟩,⟨(R u91 Z1370 91),(R Z5016 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2089 57),Z5686,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),Z6446,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4477 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1595,(R (R Z5279 u22 22) u107 107),Z1595,Z1595⟩,⟨(R u126 Z2394 126),(R Z5782 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3234 u64 64),Z6708,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z705,Z4746,Z705,Z705⟩,⟨(R Z1817 u107 107),(R Z5391 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2599,Z5966,Z2599,Z2599⟩,⟨Z3454,Z6867,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,Z7277,(R u1 Z41 1)⟩,⟨(R u20 Z986 20),Z4882,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1972,(R (R Z5617 u32 32) u107 107),Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z6226,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4197 u22 22),(R Z7747 u28 28),(R u71 Z321 71)⟩,⟨(R u91 Z1426 91),(R Z5053 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2243 44),(R Z5709 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z3021 57),(R Z6550 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4562 u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u1 Z1675 1),(R Z5302 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2429,(R (R Z5803 u107 107) u117 117),Z2429,Z2429⟩,⟨(R u126 Z3303 126),Z6750,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4783 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1833 44),(R Z5509 u32 32),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2640,Z6006,Z2640,Z2640⟩,⟨Z3566,Z6895,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7381,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z4926 u22 22),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R (R Z5643 u32 32) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u120 120),Z6352,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4288 u90 90),Z7771,(R u71 Z367 71)⟩,⟨Z1487,(R Z5229 u22 22),Z1487,Z1487⟩,⟨(R u44 Z2259 44),Z5737,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3121 u108 108),Z6602,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z620,(R Z4616 u107 107),Z620,Z620⟩,⟨Z1730,(R (R Z5345 u32 32) u90 90),Z1730,Z1730⟩,⟨Z2482,Z5831,Z2482,Z2482⟩,⟨Z3353,Z6797,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z804 80),Z4819,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1865 u108 108),(R Z5538 u117 117),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2661,Z6048,Z2661,Z2661⟩,⟨Z3633,(R Z6999 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7146,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z4847,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5575,Z1919,Z1919⟩,⟨(R u56 Z2683 56),Z6136,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R Z7592 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1244 57),(R Z4993 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,(R Z5671 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2947 57),Z6416,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z453,(R (R Z4435 u32 32) u107 107),Z7824,Z453⟩,⟨(R u91 Z1580 91),(R Z5261 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2334,(R Z5766 u106 106),Z2334,Z2334⟩,⟨(R u126 Z3204 126),Z6661,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4707,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1773,(R (R Z5377 u90 90) u106 106),Z1773,Z1773⟩,⟨Z2560,(R Z5871 u117 117),Z2560,Z2560⟩,⟨Z3424,(R Z6845 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,Z7202,(R u65 Z29 65)⟩,⟨Z956,(R Z4867 u106 106),Z956,Z956⟩,⟨Z1953,(R Z5601 u32 32),Z1953,Z1953⟩,⟨Z2740,(R Z6194 u28 28),Z2740,Z2740⟩⟩,⟨⟨Z291,Z4026,Z7668,Z291⟩,⟨(R u91 Z1376 91),(R Z5022 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5691,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4486,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u80 Z1635 80),(R (R Z5284 u22 22) u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2404,(R Z5789 u107 107),Z2404,Z2404⟩,⟨Z3245,Z6714,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z722 7),(R Z4770 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,(R (R Z5399 u90 90) u117 117),Z1821,Z1821⟩,⟨Z2608,Z5978,Z2608,Z2608⟩,⟨Z3501,Z6875,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,Z7290,(R u1 Z45 1)⟩,⟨Z1041,Z4887,Z1041,Z1041⟩,⟨Z1976,(R (R (R Z5621 u32 32) u107 107) u117 117),Z1976,Z1976⟩,⟨(R u56 Z2827 56),Z6244,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4220 u22 22) u107 107),(R Z7752 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5196 u22 22) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2247 44),(R (R Z5713 u106 106) u117 117),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z3045 121),(R Z6564 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4583 u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1695 65),(R (R Z5308 u22 22) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,(R Z5809 u107 107),Z2437,Z2437⟩,⟨Z3318,Z6757,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z4789 u90 90) u106 106),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1837,(R Z5516 u32 32),Z1837,Z1837⟩,⟨Z2645,Z6018,Z2645,Z2645⟩,⟨Z3589,Z6900,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,Z7499,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R Z4935 u22 22),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R Z5652 u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6370,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4308 u90 90),Z7781,(R u1 Z392 1)⟩,⟨Z1497,(R (R Z5235 u22 22) u32 32),Z1497,Z1497⟩,⟨(R u44 Z2263 44),(R Z5743 u117 117),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6622,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z629,Z4645,Z629,Z629⟩,⟨Z1737,(R (R Z5353 u90 90) u106 106),Z1737,Z1737⟩,⟨(R u80 Z2490 80),Z5841,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3373,Z6801,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z808 80),(R Z4827 u32 32),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1869 u108 108),(R Z5545 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2665,(R Z6062 u28 28),Z2665,Z2665⟩,⟨Z3642,Z7048,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,Z7155,(R u1 Z17 1)⟩,⟨Z873,Z4851,Z873,Z873⟩,⟨(R Z1923 u117 117),(R Z5583 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2695,Z6152,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,Z7605,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),Z5000,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),(R Z5675 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2951 121),Z6424,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R Z4448 u32 32),Z7831,Z462⟩,⟨(R u91 Z1585 91),(R Z5266 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2345,(R Z5772 u106 106),Z2345,Z2345⟩,⟨(R u126 Z3208 126),Z6680,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z684,Z4730,Z684,Z684⟩,⟨Z1790,(R (R Z5382 u90 90) u107 107),Z1790,Z1790⟩,⟨Z2582,Z5926,Z2582,Z2582⟩,⟨Z3430,Z6856,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z7252 u28 28),(R u65 Z33 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z4871 u107 107),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z1959,(R (R (R Z5608 u32 32) u106 106) u107 107),Z1959,Z1959⟩,⟨Z2772,Z6204,Z2772,Z2772⟩⟩,⟨⟨Z296,Z4042,Z7686,Z296⟩,⟨(R u91 Z1384 91),(R Z5027 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2194 44),Z5696,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6484,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z519 u27 27),Z4508,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u80 Z1651 80),(R Z5290 u22 22),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2413,(R Z5794 u107 107),Z2413,Z2413⟩,⟨Z3259,Z6735,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4774 u22 22) u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1825,(R (R Z5404 u90 90) u117 117),Z1825,Z1825⟩,⟨Z2613,(R Z5990 u28 28),Z2613,Z2613⟩,⟨Z3512,Z6885,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,Z7325,(R u65 Z65 65)⟩,⟨(R Z1049 u23 23),Z4892,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1986 7),(R Z5626 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6264,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4240 u22 22) u117 117),(R Z7757 u28 28),(R u71 Z330 71)⟩,⟨Z1461,(R (R Z5200 u22 22) u90 90),Z1461,Z1461⟩,⟨(R u44 Z2251 44),(R Z5719 u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6572,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4592 u107 107),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u65 Z1703 65),(R (R Z5331 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u107 107),(R Z5816 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3322,Z6762,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z796 80),(R Z4794 u90 90),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1848,Z5524,Z1848,Z1848⟩,⟨Z2649,Z6026,Z2649,Z2649⟩,⟨Z3606,Z6915,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7529 u28 28),Z141⟩,⟨(R Z1126 u88 88),(R Z4947 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2022 71),Z5656,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2933 57),Z6382,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4394,Z7796,(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),(R (R Z5241 u22 22) u32 32),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2268 44),Z5752,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6633,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z644,Z4655,Z644,Z644⟩,⟨Z1744,(R Z5357 u90 90),Z1744,Z1744⟩,⟨Z2507,(R Z5848 u117 117),Z2507,Z2507⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z4831 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,(R Z5552 u107 107),Z1874,Z1874⟩,⟨Z2669,Z6092,Z2669,Z2669⟩,⟨Z3651,Z7082,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7161,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4857,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5589 u32 32) u107 107),Z1931,Z1931⟩,⟨(R (R Z2715 u84 84) u120 120),Z6164,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z3986 u90 90),Z7615,(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1312 u28 28),(R (R Z5012 u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2081 u120 120),Z5680,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2955 121),Z6432,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4462 u32 32),Z7842,(R Z487 u90 90)⟩,⟨(R u91 Z1590 91),(R (R (R Z5273 u22 22) u106 106) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2382 126),(R Z5777 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3230,Z6686,Z3230,Z3230⟩⟩,⟨⟨(R u80 Z691 80),(R Z4741 u106 106),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1813 u107 107),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2589,Z5958,Z2589,Z2589⟩,⟨Z3446,Z6862,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,Z7263,(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z977 20) 24),Z4876,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z1963,(R (R Z5612 u32 32) u106 106),Z1963,Z1963⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6214,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4103,(R Z7742 u28 28),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u91 Z1390 91),Z5045,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2200,(R Z5703 u117 117),Z2200,Z2200⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z546,Z4546,Z546,Z546⟩,⟨(R u1 Z1666 1),(R Z5296 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R (R Z5798 u107 107) u117 117),Z2423,Z2423⟩,⟨(R u126 Z3291 126),Z6743,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4778 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1829 44),(R Z5411 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2630,Z5998,Z2630,Z2630⟩,⟨Z3522,(R Z6891 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7357 u28 28),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z4900 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5633 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6284,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4264 u32 32) u90 90),(R Z7762 u28 28),(R u71 Z361 71)⟩,⟨Z1476,(R (R Z5206 u22 22) u90 90),Z1476,Z1476⟩,⟨(R u44 Z2255 44),(R Z5724 u107 107),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3115,Z6584,Z3115,Z3115⟩⟩,⟨⟨Z599,(R Z4603 u107 107),Z599,Z599⟩,⟨Z1723,(R (R Z5340 u32 32) u90 90),Z1723,Z1723⟩,⟨(R Z2453 u107 107),(R Z5824 u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3335,Z6778,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z800 80),(R Z4813 u32 32),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1856,(R Z5528 u117 117),Z1856,Z1856⟩,⟨Z2656,Z6031,Z2656,Z2656⟩,⟨Z3611,(R Z6993 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z185,Z3873,Z7550,Z185⟩,⟨(R u71 Z1169 71),(R Z4979 u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2031,Z5661,Z2031,Z2031⟩,⟨(R u57 Z2939 57),Z6394,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,Z7802,(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R (R Z5246 u22 22) u32 32),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2313,(R (R Z5756 u106 106) u107 107),Z2313,Z2313⟩,⟨(R u126 Z3195 126),Z6642,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z650,Z4668,Z650,Z650⟩,⟨Z1757,(R Z5366 u90 90),Z1757,Z1757⟩,⟨(R u57 Z2522 57),Z5855,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3388,Z6817,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R Z4837 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5560,Z1893,Z1893⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6108,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3668,(R Z7130 u28 28),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7140,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4842,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5567,Z1899,Z1899⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6124,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R Z192 u84 84),Z3878,(R Z7589 u28 28),(R Z192 u84 84)⟩,⟨(R Z1177 u88 88),(R Z4989 u32 32),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2057,(R Z5667 u106 106),Z2057,Z2057⟩,⟨(R u57 Z2944 57),(R Z6410 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z436,(R (R Z4431 u32 32) u106 106),Z7818,Z436⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5257 u22 22),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2323,(R Z5762 u106 106),Z2323,Z2323⟩,⟨(R u126 Z3201 126),Z6652,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4695 u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u106 106),(R (R Z5374 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2547 121),(R Z5864 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3417,(R Z6841 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,Z7171,(R u65 Z26 65)⟩,⟨Z917,(R Z4863 u106 106),Z917,Z917⟩,⟨(R Z1948 u46 46),(R Z5596 u32 32),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2731,Z6180,Z2731,Z2731⟩⟩,⟨⟨Z288,(R Z4010 u106 106),(R Z7650 u28 28),Z288⟩,⟨(R u91 Z1372 91),(R (R Z5017 u106 106) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2095 57),Z5687,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),Z6448,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4478 u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1597 91),(R (R Z5280 u22 22) u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2401,(R (R Z5784 u106 106) u117 117),Z2401,Z2401⟩,⟨(R Z3235 u64 64),Z6710,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4747 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R (R Z5393 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2602,Z5968,Z2602,Z2602⟩,⟨Z3455,Z6868,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z7278,(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z989 20) 24),Z4883,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z1973,(R (R Z5618 u32 32) u107 107),Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z6228,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4214 u22 22) u106 106),(R Z7748 u28 28),(R u71 Z322 71)⟩,⟨(R u91 Z1427 91),Z5056,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2244 44),(R Z5710 u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u57 Z3029 57),(R Z6552 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4564 u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1689 65),(R (R Z5303 u22 22) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,(R Z5805 u107 107),Z2430,Z2430⟩,⟨(R u126 Z3306 126),Z6751,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z785 80),(R (R Z4786 u32 32) u90 90),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1834,(R (R Z5511 u32 32) u106 106),Z1834,Z1834⟩,⟨Z2642,Z6008,Z2642,Z2642⟩,⟨Z3568,Z6896,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R Z7491 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R (R Z4927 u22 22) u106 106),Z1109,Z1109⟩,⟨(R u71 Z2010 71),(R Z5645 u32 32),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2877 u117 117),(R Z6362 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4295 u90 90),Z7775,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1490,(R (R Z5231 u22 22) u117 117),Z1490,Z1490⟩,⟨(R u44 Z2260 44),(R Z5739 u117 117),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3123 u108 108),Z6608,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z621,(R Z4618 u107 107),Z621,Z621⟩,⟨Z1734,(R (R (R Z5348 u32 32) u90 90) u117 117),Z1734,Z1734⟩,⟨(R u80 Z2484 80),(R Z5833 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3355,Z6798,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z805 80),(R Z4822 u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1866 u108 108),Z5540,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2662,Z6050,Z2662,Z2662⟩,⟨Z3635,Z7007,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,Z7147,(R u1 Z14 1)⟩,⟨Z859,Z4848,Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z5577 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6142,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4994,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2069,(R Z5672 u107 107),Z2069,Z2069⟩,⟨(R u57 Z2948 57),Z6418,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z454,(R Z4442 u32 32),Z7825,Z454⟩,⟨Z1581,(R Z5262 u22 22),Z1581,Z1581⟩,⟨Z2336,(R Z5767 u106 106),Z2336,Z2336⟩,⟨(R u126 Z3205 126),Z6664,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z681 80),(R Z4715 u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1787,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1787,Z1787⟩,⟨Z2576,Z5874,Z2576,Z2576⟩,⟨Z3425,(R Z6846 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7213,(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R Z4868 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,(R Z5602 u32 32),Z1954,Z1954⟩,⟨Z2741,(R Z6196 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z293,(R Z4033 u117 117),Z7671,Z293⟩,⟨(R u91 Z1378 91),(R Z5023 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2151 44),Z5692,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2964 121),Z6468,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z515,Z4489,Z515,Z515⟩,⟨(R u80 Z1638 80),(R Z5285 u22 22),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2407,(R Z5790 u107 107),Z2407,Z2407⟩,⟨Z3247,Z6724,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4771 u22 22) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,(R Z5401 u90 90),Z1822,Z1822⟩,⟨Z2610,Z5980,Z2610,Z2610⟩,⟨Z3503,Z6876,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z7291,(R u65 Z62 65)⟩,⟨(R (R Z1044 u22 22) u23 23),Z4888,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z1977,(R (R Z5623 u32 32) u107 107),Z1977,Z1977⟩,⟨(R u56 Z2830 56),Z6248,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4226 u22 22),(R Z7753 u28 28),(R u71 Z327 71)⟩,⟨Z1447,(R (R Z5197 u22 22) u90 90),Z1447,Z1447⟩,⟨(R u44 Z2248 44),(R Z5715 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z3046 121),(R Z6565 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4584 u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1698 65),(R (R Z5309 u22 22) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,(R Z5810 u107 107),Z2441,Z2441⟩,⟨Z3319,Z6758,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z4790 u90 90) u107 107),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u44 Z1838 44),(R Z5519 u32 32),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2646,Z6020,Z2646,Z2646⟩,⟨Z3591,Z6909,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R Z7524 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u88 88),(R Z4940 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2018 71),(R Z5653 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6374,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4370 u32 32),Z7785,(R u1 Z398 1)⟩,⟨Z1498,(R (R (R Z5237 u22 22) u32 32) u106 106),Z1498,Z1498⟩,⟨(R u44 Z2264 44),Z5745,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6626,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z631,Z4646,Z631,Z631⟩,⟨Z1738,(R (R Z5354 u90 90) u107 107),Z1738,Z1738⟩,⟨(R u80 Z2495 80),(R Z5843 u117 117),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3375,Z6804,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4828 u32 32) u106 106),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1870 u108 108),(R (R Z5547 u106 106) u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2666,Z6068,Z2666,Z2666⟩,⟨Z3644,Z7051,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7156,(R u1 Z18 1)⟩,⟨(R u20 Z879 20),Z4852,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨Z2700,Z6158,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3974,Z7607,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5002 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,(R (R Z5676 u107 107) u117 117),Z2078,Z2078⟩,⟨(R u121 Z2952 121),Z6426,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z464,(R Z4450 u32 32),Z7832,Z464⟩,⟨(R u91 Z1586 91),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2346,(R Z5773 u106 106),Z2346,Z2346⟩,⟨(R u126 Z3209 126),Z6682,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z685,Z4732,Z685,Z685⟩,⟨Z1791,(R (R Z5383 u90 90) u107 107),Z1791,Z1791⟩,⟨Z2584,Z5950,Z2584,Z2584⟩,⟨Z3441,Z6858,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7254 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R (R Z4872 u107 107) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1960,(R (R Z5609 u32 32) u106 106),Z1960,Z1960⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6206,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4046,(R Z7736 u28 28),(R u7 Z308 7)⟩,⟨(R u91 Z1386 91),(R Z5028 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2196 44),(R Z5698 u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6488,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4514 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1654 u88 88),(R Z5291 u22 22),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2415,(R Z5795 u107 107),Z2415,Z2415⟩,⟨Z3260,(R Z6738 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4775 u22 22) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u44 Z1826 44),(R Z5406 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2619,(R Z5992 u28 28),Z2619,Z2619⟩,⟨Z3517,Z6887,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7326,(R u65 Z66 65)⟩,⟨Z1051,Z4896,Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z5627 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z6268,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z331 71),(R Z4246 u22 22),(R Z7758 u28 28),(R u71 Z331 71)⟩,⟨(R Z1469 u30 30),(R (R Z5201 u22 22) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2252 44),(R Z5720 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6576,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z586,(R Z4594 u107 107),Z586,Z586⟩,⟨(R u65 Z1704 65),(R Z5332 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u107 107),(R Z5819 u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3323,Z6765,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4795 u90 90) u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1850,Z5525,Z1850,Z1850⟩,⟨Z2651,Z6028,Z2651,Z2651⟩,⟨Z3608,Z6930,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3864,(R Z7530 u28 28),(R u20 Z161 20)⟩,⟨Z1127,(R (R Z4948 u90 90) u117 117),Z1127,Z1127⟩,⟨(R u71 Z2023 71),Z5657,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),Z6384,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,Z7798,(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),(R (R Z5242 u22 22) u32 32),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,(R (R Z5753 u106 106) u107 107),Z2295,Z2295⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6634,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z646,(R Z4658 u117 117),Z646,Z646⟩,⟨Z1750,(R Z5361 u90 90),Z1750,Z1750⟩,⟨(R u57 Z2509 57),(R Z5849 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3384,Z6812,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),(R Z4832 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z5553 u107 107),Z1879,Z1879⟩,⟨(R u20 Z2670 20),Z6098,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3661,(R Z7097 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7162,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4859 u106 106) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1936,(R Z5591 u32 32),Z1936,Z1936⟩,⟨(R (R Z2717 u84 84) u120 120),Z6166,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z269 u8 8),Z3994,Z7616,(R Z269 u8 8)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5013 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2082 u120 120),Z5681,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4463 u32 32),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1591 91),(R (R Z5275 u22 22) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2384 126),(R Z5778 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3231,Z6688,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z692 80),(R Z4742 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1814,(R (R Z5388 u90 90) u107 107),Z1814,Z1814⟩,⟨Z2590,Z5960,Z2590,Z2590⟩,⟨Z3447,Z6863,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,Z7266,(R u1 Z38 1)⟩,⟨(R u20 Z980 20),Z4877,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1968,(R (R (R Z5613 u32 32) u106 106) u117 117),Z1968,Z1968⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6216,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨(R u91 Z1391 91),(R Z5047 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2206,(R Z5704 u117 117),Z2206,Z2206⟩,⟨Z3018,(R Z6542 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4548,Z548,Z548⟩,⟨(R u1 Z1668 1),(R Z5297 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2425,(R Z5800 u107 107),Z2425,Z2425⟩,⟨(R u126 Z3293 126),Z6745,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4779 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,(R (R Z5413 u90 90) u117 117),Z1830,Z1830⟩,⟨Z2632,Z6000,Z2632,Z2632⟩,⟨Z3524,Z6892,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7360 u28 28),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),Z4903,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5636 u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6288,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4274 u90 90) u106 106),(R Z7766 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1481,(R Z5223 u22 22),Z1481,Z1481⟩,⟨(R u44 Z2256 44),Z5730,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3118 u108 108),Z6592,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z609,(R (R Z4606 u107 107) u117 117),Z609,Z609⟩,⟨Z1724,(R (R (R Z5342 u32 32) u90 90) u106 106),Z1724,Z1724⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3341,Z6793,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z801 80),Z4814,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1857,Z5530,Z1857,Z1857⟩,⟨Z2657,Z6032,Z2657,Z2657⟩,⟨Z3613,(R Z6994 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3874,(R Z7568 u28 28),(R Z188 u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z4981 u32 32) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),(R (R Z5663 u106 106) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2940 57),Z6398,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4416,Z7803,(R u65 Z427 65)⟩,⟨Z1553,(R (R Z5248 u22 22) u106 106),Z1553,Z1553⟩,⟨(R Z2316 u46 46),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z651,Z4670,Z651,Z651⟩,⟨(R Z1759 u106 106),(R Z5367 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u57 Z2524 57),Z5856,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3390,(R Z6819 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4838,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z5562 u117 117),Z1894,Z1894⟩,⟨(R u20 Z2675 20),Z6114,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3671,(R Z7132 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7144,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4843,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5570,Z1902,Z1902⟩,⟨(R u20 Z2681 20),(R Z6130 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z194,Z3879,(R Z7590 u28 28),Z194⟩,⟨Z1235,Z4991,Z1235,Z1235⟩,⟨Z2058,(R (R Z5668 u106 106) u117 117),Z2058,Z2058⟩,⟨(R u57 Z2945 57),(R Z6411 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R (R Z4433 u32 32) u107 107),Z7821,Z440⟩,⟨(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R Z5258 u22 22) u106 106),(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R (R Z1578 u23 23) u27 27) u32 32)⟩,⟨Z2325,(R Z5763 u106 106),Z2325,Z2325⟩,⟨(R u126 Z3202 126),Z6653,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4703,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1764 u106 106),(R (R Z5375 u90 90) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2548 121),(R Z5865 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3420,(R Z6842 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,Z7172,(R u65 Z27 65)⟩,⟨(R (R Z943 u23 23) u27 27),(R (R Z4864 u106 106) u117 117),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z1951,(R Z5597 u32 32),Z1951,Z1951⟩,⟨Z2735,Z6184,Z2735,Z2735⟩⟩,⟨⟨Z289,(R Z4014 u107 107),Z7662,Z289⟩,⟨(R u91 Z1373 91),(R Z5019 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),(R Z6456 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4479 u107 107),Z493,Z493⟩,⟨(R u91 Z1598 91),(R (R (R Z5281 u22 22) u107 107) u117 117),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2402,(R (R Z5785 u106 106) u117 117),Z2402,Z2402⟩,⟨Z3243,Z6712,Z3243,Z3243⟩⟩,⟨⟨(R u7 Z719 7),Z4749,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z5395 u90 90),Z1819,Z1819⟩,⟨Z2605,Z5974,Z2605,Z2605⟩,⟨Z3456,Z6869,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,Z7281,(R u1 Z43 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z4884,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1974,(R (R Z5619 u32 32) u107 107),Z1974,Z1974⟩,⟨Z2825,Z6232,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4216 u22 22) u106 106),(R Z7749 u28 28),(R u71 Z324 71)⟩,⟨(R u91 Z1430 91),(R (R Z5194 u22 22) u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2245 44),(R Z5711 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z3030 57),(R Z6560 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z574,(R Z4571 u106 106),Z574,Z574⟩,⟨(R u65 Z1692 65),(R Z5305 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,(R Z5806 u107 107),Z2431,Z2431⟩,⟨(R Z3315 u120 120),(R Z6754 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4787 u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u44 Z1835 44),(R (R Z5512 u32 32) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2643,Z6010,Z2643,Z2643⟩,⟨Z3569,Z6898,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,Z7494,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R Z4931 u22 22),Z1110,Z1110⟩,⟨(R u71 Z2012 71),(R Z5646 u32 32),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2881 56),(R Z6364 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z7777,Z387⟩,⟨Z1495,(R Z5233 u22 22),Z1495,Z1495⟩,⟨(R u44 Z2261 44),Z5741,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3124,Z6610,Z3124,Z3124⟩⟩,⟨⟨Z625,Z4631,Z625,Z625⟩,⟨Z1735,(R (R Z5350 u32 32) u90 90),Z1735,Z1735⟩,⟨Z2488,(R Z5834 u117 117),Z2488,Z2488⟩,⟨Z3359,Z6799,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z806 80),Z4824,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1867,(R (R Z5542 u106 106) u107 107),Z1867,Z1867⟩,⟨Z2663,Z6052,Z2663,Z2663⟩,⟨Z3637,Z7040,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,Z7151,(R u1 Z15 1)⟩,⟨Z864,(R Z4849 u106 106),Z864,Z864⟩,⟨(R Z1921 u117 117),Z5580,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6144,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R Z7595 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4995,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2071,(R Z5673 u107 107),Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z6420,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z456,(R Z4443 u32 32),Z7826,Z456⟩,⟨Z1582,(R Z5263 u22 22),Z1582,Z1582⟩,⟨Z2342,(R Z5768 u106 106),Z2342,Z2342⟩,⟨(R u126 Z3206 126),Z6672,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4716 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1788,(R (R Z5380 u90 90) u106 106),Z1788,Z1788⟩,⟨Z2579,Z5890,Z2579,Z2579⟩,⟨Z3427,(R Z6847 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7217 u28 28),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R Z4869 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1956,(R Z5603 u32 32),Z1956,Z1956⟩,⟨Z2743,Z6200,Z2743,Z2743⟩⟩,⟨⟨Z294,(R Z4035 u117 117),Z7672,Z294⟩,⟨(R u91 Z1379 91),(R Z5024 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2161 u46 46),Z5693,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2965,Z6472,Z2965,Z2965⟩⟩,⟨⟨(R Z517 u27 27),Z4491,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u80 Z1642 80),(R Z5286 u22 22),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2408,(R Z5791 u107 107),Z2408,Z2408⟩,⟨Z3257,Z6731,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z725 7),(R Z4772 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1823 44),(R Z5402 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2611,Z5982,Z2611,Z2611⟩,⟨Z3505,Z6882,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,Z7292,(R u65 Z63 65)⟩,⟨(R (R Z1046 u22 22) u23 23),Z4889,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u7 Z1981 7),(R (R Z5624 u32 32) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2833 56),(R Z6256 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4232 u22 22),(R Z7754 u28 28),(R u71 Z328 71)⟩,⟨Z1458,(R (R (R Z5198 u22 22) u90 90) u106 106),Z1458,Z1458⟩,⟨(R u44 Z2249 44),(R Z5716 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6566 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z580,(R Z4586 u106 106),Z580,Z580⟩,⟨(R u65 Z1700 65),(R Z5312 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,(R (R Z5812 u107 107) u117 117),Z2443,Z2443⟩,⟨Z3320,Z6759,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z794 80),(R Z4792 u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1845,(R Z5522 u106 106),Z1845,Z1845⟩,⟨Z2647,Z6022,Z2647,Z2647⟩,⟨Z3593,Z6911,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7526 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u88 88),(R (R Z4943 u90 90) u107 107),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2019 71),(R Z5654 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6378,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u1 Z404 1),Z4376,Z7790,(R u1 Z404 1)⟩,⟨Z1499,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1499,Z1499⟩,⟨(R u44 Z2266 44),(R Z5748 u117 117),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6628,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z632,Z4650,Z632,Z632⟩,⟨Z1739,(R Z5355 u90 90),Z1739,Z1739⟩,⟨(R u80 Z2500 80),Z5845,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3376,(R Z6808 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z4829 u32 32) u107 107),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1871,(R Z5549 u106 106),Z1871,Z1871⟩,⟨(R u56 Z2667 56),Z6076,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3645,Z7066,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,Z7157,(R u65 Z19 65)⟩,⟨Z897,Z4853,Z897,Z897⟩,⟨Z1925,(R Z5587 u32 32),Z1925,Z1925⟩,⟨Z2706,Z6160,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3982 u22 22),Z7612,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5003 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2079 u120 120),(R Z5678 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2953 121),Z6428,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,(R Z4451 u32 32),Z7835,Z467⟩,⟨Z1588,(R (R Z5269 u22 22) u106 106),Z1588,Z1588⟩,⟨Z2347,(R Z5774 u106 106),Z2347,Z2347⟩,⟨(R u126 Z3210 126),Z6684,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4734 u22 22),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1794,(R (R Z5384 u90 90) u107 107),Z1794,Z1794⟩,⟨Z2585,Z5954,Z2585,Z2585⟩,⟨Z3443,Z6860,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R Z7255 u28 28),Z35⟩,⟨(R u20 Z974 20),(R Z4874 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1961,(R (R Z5610 u32 32) u106 106),Z1961,Z1961⟩,⟨(R u62 Z2777 62),Z6208,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4054 u22 22),(R Z7739 u28 28),(R u7 Z310 7)⟩,⟨(R u91 Z1388 91),Z5034,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2197 44),Z5700,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6492,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4520 u107 107),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1659,(R Z5292 u22 22),Z1659,Z1659⟩,⟨Z2417,(R Z5796 u107 107),Z2417,Z2417⟩,⟨Z3261,Z6740,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4776 u22 22),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u44 Z1827 44),(R Z5407 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2620,Z5994,Z2620,Z2620⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,Z7337,(R u65 Z67 65)⟩,⟨Z1054,Z4897,Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R Z5628 u32 32) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,Z6272,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z332 71),(R Z4248 u22 22),(R Z7760 u28 28),(R u71 Z332 71)⟩,⟨(R Z1470 u30 30),(R (R Z5202 u22 22) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2253 44),(R (R Z5721 u107 107) u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z589 80),(R Z4596 u107 107),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1706,(R Z5333 u90 90),Z1706,Z1706⟩,⟨Z2451,Z5821,Z2451,Z2451⟩,⟨Z3326,Z6767,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z798 80),(R Z4797 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1851,Z5526,Z1851,Z1851⟩,⟨Z2652,Z6029,Z2652,Z2652⟩,⟨Z3609,(R Z6961 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3866,Z7539,(R Z163 u8 8)⟩,⟨(R Z1128 u88 88),(R Z4950 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2024,Z5658,Z2024,Z2024⟩,⟨(R u57 Z2936 57),Z6390,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4403,Z7800,(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,(R (R Z5754 u106 106) u107 107),Z2308,Z2308⟩,⟨(R u62 Z3181 62),Z6636,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z647,Z4666,Z647,Z647⟩,⟨Z1751,(R (R Z5363 u90 90) u106 106),Z1751,Z1751⟩,⟨(R u57 Z2512 57),Z5852,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3385,Z6813,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4834 u32 32) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1885,(R (R Z5555 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u56 Z2671 56),Z6100,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3663,Z7100,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z7165,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z4860 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5592 u32 32),Z1937,Z1937⟩,⟨(R (R Z2718 u84 84) u120 120),Z6168,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z3999 u32 32),Z7617,(R (R Z270 u8 8) u22 22)⟩,⟨(R u91 Z1368 91),(R Z5014 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2083,(R Z5683 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6442,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4464 u32 32),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1592 91),(R (R Z5276 u22 22) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2388 126),(R (R Z5779 u106 106) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3232 u64 64),Z6702,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z693 80),Z4743,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1815 u107 107),(R (R Z5389 u90 90) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2596,Z5962,Z2596,Z2596⟩,⟨Z3449,Z6864,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,Z7267,(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z4879 u117 117),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z1969,(R (R Z5615 u32 32) u106 106),Z1969,Z1969⟩,⟨(R u62 Z2789 62),Z6222,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R Z7745 u28 28),(R u71 Z319 71)⟩,⟨(R u91 Z1392 91),Z5050,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2207,Z5707,Z2207,Z2207⟩,⟨(R u57 Z3019 57),(R Z6544 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4554 u106 106) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u1 Z1672 1),(R (R Z5299 u22 22) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,(R Z5801 u107 107),Z2426,Z2426⟩,⟨(R u126 Z3294 126),Z6747,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4780 u22 22) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R (R Z5414 u90 90) u117 117),Z1831,Z1831⟩,⟨Z2634,Z6002,Z2634,Z2634⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7364,(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R (R Z4921 u22 22) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5637 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6292,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4280 u90 90) u107 107),(R Z7767 u28 28),(R u71 Z364 71)⟩,⟨Z1484,(R Z5224 u22 22),Z1484,Z1484⟩,⟨(R u44 Z2257 44),Z5732,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3119,Z6596,Z3119,Z3119⟩⟩,⟨⟨Z615,(R Z4614 u107 107),Z615,Z615⟩,⟨Z1726,(R (R (R Z5343 u32 32) u90 90) u107 107),Z1726,Z1726⟩,⟨(R u44 Z2459 44),Z5827,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3351,Z6794,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z802 80),(R Z4816 u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1860,Z5531,Z1860,Z1860⟩,⟨Z2658,Z6040,Z2658,Z2658⟩,⟨Z3620,(R Z6995 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z189,Z3875,Z7571,Z189⟩,⟨(R u71 Z1172 71),(R (R Z4982 u32 32) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),(R Z5664 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2941 57),Z6400,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4422 u32 32),Z7806,(R u65 Z428 65)⟩,⟨Z1569,(R (R Z5249 u22 22) u107 107),Z1569,Z1569⟩,⟨(R Z2318 u46 46),(R (R Z5759 u106 106) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3198 126),Z6646,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,Z4675,Z652,Z652⟩,⟨(R Z1760 u106 106),(R Z5371 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2535 121),(R Z5858 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3412,Z6822,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),(R Z4839 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,Z5564,Z1895,Z1895⟩,⟨(R u20 Z2676 20),Z6116,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3675,(R Z7134 u28 28),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35744 ok35744)
