import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s19102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 891787497707929608) (lf 90117) (lf 90117)) (lf 1351139264859291660) (lf 14899888326) (lf 3359067)) (node (node (lf 1269899) (lf 8191120057635816423436) (lf 1269899) (lf 1269899)) (lf 12953526425) (lf 17114587343) (lf 837764092583575563)) (node (node (lf 10182836929063844724740) (lf 5906137120) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 4765294659) (lf 8523800679) (lf 10200973336)) (node (lf 120958896734348) (lf 5436465227) (lf 3293463) (lf 9372062984415078187066))) (node (node (node (lf 1138823) (lf 101164197281800) (lf 1138823) (lf 1138823)) (lf 7449600047) (lf 52232909840411) (lf 3482023)) (node (node (lf 385035) (lf 891794094777696276) (lf 385035) (lf 385035)) (lf 855787295844221098) (lf 140752589668560) (lf 1138740)) (node (node (lf 10671562903) (lf 101166881472560) (lf 10671562903) (lf 10671562903)) (lf 13490512067) (lf 17181671612) (lf 136349643374616)) (node (lf 14966841503) (lf 16040714443) (lf 3326247) (lf 9150593976835685220424))) (node (node (node (lf 1122437) (lf 6124985642184786214924) (lf 1122437) (lf 1122437)) (lf 106114751766673) (lf 6241869909) (lf 3473789)) (node (node (lf 1433759) (lf 747680007421476886) (lf 1433759) (lf 1433759)) (lf 11732696719070832476190) (lf 1949898) (lf 1008916276754251848)) (node (node (lf 10330573015638421454856) (lf 104465953390654) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 48933703852041) (lf 17249018081) (lf 9371846803936382615596)) (node (lf 11476983971) (lf 123709085524113) (lf 3440955) (lf 126458065109076))) (node (node (node (lf 79791760533807327459983364) (lf 828747003226963980) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 169332575739954) (lf 53332690034767) (lf 981868290710913048)) (node (node (lf 11879456905) (lf 7453250302382673575962) (lf 11879456905) (lf 11879456905)) (lf 9371810785588751483038) (lf 1144045712428351662) (lf 1117012563415990362)) (node (lf 14698111123) (lf 1679437) (lf 3293449) (lf 1117009263874179124)) (node (lf 162730942472230) (lf 14698569875) (lf 3260743) (lf 7453115184498247565320)))) (node (node (node (node (lf 155659) (lf 747672309497905160) (lf 155659) (lf 155659)) (lf 11879686285) (lf 122059885166742) (lf 3539291)) (node (node (lf 9887652990688889487364) (lf 792710506137124876) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 136352328261784) (lf 53332690018385) (lf 954857684640038923)) (node (node (lf 10268876933) (lf 101166210547750) (lf 10268876933) (lf 10268876933)) (lf 14161600707) (lf 1693419988264583256) (lf 8265042148516679974936)) (node (lf 4228128799) (lf 5302214727) (lf 3522841) (lf 123158187999296))) (node (node (node (lf 1335435) (lf 936823494653018120) (lf 1335435) (lf 1335435)) (lf 16040468655) (lf 104576584816600607743361050) (lf 3408249)) (node (node (lf 81605370723245044590002182) (lf 7010555462912068419604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 855786745484361882) (lf 61029808136231) (lf 900822184887795723)) (node (node (lf 1253401) (lf 855780690787549232) (lf 1253401) (lf 1253401)) (lf 15503777987) (lf 14093884496544902529086) (lf 12482723880)) (node (lf 53330676293657) (lf 1712209) (lf 3309867) (lf 139651399532616))) (node (node (node (lf 1105927) (lf 7010429357724455305228) (lf 1105927) (lf 1105927)) (lf 864788446912544912) (lf 6241820749) (lf 3383707)) (node (node (lf 1187857) (lf 7305766419586253045782) (lf 1187857) (lf 1187857)) (lf 140200686117051) (lf 7315497005) (lf 13422911560)) (node (node (lf 84122707067016) (lf 936857586492899398) (lf 84122707067016) (lf 84122707067016)) (lf 14027399305) (lf 3187075) (lf 126455380754476)) (node (lf 1417349) (lf 1008921229322158224) (lf 3244351) (lf 9371954915616207143002))) (node (node (node (lf 110511187435657) (lf 8191048000041778364428) (lf 110511187435657) (lf 110511187435657)) (lf 12416606375) (lf 12913288357932668928030) (lf 10201653272)) (node (node (lf 1812111379) (lf 909811793030365210) (lf 1812111379) (lf 1812111379)) (lf 175926223028256) (lf 974899) (lf 15436144742)) (node (lf 8043618172539877081226) (lf 42336231399437) (lf 3162383) (lf 16643981364)) (node (lf 10994520702000933650442) (lf 102762974726248130400632900) (lf 3244363) (lf 666607513789169672)))) (node (node (node (node (lf 548883) (lf 828759097586614280) (lf 548883) (lf 548883)) (lf 3288719399) (lf 66526426865737) (lf 3375457)) (node (node (lf 13758505101) (lf 8781559983183671934988) (lf 13758505101) (lf 13758505101)) (lf 11585104751532957909018) (lf 12986944728738600517712) (lf 102258474123275)) (node (node (lf 954846693886673028) (lf 891803991590617126) (lf 954846693886673028) (lf 954846693886673028)) (lf 46734412161093) (lf 1040507) (lf 8265096191712208519192)) (node (lf 4228112407) (lf 7449731143) (lf 3211553) (lf 8043699260418551283784))) (node (node (node (lf 1597603) (lf 891787498916200456) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 120410684874907) (lf 3506553)) (node (node (lf 1433745) (lf 891794095985967124) (lf 1433745) (lf 1433745)) (lf 12953559213) (lf 131407143297191) (lf 12482723847)) (node (node (lf 18143619768329) (lf 7674737344151785357360) (lf 18143619768329) (lf 18143619768329)) (lf 48933166964805) (lf 140203773386943) (lf 14227767336)) (node (lf 10625756967207516225552) (lf 12396644407632502292496) (lf 3375413) (lf 9371927886321861476428))) (node (node (node (lf 581639) (lf 7674512144379207122956) (lf 581639) (lf 581639)) (lf 3959857203) (lf 1810651) (lf 3539327)) (node (node (lf 3288473609) (lf 891795195497594902) (lf 3288473609) (lf 3288473609)) (lf 140200686117039) (lf 1648386740299874350) (lf 13690830859)) (node (node (lf 1269787) (lf 108857557303364) (lf 1269787) (lf 1269787)) (lf 12175256455500821782538) (lf 3350935) (lf 1144016568389681204)) (node (lf 88859811084653856798556166) (lf 1745107) (lf 3408193) (lf 9371981940512506298464))) (node (node (node (lf 900803497552822404) (lf 891789696731185164) (lf 900803497552822404) (lf 900803497552822404)) (lf 12416508055) (lf 15101321423) (lf 116553870016523)) (node (node (lf 14161191059) (lf 891806189405683744) (lf 14161191059) (lf 14161191059)) (lf 141300197744817) (lf 111830139851395718072385586) (lf 16643981323)) (node (lf 12684845197) (lf 100344827939109294114897932) (lf 3293455) (lf 9150449853951027707962)) (node (lf 12550791339) (lf 120960574963860) (lf 3244369) (lf 666607517547266056)))) (node (node (node (node (lf 1138821) (lf 792708307113869320) (lf 1138821) (lf 1138821)) (lf 4228243499) (lf 53332287234073) (lf 3539297)) (node (node (lf 7527046280383705464964) (lf 675621313871790100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105015911276715) (lf 141302345490641) (lf 119852807651339)) (node (node (lf 1252017190694215686) (lf 999890383050309670) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 98531217785703672605851654) (lf 1711434936395595868) (lf 123155503644696)) (node (lf 12819095707) (lf 14966989007) (lf 3211559) (lf 116561655005256))) (node (node (node (lf 4630585349) (lf 1071931485487562760) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 990912328639266970) (lf 3375485)) (node (node (lf 1695883) (lf 891795194289324054) (lf 1695883) (lf 1695883)) (lf 35738356244527) (lf 16711999689) (lf 900825487650652224)) (node (node (lf 48930482233365) (lf 936845485422542896) (lf 48930482233365) (lf 48930482233365)) (lf 48933166964745) (lf 140203706269886) (lf 17046683688)) (node (lf 6644097059) (lf 123709085573321) (lf 3506485) (lf 136353133035596))) (node (node (node (lf 1630343) (lf 6272568601973985820684) (lf 1630343) (lf 1630343)) (lf 1466531) (lf 14832804045) (lf 774702701744422923)) (node (node (lf 5436219409) (lf 909811792090497050) (lf 5436219409) (lf 5436219409)) (lf 17114325179) (lf 16040911023) (lf 1117009264881107028)) (node (node (lf 10671579283) (lf 936857580050448454) (lf 10671579283) (lf 10671579283)) (lf 13893198019) (lf 3178761) (lf 1144024264971190324)) (node (lf 15503515811) (lf 1794259) (lf 3547567) (lf 139654620758136))) (node (node (node (lf 221195) (lf 7674593209172499939340) (lf 221195) (lf 221195)) (lf 104465954128022) (lf 140202833862815) (lf 1138728)) (node (node (lf 14161240211) (lf 111063023042592) (lf 14161240211) (lf 14161240211)) (lf 1153027620231151800) (lf 958549) (lf 900803493189976088)) (node (lf 120956615032972) (lf 990906280989769868) (lf 3162391) (lf 119859250413626)) (node (lf 59926672416811) (lf 14967005383) (lf 3424597) (lf 675614716802023432))))) (node (node (node (node (node (lf 155653) (lf 936823494652723208) (lf 155653) (lf 155653)) (lf 11879686315) (lf 14899888278) (lf 3391835)) (node (node (lf 1400971) (lf 792710504794947596) (lf 1400971) (lf 1400971)) (lf 16711688377) (lf 17114587295) (lf 864785690750451723)) (node (node (lf 10182981044251920580612) (lf 936857579513495584) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 5033730115) (lf 2039929) (lf 102264782405656)) (node (lf 1302559) (lf 5436465223) (lf 3326231) (lf 109964048269376))) (node (node (node (lf 1204359) (lf 855758701897170952) (lf 1204359) (lf 1204359)) (lf 11879702699) (lf 104576584825608357357961290) (lf 3359091)) (node (node (lf 647179) (lf 81369766297620) (lf 647179) (lf 647179)) (lf 855787295844221082) (lf 140752589652176) (lf 139646432870411)) (node (node (lf 1253527) (lf 891813893100847152) (lf 1253527) (lf 1253527)) (lf 13893181639) (lf 2089087) (lf 139648178307096)) (node (lf 999903581552459926) (lf 14966972615) (lf 3424553) (lf 126457259802696))) (node (node (node (lf 10000375941) (lf 6272559594774731063308) (lf 10000375941) (lf 10000375941)) (lf 864788446912544912) (lf 6241869901) (lf 3506557)) (node (node (lf 1695903) (lf 792716002353086486) (lf 1695903) (lf 1695903)) (lf 12953575611) (lf 1949866) (lf 13422362631)) (node (node (lf 10330573015638421438472) (lf 108863999754308) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 14027399367) (lf 17249018049) (lf 116559775957036)) (node (lf 12013854883) (lf 1008921229322191048) (lf 3506491) (lf 136353669906516))) (node (node (node (lf 79791760605864921497911300) (lf 7010456379322219577356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1387172460461703188) (lf 69825498701915) (lf 1008889888475185176)) (node (node (lf 14026940553) (lf 7674611231267590848538) (lf 14026940553) (lf 14026940553)) (lf 1581121) (lf 1007735) (lf 1144034160575987723)) (node (lf 14698373275) (lf 44535388921925) (lf 3326217) (lf 14630469684)) (node (lf 162730942472200) (lf 48933972369429) (lf 3293511) (lf 7674476113383164837896)))) (node (node (node (node (lf 286731) (lf 7305658325498614562824) (lf 286731) (lf 286731)) (lf 846773498580123788) (lf 53332287332425) (lf 3277151)) (node (node (lf 9887797105876965343236) (lf 7453340366678639755276) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1531963) (lf 53332690018337) (lf 981879282806915083)) (node (node (lf 14295441557) (lf 891803990382641190) (lf 14295441557) (lf 14295441557)) (lf 14161633475) (lf 206716307144792) (lf 109961363914776)) (node (lf 6375612447) (lf 6375989323) (lf 3195163) (lf 126456722931776))) (node (node (node (lf 1597579) (lf 74772696825864) (lf 1597579) (lf 1597579)) (lf 11745452199) (lf 122610245066955) (lf 3424633)) (node (node (lf 1187979) (lf 101165002588180) (lf 1187979) (lf 1187979)) (lf 12953559227) (lf 16040911047) (lf 918836583665713163)) (node (node (lf 18143619768341) (lf 891809487940780080) (lf 18143619768341) (lf 18143619768341)) (lf 8486430125394151096454) (lf 14093884496544902398014) (lf 12885426216)) (node (lf 53330676293649) (lf 53331750395977) (lf 3391789) (lf 116561923440716))) (node (node (node (lf 73735) (lf 666609715228344332) (lf 73735) (lf 73735)) (lf 105564995960976) (lf 15101305051) (lf 3408255)) (node (node (lf 1140957193) (lf 891795194289618966) (lf 1140957193) (lf 1140957193)) (lf 12953575599) (lf 1957999) (lf 1117002667811340360)) (node (node (lf 101165338640532) (lf 108863999901766) (lf 101165338640532) (lf 101165338640532)) (lf 114362699792520) (lf 3195139) (lf 136350985551916)) (node (lf 11544051844) (lf 1008921229187940496) (lf 3277119) (lf 136354072559706))) (node (node (node (lf 684626317392527492) (lf 8781343810401557757964) (lf 684626317392527492) (lf 684626317392527492)) (lf 12416606359) (lf 15101321435) (lf 10200743947)) (node (node (lf 1812127763) (lf 891803990382395424) (lf 1812127763) (lf 1812127763)) (lf 175926222913568) (lf 1007699) (lf 15435874315)) (node (lf 10403094669) (lf 59928820162629) (lf 3211535) (lf 17046683700)) (node (lf 11611234467) (lf 102762974726248130400632852) (lf 3457357) (lf 6493920521460625080328)))) (node (node (node (node (lf 548899) (lf 792708305771692040) (lf 548899) (lf 548899)) (lf 4228259887) (lf 48933972287513) (lf 3408225)) (node (node (lf 11610988677) (lf 936825694213242892) (lf 11610988677) (lf 11610988677)) (lf 11585104751532957843482) (lf 12986944728738600517664) (lf 105557411659787)) (node (node (lf 1237015) (lf 8191246172719034187814) (lf 1237015) (lf 1237015)) (lf 11953832472922519257092) (lf 1007707) (lf 116558433779736)) (node (lf 6375596055) (lf 7449862223) (lf 3244321) (lf 112163608428616))) (node (node (node (lf 7158066364012550996100) (lf 7674755336560062316552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16040452263) (lf 999920078253867210) (lf 3539321)) (node (node (lf 1695889) (lf 7674755343157132083220) (lf 1695889) (lf 1695889)) (lf 1581245) (lf 130857387475110) (lf 12482723851)) (node (node (lf 48930482233367) (lf 891809489148756016) (lf 48930482233367) (lf 48930482233367)) (lf 40136939708425) (lf 140754603065566) (lf 14630469672)) (node (lf 87046201075363972919787536) (lf 12396644407632502259728) (lf 3391797) (lf 123158993305676))) (node (node (node (lf 1122439) (lf 666609716570521612) (lf 1122439) (lf 1122439)) (lf 3557187603) (lf 15101305045) (lf 83571943604235)) (node (node (lf 5435957257) (lf 8191246163922941165590) (lf 5435957257) (lf 5435957257)) (lf 140200686117023) (lf 13503584176538181550126) (lf 1008922873824018516)) (node (node (lf 50031738740763) (lf 999907975236206660) (lf 50031738740763) (lf 50031738740763)) (lf 13893214411) (lf 3449251) (lf 12885426228)) (node (lf 10847144907794660253702) (lf 14698586323) (lf 3440961) (lf 136354475212896))) (node (node (node (lf 900803498022609030) (lf 909804095509102604) (lf 900803498022609030) (lf 900803498022609030)) (lf 12819259543) (lf 17114603743) (lf 123154362794024)) (node (node (lf 10403111059) (lf 891809487940616224) (lf 10403111059) (lf 10403111059)) (lf 106115557171377) (lf 1728691) (lf 16644137080)) (node (lf 14832328845) (lf 114912724082829) (lf 3326223) (lf 109963645616186)) (node (lf 12550758563) (lf 14295908500) (lf 3342673) (lf 675614713043927048)))) (node (node (node (node (lf 1204357) (lf 101164197117960) (lf 1204357) (lf 1204357)) (lf 7449468971) (lf 66526963769369) (lf 3244399)) (node (node (lf 139275) (lf 6272586620770541846548) (lf 139275) (lf 139275)) (lf 105015911276699) (lf 123709958095056) (lf 425991)) (node (node (lf 1252017190627065862) (lf 909828291207708714) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12027736542807803314182) (lf 2105565) (lf 9150593950447406153752)) (node (lf 14966579355) (lf 16040730831) (lf 3227943) (lf 9150539933640156676168))) (node (node (node (lf 4630683653) (lf 5534689831825006821388) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 999919527894007962) (lf 3391869)) (node (node (lf 1302663) (lf 936831191234117654) (lf 1302663) (lf 1302663)) (lf 69823350956091) (lf 2040009) (lf 12885426187)) (node (node (lf 48929945329673) (lf 999895880608448560) (lf 48929945329673) (lf 48929945329673)) (lf 48933703852101) (lf 17249067257) (lf 11543150636)) (node (lf 1368227) (lf 123709085556937) (lf 3522869) (lf 119860995244116))) (node (node (node (lf 40134926016521) (lf 7453160222693544607756) (lf 40134926016521) (lf 40134926016521)) (lf 1466515) (lf 1810645) (lf 900803497418096664)) (node (node (lf 9731940489) (lf 6272640667264605274138) (lf 9731940489) (lf 9731940489)) (lf 140200551866527) (lf 17114718415) (lf 1144030862041055243)) (node (node (lf 12550660251) (lf 999907975236354118) (lf 12550660251) (lf 12550660251)) (lf 14698537163) (lf 3211529) (lf 13690830900)) (node (lf 15503581351) (lf 1728707) (lf 3227973) (lf 5460866824533992112136))) (node (node (node (lf 352267) (lf 828755799320117260) (lf 352267) (lf 352267)) (lf 101167016493206) (lf 14967070927) (lf 136348502523944)) (node (node (lf 7748434236364146507923) (lf 12348751904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1153027620231151792) (lf 958517) (lf 10200875032)) (node (lf 120958896783508) (lf 120960038027404) (lf 3211543) (lf 123157785346106)) (node (lf 1351106279510458380) (lf 14967005335) (lf 3473749) (lf 6272586614173472079880))))) (node (node (node (node (node (lf 286725) (lf 74772696530952) (lf 286725) (lf 286725)) (lf 97318390292621) (lf 14094483606) (lf 3440987)) (node (node (lf 1663115) (lf 7453277316283856453644) (lf 1663115) (lf 1663115)) (lf 16711622809) (lf 9371954918371161129118) (lf 900814488306286603)) (node (node (lf 10268876947) (lf 108857557303328) (lf 10268876947) (lf 10268876947)) (lf 5033746499) (lf 1693419988264583256) (lf 105563317338136)) (node (lf 2214846491) (lf 6376005711) (lf 3408153) (lf 116561118134336))) (node (node (node (lf 1335431) (lf 891787497708224520) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 647199) (lf 828755799856988180) (lf 647199) (lf 647199)) (lf 855787295844155546) (lf 6913024035) (lf 864793387331960843)) (node (node (lf 1237139) (lf 909828291610361904) (lf 1237139) (lf 1237139)) (lf 15503794375) (lf 69826438225983) (lf 11543085096)) (node (lf 35736342749209) (lf 16040714439) (lf 3457321) (lf 9371981927318366765128))) (node (node (node (lf 1155205) (lf 6493920523659648335884) (lf 1155205) (lf 1155205)) (lf 105564995961004) (lf 6510321749) (lf 3539325)) (node (node (lf 1695919) (lf 792716003695263766) (lf 1695919) (lf 1695919)) (lf 106115691405487) (lf 1654954) (lf 13422878792)) (node (node (lf 101715094462601) (lf 114361557975108) (lf 101715094462601) (lf 101715094462601)) (lf 114912455614601) (lf 17248821441) (lf 119858310889516)) (node (lf 12013887651) (lf 941365585509941392) (lf 3522875) (lf 139652204838996))) (node (node (node (lf 79791760605869320014209030) (lf 7305604284502109274124) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 169332575739924) (lf 53332690034719) (lf 1008889885857349643)) (node (node (lf 14027202705) (lf 792718201376342042) (lf 14027202705) (lf 14027202705)) (lf 35738356162593) (lf 974947) (lf 15033491552)) (node (lf 120409073901723) (lf 44535388921869) (lf 3195149) (lf 15033172020)) (node (lf 1400875) (lf 51133264076869) (lf 3342663) (lf 630578720528236552)))) (node (node (node (node (lf 548875) (lf 747672310840082440) (lf 548875) (lf 548875)) (lf 1433647) (lf 66526963769429) (lf 3318163)) (node (node (lf 9731940485) (lf 855760900920426508) (lf 9731940485) (lf 9731940485)) (lf 34638576050203) (lf 53332689952801) (lf 1008900880973791243)) (node (node (lf 117108257235077) (lf 91265371242534) (lf 117108257235077) (lf 117108257235077)) (lf 115462278529219) (lf 17249018041) (lf 9150485864056349065240)) (node (lf 2080595991) (lf 7449731147) (lf 3277083) (lf 136352327729216))) (node (node (node (lf 1335443) (lf 1071931485487398920) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 122610245066907) (lf 3449251)) (node (node (lf 1187975) (lf 891794094777991188) (lf 1187975) (lf 1187975)) (lf 12685107373) (lf 16040911015) (lf 954865381221548043)) (node (node (lf 13745439023113) (lf 936845484885573680) (lf 13745439023113) (lf 13745439023113)) (lf 1646665) (lf 14093884496544365527102) (lf 13422362664)) (node (lf 10625612834976808763408) (lf 101553310987325458780586000) (lf 3457325) (lf 9150539935839179931724))) (node (node (node (lf 188423) (lf 7305577262904345001996) (lf 188423) (lf 188423)) (lf 105564995944592) (lf 14832853205) (lf 3441023)) (node (node (lf 2214731789) (lf 82469278220310) (lf 2214731789) (lf 2214731789)) (lf 12953575583) (lf 69826438291535) (lf 1144024265575612488)) (node (node (lf 828746454143238280) (lf 114361558040656) (lf 828746454143238280) (lf 828746454143238280)) (lf 1663051) (lf 3252619) (lf 139649520484396)) (node (lf 56628003282983) (lf 1728595) (lf 3309887) (lf 139652607492186))) (node (node (node (lf 7379382255801213173892) (lf 765688905285763084) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819308711) (lf 140202833862875) (lf 1143997877296545816)) (node (node (lf 10403094675) (lf 91265370996768) (lf 10403094675) (lf 10403094675)) (lf 106115691421881) (lf 1007667) (lf 1144040758518464614)) (node (lf 12684845205) (lf 44535388872717) (lf 3244303) (lf 1144050653250650164)) (node (lf 12550774955) (lf 102762974726246480931749908) (lf 3178833) (lf 666607516205088776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305703361494888349704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449485359) (lf 66526426865689) (lf 3490145)) (node (node (lf 13758472325) (lf 675621310113693716) (lf 13758472325) (lf 13758472325)) (lf 11585104749883086422042) (lf 12986944727638820388896) (lf 112155286732811)) (node (node (lf 10256524826167014998022) (lf 909818390100131878) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1630279) (lf 1007675) (lf 9150539907251877609496)) (node (lf 6375858207) (lf 14027448523) (lf 3277089) (lf 9371864833728054919240))) (node (node (node (lf 872488965) (lf 909801897425715208) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 999920078253867162) (lf 3187075)) (node (node (lf 1302667) (lf 6272586621870053474326) (lf 1302667) (lf 1302667)) (lf 1548461) (lf 2040039) (lf 1116994971229945914)) (node (node (lf 48929945346057) (lf 8191246178216592326704) (lf 48929945346057) (lf 48929945346057)) (lf 48933703852103) (lf 140754603065534) (lf 15033172008)) (node (lf 2886000675) (lf 114912858317001) (lf 3424565) (lf 9150593979034708475980))) (node (node (node (lf 1237127) (lf 8191020978444014092300) (lf 1237127) (lf 1237127)) (lf 3959840803) (lf 15101305037) (lf 9060024331)) (node (node (lf 3288604689) (lf 936831191771381782) (lf 3288604689) (lf 3288604689)) (lf 12819325103) (lf 17114718439) (lf 14228185172)) (node (node (lf 50031738707987) (lf 114355115524164) (lf 50031738707987) (lf 50031738707987)) (lf 13758980291) (lf 3514795) (lf 1116998268757737524)) (node (lf 10847144907794593103878) (lf 14295916739) (lf 3506497) (lf 139653010145376))) (node (node (node (lf 1138699) (lf 76971719786508) (lf 1138699) (lf 1138699)) (lf 12013854871) (lf 15101321375) (lf 327687)) (node (node (lf 12013723795) (lf 96762929217568) (lf 12013723795) (lf 12013723795)) (lf 141300197695665) (lf 1720498) (lf 17046757502)) (node (lf 12684796045) (lf 120960239378634) (lf 3195157) (lf 112162668904506)) (node (lf 6862972516324592599178) (lf 120960574963860) (lf 3375445) (lf 675614715459846152)))) (node (node (node (node (lf 1335429) (lf 891813890416492552) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 66526426767385) (lf 3285391)) (node (node (lf 647185) (lf 6493947549655459119124) (lf 647185) (lf 647185)) (lf 105015911211163) (lf 140752589668572) (lf 1105972)) (node (node (lf 10268893331) (lf 936849888971980842) (lf 10268893331) (lf 10268893331)) (lf 12027736546106405347334) (lf 2105533) (lf 126454038577176)) (node (lf 12819095703) (lf 13893198023) (lf 3260711) (lf 119860189937736))) (node (node (node (lf 9463472261) (lf 5682263784414951669772) (lf 9463472261) (lf 9463472261)) (lf 11215908654132681310224) (lf 1810525) (lf 3416479)) (node (node (lf 1433735) (lf 82469277925398) (lf 1433735) (lf 1433735)) (lf 11732417495893935505438) (lf 16644882632) (lf 918844280247222279)) (node (node (lf 48930482233353) (lf 1071953475720118320) (lf 48930482233353) (lf 48930482233353)) (lf 44535120437257) (lf 17249067233) (lf 102266124582956)) (node (lf 1400995) (lf 114912724066449) (lf 3359035) (lf 123159530176596))) (node (node (node (lf 40134926082057) (lf 6125012663782550487052) (lf 40134926082057) (lf 40134926082057)) (lf 12550824099) (lf 1810637) (lf 918817895927611416)) (node (node (lf 11879456909) (lf 6494019610548032061466) (lf 11879456909) (lf 11879456909)) (lf 17114325167) (lf 17114718383) (lf 14630469643)) (node (node (lf 14698143899) (lf 999913472794493008) (lf 14698143899) (lf 14698143899)) (lf 14698504387) (lf 3227913) (lf 1117004865827602484)) (node (lf 1035923583015338118) (lf 1728659) (lf 3162439) (lf 6272523563778688778248))) (node (node (node (lf 614411) (lf 7453250294686092181516) (lf 614411) (lf 614411)) (lf 104465954029718) (lf 17114587355) (lf 139647037456424)) (node (node (lf 1220629) (lf 891817184522125344) (lf 1220629) (lf 1220629)) (lf 1153027620231119024) (lf 8523817079) (lf 7084324427007554584600)) (node (lf 120958896783500) (lf 120960239378572) (lf 3227927) (lf 136351925076026)) (node (lf 1351139265060642858) (lf 14161600663) (lf 3490133) (lf 7453178234893030866952))))) (node (node (node (node (node (lf 548869) (lf 6494001586253917896712) (lf 548869) (lf 548869)) (lf 11611234445) (lf 14899789974) (lf 3490139)) (node (node (lf 1155085) (lf 7674638245168773726220) (lf 1155085) (lf 1155085)) (lf 136902151184537) (lf 1843297) (lf 918828887084204043)) (node (node (lf 117108257235091) (lf 114355115524128) (lf 117108257235091) (lf 117108257235091)) (lf 13624729795) (lf 206716307161204) (lf 7822320290746845429784)) (node (lf 2214846487) (lf 7449747535) (lf 3490073) (lf 119859653066816))) (node (node (node (lf 1597575) (lf 909801896486141960) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 104576584825608357357895706) (lf 3375481)) (node (node (lf 647215) (lf 828759098391920660) (lf 647215) (lf 647215)) (lf 846779546229620890) (lf 1892455) (lf 900822189115768890)) (node (node (lf 1302679) (lf 101166881636400) (lf 1302679) (lf 1302679)) (lf 13893165251) (lf 14093884496544902529118) (lf 426024)) (node (lf 35736342700049) (lf 16040845519) (lf 3195179) (lf 136352864600136))) (node (node (node (lf 1220741) (lf 828743704692031500) (lf 1220741) (lf 1220741)) (lf 97318457409680) (lf 6510321741) (lf 3359103)) (node (node (lf 7600842271574581133446) (lf 891813891356016662) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 106115691405471) (lf 15973564586) (lf 13422362635)) (node (node (lf 101715094446217) (lf 12348751940) (lf 101715094446217) (lf 101715094446217)) (lf 13490512009) (lf 1157564758855778496) (lf 123156845821996)) (node (lf 1417379) (lf 1008921229322190992) (lf 3162431) (lf 123159932829786))) (node (node (node (lf 110511187370117) (lf 7453178237092054122508) (lf 110511187370117) (lf 110511187370117)) (lf 12819308723) (lf 12913153249393756454942) (lf 1035911486239457304)) (node (node (lf 1543675923) (lf 792718202718519322) (lf 1543675923) (lf 1543675923)) (lf 175926223028272) (lf 974931) (lf 15033171979)) (node (lf 120409073868947) (lf 59928551710789) (lf 3244301) (lf 15435874356)) (node (lf 10994466657705893576714) (lf 48933972254741) (lf 3195211) (lf 5534689829625983565832)))) (node (node (node (node (lf 286739) (lf 765686709349597192) (lf 286739) (lf 286739)) (lf 3288719403) (lf 53332287332377) (lf 3342687)) (node (node (lf 11611021453) (lf 8191264172823892541452) (lf 11611021453) (lf 11611021453)) (lf 11585104751532957909034) (lf 53332287299617) (lf 1144008871808172043)) (node (node (lf 14295408773) (lf 7674737338654227218470) (lf 14295408773) (lf 14295408773)) (lf 46734143692867) (lf 17181909176) (lf 112160387203096)) (node (lf 4228112411) (lf 6375989319) (lf 3178785) (lf 139650862661696))) (node (node (node (lf 1597587) (lf 7674737322161552801800) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 122610245001371) (lf 3473785)) (node (node (lf 1302673) (lf 81369766592532) (lf 1302673) (lf 1302673)) (lf 1548475) (lf 15503777959) (lf 981886979388424203)) (node (node (lf 48929945346069) (lf 96762929381424) (lf 48929945346069) (lf 48929945346069)) (lf 44535120453701) (lf 141304358887647) (lf 13690830888)) (node (lf 10625756950164884619280) (lf 12396576851988690042896) (lf 3309873) (lf 119860458373196))) (node (node (node (lf 319495) (lf 7453151215494289850380) (lf 319495) (lf 319495)) (lf 1466419) (lf 14832853197) (lf 3506559)) (node (node (lf 2214731785) (lf 7674737329858134196246) (lf 2214731785) (lf 2214731785)) (lf 17114341567) (lf 1648378493358686254) (lf 981896874993221643)) (node (node (lf 101165338640520) (lf 936857579513495620) (lf 101165338640520) (lf 101165338640520)) (lf 12175202411205714526218) (lf 3318163) (lf 12482723892)) (node (lf 10846892702916925472774) (lf 6107603027) (lf 3350935) (lf 126458870415456))) (node (node (node (lf 900799099506311300) (lf 792710503452639244) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819308695) (lf 123710025195679) (lf 105562176487464)) (node (node (lf 12013707411) (lf 101166478606368) (lf 12013707411) (lf 12013707411)) (lf 106115691389105) (lf 679987) (lf 16644104312)) (node (lf 14832328853) (lf 100344237589254090412032012) (lf 3260687) (lf 105565599039546)) (node (lf 11745452195) (lf 14765695186) (lf 3211601) (lf 7305577260705321746440)))) (node (node (node (node (lf 1106053) (lf 7674638242969750470664) (lf 1106053) (lf 1106053)) (lf 3154468903) (lf 66526963769417) (lf 3514795)) (node (node (lf 13758734477) (lf 6493929535256949604372) (lf 13758734477) (lf 13758734477)) (lf 105016045559963) (lf 123710025212113) (lf 116553870114827)) (node (node (lf 10256524826167014998022) (lf 936839987864404006) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12027628456416746422278) (lf 893021) (lf 119856968712216)) (node (lf 10671579287) (lf 14027448519) (lf 3162407) (lf 8265096218100487585864))) (node (node (node (lf 1409359877) (lf 936823495189987336) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 999920078253801626) (lf 3219847)) (node (node (lf 1433739) (lf 7305604289999667413014) (lf 1433739) (lf 1433739)) (lf 1564735) (lf 1892553) (lf 1144016568389681163)) (node (node (lf 18143619751945) (lf 909823887658270768) (lf 18143619751945) (lf 18143619751945)) (lf 44535120453641) (lf 140754602934462) (lf 16643981352)) (node (lf 3422871587) (lf 123709085573325) (lf 3473717) (lf 9371954907919625748556))) (node (node (node (lf 1368199) (lf 8781316788803793485836) (lf 1368199) (lf 1368199)) (lf 1532083) (lf 1843421) (lf 83571943735320)) (node (node (lf 5436088337) (lf 765696601867157530) (lf 5436088337) (lf 5436088337)) (lf 12819325087) (lf 16040911055) (lf 14227767307)) (node (node (lf 10404224882845061103626) (lf 122052099637316) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 14698520779) (lf 3383707) (lf 13422362676)) (node (lf 11745419427) (lf 14295916691) (lf 3522881) (lf 139653412798566))) (node (node (node (lf 106507) (lf 7453232280287582666764) (lf 106507) (lf 106507)) (lf 104465954128038) (lf 140202833862863) (lf 327691)) (node (node (lf 12013756563) (lf 108863999754272) (lf 12013756563) (lf 12013756563)) (lf 869299194305118384) (lf 991349) (lf 17046683659)) (node (lf 103364428988556) (lf 114362968260748) (lf 3227925) (lf 116560715481146)) (node (lf 1417261) (lf 14765695124) (lf 3391829) (lf 7305586267904576503816)))) (node (node (node (node (lf 1597573) (lf 936849886690279432) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 1794139) (lf 3309935)) (node (node (lf 253963) (lf 7453178241490100633620) (lf 253963) (lf 253963)) (lf 102816351084699) (lf 1153045214564942032) (lf 425995)) (node (node (lf 10671562903) (lf 999900283755282474) (lf 10671562903) (lf 10671562903)) (lf 12027736546106338197510) (lf 1810621) (lf 9371981900930087698456)) (node (lf 14966579351) (lf 14966972619) (lf 3309863) (lf 123158724870216))) (node (node (node (lf 10000343173) (lf 666609712812425228) (lf 10000343173) (lf 10000343173)) (lf 106114751783085) (lf 6510321755) (lf 3441021)) (node (node (lf 1695879) (lf 7305658333195195957270) (lf 1695879) (lf 1695879)) (lf 11732696719620923834398) (lf 16040681643) (lf 954873081225707592)) (node (node (lf 10330573015638421454868) (lf 909831590682116158) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 48933166948361) (lf 17249067201) (lf 109962706092076)) (node (lf 1466531) (lf 123709085556881) (lf 3391803) (lf 9150593983432754987092))) (node (node (node (lf 79790579942186610048679940) (lf 6272586616372495335436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12550824083) (lf 1826911) (lf 954846692946640920)) (node (node (lf 14026940557) (lf 828755800259641370) (lf 14026940557) (lf 14026940557)) (lf 17114325151) (lf 140203773452463) (lf 14630871130)) (node (lf 12550627475) (lf 8043708269824413548682) (lf 3260681) (lf 14227767348)) (node (lf 26940786663433) (lf 14698569923) (lf 3227975) (lf 630578719186059272))) (node (node (node (lf 1155211) (lf 765688908372852748) (lf 1155211) (lf 1155211)) (lf 104465551376534) (lf 14967070879) (lf 94561490010123)) (node (node (lf 46732801155093) (lf 108856349327392) (lf 46732801155093) (lf 46732801155093)) (lf 1597507) (lf 8121147495) (lf 94568200896536)) (node (lf 990895282450497676) (lf 1695823) (lf 3277079) (lf 139650460008506)) (node (lf 11068532859376786292748) (lf 14966907031) (lf 3539285) (lf 74771354353672))))))
set_option maxRecDepth 524288 in
private def p19102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc28543e989f20fa2294c5110a5114b6288852c8c2b18f431d45ab8c7a16aa2bbc6250aed176631a8a3a8baf17642eb45c58bb217122ddc5d90b7516262ec85888c1f185c30a46078c2e181a2fec6170bf917ae31085ea89e3192427845cf8b9e183a2f9c5cf0be51836306861e8c17187430545958c3a165200ac6370029146632285188c7f190c28c463b8c761462311c6410a31152e31f851889e3188c27840158a9600524e8c04f13a127ce075804d13e503a60c280e8942f036c01e89ea934313ec50b435f8106268204cc08506bd01fe03f809883bb015c0ee41f5810607d24b5c08312d50cae02c832a80db014c036407380a601ca037c05300dd260e020898293f7038c4fd4a698a7a1482074c07901d116b62db85658c4216b20bcc0d10ac905de0bc851f02ed01ae01e805500d5282624285cd87b210e22cdc60d0b990bf62cd86250b910bde17e851d05ed278e0c8859e933701044cd456981aa01f4504848f13c615a208ac0e702560452532ca650909299e091840494cb067c202456f864a1012054c0a90ade187430584668b4f169c0f44a6380a601040374a618ade02a2035c14500d528261c08a0881d303a40ab4a5f868e01ba52ec0e5072e031a52dc0e50732031a2efc229049515b6054856d0c4a177c5204a5993ce156252bc04b00fa15445214a5586c20f124e8c21713a1294e09e81ae94a3039452745e78c6e179a527c0830446031a2eec5dd0c6a17b41d94a4d80ae08940634a4b867a0eb2524c0b313ff03141234571815215b431285df13fd134e05485710c1a187c2694a478166092a521c38100960c145214a458096290e19b8318947f28fc0544a4180960cdc18e4a3f8ada157403145738ae602a208bc04b0262045a51ec0af0182091a4edc13113b528ee2b480a893df012c03089ef0ab127f609880cf03be08442cf423d85ca08f24ecc48d0765167e02589fd0c1a167c0e7800f000a27624fec04b0ac216044fe4a39809604c408c45cb8c3a172a51bc0af0182092a2b5c015015215ac2a545a98c1a16a22edc6250bb517962e785e4946b01141038a33837a072a4c0c0a9075a26042b44a3181ba090a316c4f70c5926ce11d82ea8b4726cc2d14a2f85760b9a516c64b0b7f18f42df49db8096033c0c389da945715f42c94a2381ba288a514c62b0ba5153e2a785f2944f01140bf4a25890a0e8c2024a238412091a510c507143f1464314863d0c75276e0d689db0b2528762db85a58c421692284c4f7079e105422085088c5b13f428346038c7a180a315c62d0c55286e2b880a88bef18f42fb4a1989f609441314a1784a20982323c6490c8e270a50ac39b018d281e27d8251140d1336027856f0b3a02a426681d49427079c2d3c0a90ad6169a035c0db00d528460da84a903a9283e312859a8abb18942ae4565809e077c2b24a0d809a045a505c13103591536026854c941303640544a0784c2269414845bd8c9216f2500c4fb04c227042834565806e017a2abc6370ac914ae2ab852a93eb18dc2d34597809e28022a8c5e50a9f02a42a885728a93165c2cf85490a9e15642f189f4940b15b405449f593ea018a501c6250bbd28060da81d093ff12a4182831e93fb017c001811493f701044c249f9810a0e5406349f793ee02a22bec6250af927de2be86250ad91536054856d0a9a15f408d45af8a9e16ba4fac007063115e631a857893bf01344ef49cf80be02a44e785588b1b18742c649d593aa165a4f9c18d022927c6118827a93df15242bc811693db18d42cb49eb80a601aa4f4c19902f9162e31b858a93cf18d42ee49e5815215b42a685df062d15ae31b856a93c715244f0c58f035d277e07589dd815215b44edc54d0afa045a4ecc11500be275e2bc89d58c6a15622bac6370ae9274e2a7859e82d302040b449d1836a073a0b4c0f302d1273e31a856880e3014c03849cd803e00c40e545578c8e155c31cc6390a31272e040816892c713f44b149c981860b824d7c45907dd26964d785bc8387070c27a4555856611744d2450987d617f428485550c61271e091827a938b02441be49c389fa26d24d4c9a90b79270631485b38c7a16ca2a9c62b0aa6174c17349bf8a860a0c28749bd931a00ca4ddc1a905d126e624889b78bee18f430943f187a2116c08583f0936b144429549b38aa6174a4d8c647135f19242d8498f84c616d628c898f0b6917e631685f8935b03dc27a45878aaa161a4d5c6070c2e170a300c6490c0126a63248626934f18b42da49a5812205f24d1c2b30a41268611681f48797113c1ab837487870f0c05983ca933f06fc4cec1bd054d266e02980e100d525f6183897c93330ab415345c78c6a171a4cbc53f132b0ac429049938bc215fe30e857e932302e405f8032931f18b431f498d837e13d24c5c3a7018d262622a8378930f11541be498580a60d24037498380a6038403749818c6a17b24bfc22909c125f6042839d06bd25ee24c84970a4125e61cc83c9015e12124bbc51905ce18ec31e85d092eb11744b9c2b50a4125c622e852092df108c4b6c5190c02192431c496b838207d24b4c513088613244b3c1fd0a3216b43108640878303c407c817a87730ee41e080c692cb13dc27e85110966132c4b1c5070a522586313895f8c92191a1ebc4f7082e142a1eac3d507ae00ca282c4f70a09) (ReplayFast.packedGroup 6 0x26fc12684bb0cb5093605e80bb00ae0154142850f04fa09ec29d82e10532093245dc3011541202e02c805700a60cd41a0880a8da72e4c14286d28d7f016402a84048cb7196c36086be8da71b4c334465b8cc6196c360840b0cbd200e05f80bb00b201545c746d380aa014c0118017172e22ec369813302722e543f346d39176014c36988029177015409a813d0da622ea5cbcb9717321b4c4834b9980aa04c436988d4972f014c36988369183015c02a8053101a230409888ec972b1b0408846d3817e02b45ca46c180b201541e884048d7f1afc209840f0d811afe36984190d7d2e5625d83c892772a1449d4b93960a2e4605f80bb00b20154287853b171f1214576c3d9080916762ce81d48ce7008c00b81108cdf19cc0d4866e8c232bb43084b8d85ce2e2e2eb865095df0ad45774b8988a2058c0bd4b878d82196c0d486b8970b02f4056824a970711442904b818bfe28625bfc4a910292df605f80ad07912dee02b8055059e09f25bcc9d7023115262a481d096ef0c04198831696eb044422d83ee94af295c2f845db8bb617a24c8c99106552dce1d2832a96e312bc591442d885a272a5b7c47d13952db615789708c8b06343224b6b87b613d25b4c42f12f92d9e10b81d496cb036c0374b6385b22a0a5b0c4730a7a2baa5afc4d513f9127e1df849e95470ad40be8aa316bb03b44e54b5b88962cc629e8b3095e30aac5784b5980ae077401480c696af0aac2904b5587a213d24cac54513292d4e01f80709673139c2748b3896670b3c5994b5186ae0dea1b8c6230bd60dc25a7c43f08c6108a5a6c2b5012e082a5a5c085010613125a4c4fb0b692d1e2a1850e87770eec251437988ba0de25a2c4e1098d2d0e2658528968318a42d98a18945728ac0d945b58b6a268259fc6290b66268259ec40f16770f3c1f54b3987d62cde13185ff8b7617fa59ac0190052072a599c53f0a6d2cc6239849c965f09444c74b2d95be0fa2595c22b03820772594c22516452c9e0e284f4964b01ec1078a1a964706ec0ee4b21856a2b8258fc0e5078d2c76254831c963701f41c585d8963308740ca8a04962f04d408c4b15891211a2589c947067a2532588c39707892c3e1118203161b06f40fa46478c8e189a585c32100652c1602a8b0496130d941b1884a960f214c09a883a960b01642034b03874a14ca580c04702212bfe041822d018d2bf607380eb10792bee07b89ca95f301344ee4af7818a02cc0ee801d00dd2b8e1ce8ae293ef061c4fb811895eb0adc0f282a0849b0b8414d8a7c848b0934058824495e7269c2e94af18586095c1504aef88ba025c0c04aed92be149a327c4930c1e193a575c4570939114e22983ee95d313f42844ae787a60fba572c0df078d0a1e2a182870a1d2b8e183832a95c3037c03f4adf8bfa18fa56ec463087e124a56dc44d07a60fd256cc2bb05252b5e0b1817e95ab048c2044ad387a20fca568c45307ed2a661ab8a98959f11ac21a4acd8b82269c50c4acb824609e2564c1ed13312b1e15b82a2958b113c1ab8432958311445604ac38246100a560c1630869109e2318426957f01e403e8aa5079e18142fc83ea957b13f42824abb845a0b8255cc26309d2141255bc40d07d62ad607e81809567058c558c3d908692a962208aa4955f07b42614aad8a32138c2824aab83da0a82554c25105292a9e50f8504954b0f3c214401b8036072a52cc31914b2018a551c45703012a8601c8333063229640304a9f953a24cc19f892a953b0ccc19c892e89430f64219449b8942146c24d4a9b8322283254cc3d9089611ac2194a9781ca091a54ac45b0a412a4e1358a91861213d2547c5e5062d169e03d8219051a169a546c22705de2a12545c39706552a261e883ee950f0f3c2114a8581ca092a179c2f30a412a0e29e84730a6d29f617082af14f92a06114824694ff14fc29a4a7d84ae0a9a53dc2ef044e092a163c2c7018d262e0d0898a935f0f444d74a798892146253ac3a714e929de13984f4931708d44c54a758a6229aa539c251051d26160718984947728ec2ac4a6f8bb215cc2ac85e514dd29c61a0806494df018c003831694db122c0d78a2b945628324f0c5d913c129ae11a84e094bf267c0e544d18c1a134252ec0250395295e2ae8062949727b40e74a4586020c62078c0f109e928ee2bc8116942315f450649f393ae27ca503c53b0a1d27f629e84730a65276631f860f0921258e1a38a628b3b16742bf811a8c93283c4e8464581d6046a295c5110a55133610f84cc8c870e2452b454980a21522320c0d3149518f61c289d8847b084c11e463b80a2284231bc51112c504560c381148c6b016452f462580b2297208bc187022d18860c389fc8c3f0e0c522461d8a2a281a30bc0470395018e025806280bf012c02f406180960182032c04b00c9109e28984268847144c211415780f2055a0e7c04f039d079e03d81e68637014418d431980a20c62044c07701110d3e03e834e862f014418b431f80a20c7a18ec0510639075602781d483a3013c0e841d3809e074a08dc04d02350466026811886a301f41a8408b80ee022a131c4fb04c5099627d826487db13e41f643eb89f20faa130c4fb04c107a603d81e88a0f13dc28345278a22149a147c515051d10a62898428884b144c21242958a2a0a52149c51505250a4628a82908a17)) (q (ReplayFast.packedGroup 6 0x1fd2081c45d030103a622083cf07d1039e29389610a0903362a9850a8093061c515402593260c7a00ac103004a03340968089066600dc19c80e701fa015c02a8053009205243298673022a2b44239846b0cbe19b433084f9079e144422083e90bea1804211842507120c140c68a0d0af6160c2c580150bca0c7c28084a5037213c4476825501d1045604483390666255a081c32d017e02b41e480cd0cfa0222066c08900a6033419a8331105200940668089025e0cc407380fd00aa014c0a487ff030e28342bd85830afa155c2f285930206015402c8407066203f419680bf017a015c0298ad31012197c205866308e6045433384a909c220b208ac0bf015a014c253831f078a001c18283610a9e209c1b987de82070274360865f081606ba066c02501ce022407e805500a605e44028149030e03341c18389106e283441a86c10af6197c2ab882b062200ec32e854f06e61f92066c17900a6009407e80550292201408180890ca6061c0298057101a039c05e80ad009204542bd829713ba033406a87e5103220ac180803b0fee203c1028246852f015c029880d0422087440c88d5104505e6029802502562012081c0530206022436c8820820702241998339128d022e0c98a0c81130bd40128059052e23dc04588f301120824419408980b200dc43880cb0206159c04481f71209040e02c80551172039c07e88a10afa2a6c47e8a8d11fe0cf4481408b804a0a5c17a805900aa22e407380fd1142015c47581790ab615d42ab80d1006e012408188ff06220c3c04587f710e228d4478429785ea016402a829708da0bb40c388cf06822342176c2f5004a04dc02c805700aa200448788cf1262039c176480185ea009409b80cf00b2015c19e8801035e164c2ae88b702f2242a45bc059125511b601282f5116e0d04236805900aa234245bc29705ea009402c8055119e11b60738b8505c6276a176ca3b02f10a5e19680bf017a02ec056805900aa22fc0c381850312062c46388b71192234c48088cb05da0a5c170846d0791240645f818700aa01640c588d312f62df245fc32d017e02b41e482f5004a24042c9855d026e016402b8055120e22fc0738a10920f04dc07e832d017e02b40bc83c5017a02b402c8aef048e2a7a482c01714b9240624382f5004a04dc06781ae85eb0164029802505ea20c23fbc07b036a00522a7c0cd01150bd617a805900a60f9c41242f580a6016402a87f7025e03f40a48ad30cbd0bce17a82f28763153c1d848d585de2e12465c0bb00460abc4e548ad8b7609923f7c4f308111fb636c881d067e250a36cc3390662206a012c0250ce7117c58244998a0e2704131405f81a2077c10885d915f21564001805e892f0d044a44025915a009424c8673066e0ccc19c84970db2128c19b83330672125c24c80bd0fde251a24bc957092e255236cc0250ce60ce4199805700aa2404466890d0c422a7233ec339066619ee19b89548ce7009402c86730cf60cfc1a0894e8cf701644ac833d12a1165e10b85968ce7009402a80590ce62344456867b120a04c406780571222252c24b84990db202f44a880390cfa017c0ef88ca8cfb015402c88d1120a061c09880cf00ae244405e855f0b2a06cc1718a850c4224ca339c7ed00aa014c33e814f0ce519f6012833f115a19ec24b8499017a016447f867d11972a7c3f7c2f3150919f602c80551196015c310890a8cf701644ad833f12a5126605e80590a8a19ec33e87ef09322a1449a47ef80b22e144988341126519f62a280bd066e0ce433e8499170a24e233ec93b12b919ee02b867b066e0ccc19c867d12ae015424c88d5120d19f648c8499122d19ee02c80570cf6244c24c87ee8cf708440ef8b9901a2016433d8621120919ee09a89e30a8214f433e8b950cf52e6602c805511a2234c1a08499119d009602c8053004a2e64418882f067620925ccc053173220dc197882a9733014c5cbc335066220a25cac6470c5919ce3608672804b22b43f68b05004a185c15a897a96770f442294833817a02b412347e390660da43f148b182c6095c15148af88822cea456c6d90dc9202e27482628fdf016402b89111016243a3f6c05300b21fb43f788b1067e22b23f6c7ed06660ce445747ed80a62e5419887ec972b014c3f841b9837206dc2784b938bc2280c2bf8a05171f002450646d9890e2e3c19680bf015a0f24400824d00a61b6441b4b91843a167a46ac62111a92e3e5c783390666200419680bf015a0f244aa4b8f849a1b64400832d171d1b6620b840b0d821b625c7c0bf015a01641e48958971311641fb4b7d865a2df244cc1311131228602c8055117204b44504b4189fa149a52cc35709812006400833d068229645a04b87843a27da5a0c05912a1200652c805900a62d04247880096832964029805910612a8604b837c8aa3154418f4a59866a0cbc19b80531055277e15d89c291eb06344ef48c18c5216cc13046d39682142a337c4450925196e009800514b10a661578b88849b26fc14c8aa10da6093432d8669015a02f446081df09762e1c12588f48cb7015401180170cae19bc45e812d0cb52a863698299049a014c4df880509762e1a369c299049a1b4c550866900a6201402a87f90046005c0958b950fe12a86334805900aa0cdc46881311209196e5ca88a285332c141428b90849b) (ReplayFast.packedGroup 6 0x114404c802f0616009c042845b08a203d415a820b011e05cc06381a3824e068a07ac209049602bc4e5817715aa2c0205ec4c5074213840e481c7002a13141d08085056a02f4060822908a611441ae85210066151c1f084bb04aa13d407a840488a72d342628099090a0c2c2628b4d12fa1002152c8a11341005626283a1015a0a940e481c70996114c27084b709560ad422b890b010a0054365864d06ba11ba326c6cb010a193404c4015810a1fd41ae846f002a1b3435c85310d4d11be22b82b5006611bc0b0808f02f91fd60428099004e1936185864d018e023c3fa446f88ae031c0ae846f006610d61f084348c9b11d42abc1270811114e26283a1056a02b415281c9038e02f4060864d013200bc4be830b1396114c2ab84048c9b115c042835d006605841f08ace8aaf115c0918b3c8a630aec31b42a5812e2d341ab8229049602bc3fa40ad856a07b426182c7015a058c2288557054a08d429881a114f902b60f684c3098a0e84056809906162702056c2c703da131404284c3056a025c22e81c9169a0d5411481c7049602b4019815f02f90bc63268b40858f07b426184c5010a26545d482c7132a07b426284c307422e9417884f3056a02144be8099004e2e9c16282a503721002163c99503da131426183a1174a025c22e8b4d132e25fc25b83c906f90b1616282c697532e9415a816308a2155c15289971006262a5d3c4dd0592031c0ad82a4932b115c4ca42f1810a0ad44cc82a102b6058c16280c7004e02645b682f116992e9615a808f0482082a597c3cf08822cba5c5c1630871196e235865a965f2cbc31c4529971614a25d1c54107750b6e15782db02b60a8a1dbc3bf076e031a4e1c3cf0c52189c301895f138610925d0c40d0ebd191e27e8646973f058c4ad4b9d890214ca5cdc41b0e2507f60f281fc8bff17fc1f64b99812a040a5c6c15102f5193e22f864f1369234620780ff0a96263c2fc88d08c2318442494b1d850a143a30cc445163916262c4861896fb26ec5b3caf304c52d9629d8575074e14da5a8c01d005a0442486c4810646101a1dac3b5121928965128402967b05ec0be8043808604424b0c50512c214a23cdc4190f3529fe1178a7e8d8b005436247ff89ee1ffa597c60108492cb61d587988ccf03fc59b8666963b10fc3dd47b38f7a11243d94b1987b213d258ac4470f552c4e07f86669623117c29b4ae7824609fa553c3fb09e92576273895c953b2a742dd826109da13a45534adf88fa196a3d0c7a10e192b1e2068411082a1c223dbc45d0f6d2afe07487628f43103c20987a0956f151c5b6471b84760b9a386c71b0e1a102c38a4021810200845514ab3953e0a82556c39f074227da554c2af02f51fde27b87f695470a8c1528083153d2a86040808305492a7e12e825f0065263e27d898e953b18cc5564a9b86f6037c1e44a8984ba13d2400c801084929b615b8a5d971a14a2529c45b151128ee4c681ca945705442144a1f84ae0b641514a1184ae0b6415049a58a262692226c44d15cd27de29d85328f9303f41fb47b7812a0df23d8c7b7087e111c3d847b78f6e110c3e449e3875612424eec25716a9271612b82d505410f4e22683d307eb011c1fa49c39386054456349c184ae13d2154c257055126c61858400935311744e243eb81fe0faa4b5c5bb12d526961e7895c92d713a4130495d89f22cb2456c8ad0a31256e155825705860a8a4abc40d10132ce4404495587b210224a9c5b90b7617f428c84eb07d924ee16c8536926b13ec553491985ae0a82489c53b0a6d1b2e00a86ca922308b40cc82e0921f00bc00f811091fb103447e850a921b0ef4063490b8a821482284c0ff0a11241e0918406920703f4577490189de098247fc2d90a7123f622e86290bee2ada47bc9a514e523ce28a84fb165d23c615d862d135229ca476ca19138218b2419c96d15491936419864c91d70f7401948d5881a10443cf48d3936214a2404c5050c5216cc2fb880891a313bc1f548c19182142a416c5111059202e30a854b0c52269c4058506919f2b7c1f648cd85ae09e2465c3cf169d2326019825f118f0f7427a48bf81e6102245cc12507ba03ea45bcb13104122864d3860490e32aa44d289a08c8f191c28248338c5618b23b0c4f709f21d82416c6150c5218b2407c04d13ed187615d861c90130fac400c4ef04c51ffe28884fd154d1fde50f850a8feb115c55147e5831629b22d3c18f0b4d1b661ec8ac28cfb013c58c4673819e294a336c3851629190e06986428ccf110459e4663889e2d42330c3911639197e0728b10884f10fc213463d81ae18f211ec0d5047918ee10d863a8c6f13dc31b455b88a2156a0dcc19b0371197622e8aa08cb71144559465388822afa31ac0e10c6917d625486ea8a4f14fc293429783360a5a2c5c5410a1d15ee01e8b648aeb14ec29a456b845625aa2b3c4a905f1156e0b184368aaf10d427982a68aa701e403d8aa88a9f0e9c11780c68a930b2429a4527859e14d2252c2af054111b65488a8a88630264262442d89e609ea187c9d700c10be632d854885eb06d45b342ed88fa2ac214bc0f9085909562558b72840b03e421889ca83730e7c2178484835f0d542604179803e2dd208ac2b301d714fc17c408980f203ac0c6856a802b015400a8089022a0ce419988cc822b015402987f90662))) (q (q (ReplayFast.packedGroup 6 0x9611880e3107e061c037884b003a0c040ee84a7004a04622a6c23504aa0e9401580c6801f0644026859d140a1534507800f03a91676004800b0b3928e6072885107060e1461b884c935b275c51c4711935a272a1a2c83b030e212c4c083450e2126060718a628e23213438885e10afe04623fcc5f10bda15f43fc4145870201f406b834700e601bc4258b09003e095442b8c4b1082013c10f8847028a214c41d848f0676061c4c04c4b868e12bc57b832a988b006404280ab109e01bc1a48851068e2d1442649d580a60384063421980f6086450241d393aa074a528c211042e21145288842980f00e44254b458c36035c5a285f11852214a107c20d041e084410a88431082301c42b4b2585de211a069c34900e5018e069806281b303641d9461b866a214a306cc3d1082036430d8a030c1a0e440288c45094e2cac591884304622c944248191189320ec623c271108d311619b83910639310e1368846988301ec03e8843109e0e5457f4c3f83be1f6c61e89fb10a130f6254839101b2214c41f8c29066a30b42f84c3b81b2087c0ef83370acd30ce0c38c32987320ec61bc3ff10a930d6137884698670ffc41d4c3190762c1c2cf4c2f8306061c0c2883b107a03cc21789cb055e040a616ca0306392b1e3ed88ef8672214a415c073028a211a388c4a906020e4418f470d856a023c0c0467b8e1a19ec415470d865e0ccc41b47078e1a1c1c563841d082e1c4244ac48d11dd070e1fc81c2826b04d409d813d1129282e0678a0a98571e8413c437588ba0dd2459cc2b11660da44284c2b86da0d8c4274bf7851a07a252bc0d314ae2fda614c383091e0cd41d94c27803e0caa612c1870231308e1b18bf70bdf17bc2f3834e97ef0d8c5fb4c2195f22e4c0088316926f121449b80c6983f13241004c1d81c201ca08ac2cf0229306e22b8a68983309443334937817202d40428081126d2ee61558bb896cf09445b34be7851a0b9a5a2ca0317cd2abe12b8bb88553020c04082d90551266605c80b7010a020c5a2425f94060c62120c2b50481059e01781ed04be2abc26289990742059c04c4529857614a45324bd985762f645324c17874229aa0dbc1b704c1090612082fa88ff11fc0938402982b103420a8718982703740c04c11856a2a52607c0ef0065303626a8526918f231c019455b86ae156a605c4830a6d2ebe0cd8bae98130f6458a4b4187a2299a2edc46316810fbe28f820a8627116c1f7407f86060d3c2ed8312807b00f403f45678722159a0f7c4d903de130a593cb2703e9301e0e08c05895a0772601cb2706bd00d601a8060980301ec03c885e97ff0ad40784bfd81c60d241e4857b07860e541bd4bfb8a82128a5fcc03f0221291e1148a4712fd2fde1c083ae97eb0e7c04c4bf389e6100a1f7c3d507dd0bde16682f697e30d742194bef85020bda572c37315c92fb623e87be947f012c51f4beb871e2dda5f4c38316ed2f9e1c48305062d2f960c9811a96f70a045bd4bd997b21742588c2b716212f8e068806297c311144ab42bd843a0af25efc0d905d52f7615782a297b70d342604bd98b7e0a46128829097af016402a83d908fa1022278c51504a213c2555c2ad15552f56279840497a712c43cb464d812e19325d1c45517452e2e2288b8a8cbf0d0c32f4bcb8a762f2a5ddc44b177510d622884348617150458e4179861605e212ec25d09492e1e0278b86972701345c94bd1867a00e40304bcf80f223d2120c241047e031a5e6c4430a952f2e29982350a6d137e26f853485a70b4c16880c696cf2d9c532414d824605325e4c4c30ad612ca463c7a1118d2f1e0918ac314fb13cc13c4021855e020404180b5016e29f4010407f81b601fa5d9c0af1765269622089a4978b0f3c1f64bc388be12724f4c9e915752f060c0817d01da2c02551c03302be2a8a5dfc257138d234e15d88d313412ef6235849c977711ac5584bab84a22eaa3a8c5150ea12ee60408083054d2ede28e8180976b0aec38d4bb3939605f25d8c48503722ebe0d082a2975b079456c4bab85760a425d4c44509292e9e13b8ae705112e963d08b18886b058421a4937941210da121c0c50485245611182290985090e0598242917b048c0a748998332272a00dc02d003520d648a883503be24da402c099073e101a096c12d114622643f847f9941a00242ec412d82561fe409b88bc825704ac0968804962b0c2c04c49099042249c0ef89088ec313ec3b04b0590062c1256ac23103b92b3e1d1832a94cb0aec17449318e362bcc4d0492d86ba130240bc817125a0ccc4984a2d8f4213d24b0c1a9136525060d08406914302c405782e08feb09ac20247a184b21e823dfc3d908dd005600a84c28f43096c019479784660772383c7a10e0e106c3cb47a1882a1034384479b89fa2582073c4fd01cd017e027805e8e1b1e84386879b0f7d1ece0918148804f0f74013427d824609f2366c4f304ed1b2e4a0892705ca23ea147c2bb051d1ae615d828f145a14b2078c457121503be07780f08d4f11741be464d88ba0dea237c4510865114e1ed830c8413268415d88f681eb2cfc31640bd8f66111458a402784b613d200ac015098a0e8415a80bd096a136425585470a42114422e80990616299415a85470a421174262845101320c2c27a802704e61022013c0ad056a151c290845d098a) (ReplayFast.packedGroup 6 0x2ca42f284a70c3e21342588857070e0884502456d809e210c03d85590bb215a64248189107d06b62ac89e7065a0d0c426884b10a60c040d6822910ae0e442548318835b2a34424855f0b2a2a14171883f027a06240d6454d83be2f8a269c84d065a214c5bb863c84bf212c426830107060144042832d00da00441cf84d310ae20fc2a6805301c227545268a4f044e210442188490952062412f82188a9b0ea41a544d3873e0ea4008822913aa0d2a21dc43b12f90eb603683a9109e22cc1c083ac899b01f41c2806d107e014c0088133170e2124233884501c21532233c133009e062c10885688877107c2334377845228521a2c30107220cc425383190bca158c01c831d907e0c3e067813d00c106760ce8309831620fa0cec391043601ec184830f09520672187c07b04360e44028806d0ad90c26028806d0ae6179452041e78436079a0c1c4a70306067659488408307060c3ed84a7070601b402880110952215c1d3822912fe29d42918849033a293c0638843010206d42d3883c833b087402a883b03222e1441f82e302620afc2e485cb0afa2e3c5304183802220fc6228b45109e0e7c52689d5108208a4254885682432cac420411797260c5a02fc05f003e2614068c01f0c6a2114107883f01aa0c1c427807d109621441bb88b30702214c247833b075a1af42f68c330bb1017e567805f095e210202fc3ff10760fe4567805300be2144068806d0956215c10f8bcf107a01040408a2c81a3017c428838701a1017e1ff805f01a3095442b405f868a20fa008c01100be2144429833b109501261a08852804b2f44425401190a6017c4288011070a21540d08849033e20ec41f819b15fa01b4247813302420122008c05f10a2060c41f8011109206740cc81a110762bf442a880f141a160c2f9863c8023017c428806d004a034441f80111082013c0c1821d14c2165408b883b033e2154246812117d606ca090c0af01820b8c172824b1089045e008884100be214403680d7843a003a068c05f10a201b4008884100f2028441e8197033220ec007884880db035c41f4025894e034442680250fb60d1c41f80d1109a017c42880111082030c057832b15c6007c184884f06ee01b403e8b090252048441d8b87109206640d0883d087621542108790804b045c0088841043a073401241179096315402f885100222104027818317a215642bc85d900f2002441e8a0d032e20ea068c11700be2144068883b107e067c42a848d10a6126c5f5833502421c2208bc05f10a20e0c068883b032e20f403c818300222104027883f01ae0674424821d14c2182c5028a03033e215406180c1065a214c336831d0cc2148c25384e110ad0346429883f00be214406b8c370266309204ec38f061e213202fc05f011727ec3ed405f813a21240ce8199107e20ec57e805f0afe045a02fc09d1092068442a8be9033a20ec0cc8afd107e033c045805f109a0c3c41e807900222104027818301a22982187c3930716215c2c8884e81a3004442080c1042e08445fb405f813a21240cc883d00f220fc06781a110aa067441d8be9002221040c180c1071e017c47a8845042e275c421408b865a212c01c830f0115027600888410306030410e80d11076065c0cf883d10aa20fc03c80cf18aa027442284d313a2163c26649d1802221040278183163617644278393071e215c42683430b230c1c12a44d385c62a1204ecc5501a220ec41f80cf033e215400888410306077c172809d099b06cc2458852813b034441d883f019e065c41e8079033e21540088841043a013c0c185910b1e27d42ec809d09a6215a068cc55030604640088841043a060c06180c10b0215fc2cd89d301a2077c4228a97150a080c171883f10860afc067807b036a0bd429184cd094e25fc42b40d1802221040c180c1172227440688bf7908621144ebc203152d00964248be9004a275c0324be9833a2c1a4c9c4bf1085029e62a8064813b027405380111082060c1c98855033e30c2269c09d014e004442081830716213c6188197107a12fc42181b517ed016e06a883e804b060c0ce819909a620ea008cc47002220ec41f880f1326215c41d80af01822fa44268025094e077400e803100b601ba5f4c0c116e12f9625781dc802320ec008818301821f6c62a883f019e214c58b857f0abe019419c8b711099264e0dd8c0489a72bf450640119892134c3ed8c550021134e26984a7107e12b42578857109a0094407c13310a500961c880af109620fc060899310a20d2403980251092203c06a8847108a0a04542499387220c0406b832f101e0c6442485e1033206842bf8afd17ca2152269c0c116450c7e1c8885680b720fc625834910a6212c4268851184a264c5f4401181822c8c3ed804b0306129c25684af10ae21341c88011107606740cb819f109220f442a883f0442149403c80cf09a500462568857095e21341c887db109a215c25381830232160c2f2831d063e016c006801115f208846284c05818230124a0c19d12812fae429883f026620ec0cb817688d32fac234860b0bc13156429813d107d203e0c1822107222e4c407807b001a210c18f84a7165522ee45d884a98a7080c1234c5198862122627c2130442211442b80e507362932520c4a7148131361cf8854986f30a42f9858296ef0e0c2f88a0316ed)) (q (ReplayFast.packedGroup 6 0x13205fc00d0fb620fc067837f018a02fc05c804b0022013c52d83950c16215c42a884f031601f42b841b1801a1f6c02783a1101e21420c2c06106fe20fc00687db019e0ecc45d408985e6211a030c1851082129c04485df10ae12a4426806115c606c4428865f072e083a0d8c0890bbe215c0c2884109522134253806115c6213c00687db1096060e1d4838d00720cf4459807e80c30cb40c288410112177c42b821f002201641a188511096060c52780611086215403d832280c3004402c8a4f001a1f6c01c885100da214c0c28841070e06c404280c707fe089c583856d00c106c64288591091e20fa0c1c3a3073a2154427807d064502260c28841094e00343ed80891502091c42b80c5041a089c11184a9109a212c01c818306562b8c17f884f0362214432f820f93220dea0d8c38d001a1f6c036833d1845060e00687db065a0d0c428885300da0e1c2b6831c81130614420800d0fb6012c008823f041e214403681b10306213402c884b00720afc421807b042e06d419188550746031c0408085107a213c1ff83810606022441d43239096214c196800d0fb60c241d642bf80b200441918a4e83070614420823f041e21440fb838303060afc1018842857f2154036800d0fb6012c03d8217036a2c944248195142506c60c28841047e083c42884a7097a06c442684a90306215c1018b25122625fc12fc3a1098906c625381851082083c428801115c606c41d1825f074a215a12fc855109e0e0403e806d05c600343ed804b043e2c944248525032a286c2cd82be836301640d880c6841f129c008804f10ae12a442683970c4a0d0c0d8c02b065506162538b28828b01bc57b8c26822f2114068c22318a5017e12381f703cd0136626884e801b27ec42881451076013442b800d109a0d1c255825515c600c4068884f17a6215442084cd10a500360c28845041e27ec428806d107e051441d88530706061c0998335022e0034610404d830a211410789fb10a201b441f81451076061c026838700be213442981330ff230a208bc133066a045a02fc185108a083c41f81451076061c1a388470362210402f807d109e2b8c253859c80bf0d1c0a2883b04be215402f885284bf27ec428806d070e051441d804d030a2114107883f030e15cc2e788470362210424683b106c2097c21d884e84bf061442289fb10a2051441d883f08ce214a0d8cc4b04d22a420c2c0e114c6212c4fd8851107e0d1c42684d3168a215412f884e828b0514428834901c620aa0a2c83f004e00440a2818b0312061442a8849107a0ffc4268b45109e0e7c617842f0132272c14d8b6a828b06c442281450ac221541ff825f1305051641f884f168a05144264561836221142b080410c6915861c2884b0ac201b4426832f0602177418b4145909e20fc0d8884501c205120d8c1b1109a15e642383fd04d613d20d8c1b11095158641f848f10a506c6180832f107e0e0c0368853091e211c41f826f10920c5c17285e10b2a06c208bc187022d15761c1832f14890146426884104220144036837f187a215c1d083a7109e215403e83050c360c244f2423d8b4e2f9208cc01107460464112823d16b1046642283ff038620ec58387090ab215e40ee8231023206444244469867e214a1d9c131189108f641f80e504432144423827104da20ec1108848800b08442ae8a0f0009063602d83b281b3212c01c834103be295c42785630be615642bc834103be2b8c42580d910aa0ffc41d8b17014a06343c8883c83a720ec0c88c30813b0e44429821500b60ce404e884300f606b44208c3f0acd06b6429833904da2124138883b160e0644610409d842a016c04e8b2b187e2102090c8430312086204ec3390ace0482027c09d10a6129c02780e30fb606b442285831082077c108883f00b604f44e881d300c9027602780e30fb606b4422839b108e160c42081df016220fc02d84e10a46022c429813d00ca15842d7864106862134425823d109229d442a809d0316122c2344641897a0a1437c408b93a2214a027c39b0022275c42981ad108a022c4fd87db0422013c41f805b0736004409e89d100ca15842d7884b0072190411e88490cae031c4e78081030a20f232bc0550292195a4e7c39b0022031c6208985139d190611a864081170e6c00889d51082077c04549d79082275611984ad16b1274619f884a835b0e6c072822913a206b44c8884705e62a120d6c4ad108227ec3ed832d10a6212c01c8847107e033c0d6830e93a308a4072839b002225fc5ac8841108e2a1441f8247132e214c4c8832d06921f6c42580cf027a00e40d6806093230f1422a83c8871f272c41e409d871e21341a1809c86ef03941bb4985804e00a400c802b010a213c1c4884d09560d0c4c848f584d2211a407ca43109d1e4601c806d14ae0ebc427836116d1017e02f8133107d1c2602d8024800b077c2a68005039d1af60c3883e8cdb03dc330c0f909e9190611e88488c7b301c51f461f951a211a305c21f10ae00441cd8a508bdf30d458345cb832a1726137884881b30cb424483850be603621d6c04b09120e1403685d90bda19041d6836112fa107c05445a78382130a2c8c3870752213c45983ad060617ba2c1c233095a2c8a110c191026208844d6806d009301240304221832201340368001000e000c50685830afa) (q (ReplayFast.packedGroup 6 0x1564012400f800e039442880051076032400687db001228342bf884b0abe2f42005c00d18aa1f6a002cc47108201340058007000a20fc064800d0fb6012c423826f1092062410e85d900f6210c587803905c6003a026c0071472001201cc0050027080c122400f988e210400585c7107e0a2c161884903120af2005c559000e001441f80e510a2032400687db10a604f4012400590a600343ed89d1001a1f6c4228c47108200142c9800b109a0ffc42a8853108a00343ed8007019220fc09e818b091606cc42382e50b91002e4228c471082084400687db03be002c2ac89e713da0614007805103a2004c18d400f801615644f38185108a311c4208211001a1f6c0ef89ed10a20e0c18b8013039d002e00687db108a311c42081df000e03244298339014d001e003884d0016003c1d1830910a9003e0078851000e213402c800d0fb6013402f884103be016c008803910922bfc421804f094e165c4f6855910a617bc538404f801e2144003884d001a1f6c026805f1082077c02d804f10a62c1c1a080d900c9013e0078851009e001c426805f1082013400687db07fe214c42a8341091200142f8818c8073002c003806d1099002e0078851009e013402f8841042200343ed81df00b6212c01c833d00c228fc2ac800b1495018601c833d00c5003e003884d072e016400687db009a017c42081df0022022c0448aff1086003c32485e8801f0184003884d072e0274253832b05fe003c427804f14aa0d3a04ec00f109e001c426839700220164030808b01122bfc421805f108206d4027804d042200343ed81df004e165c2cc89f50bce07a414583c506c20d4420f8153071d022e026805f1082084402d800f109e01f400687db009e077c045863c81132124036c191032a30e2030c00700d9003e003884d00c2129c0448849000e2134027804d00b6017c4208211001e15e441d4089800e21341cb8059001a1f6c026805f1082077c0088aff10860d0c57184a70b2e212c4f680390ab211a42a6404f809e0224428406186862b8a027c06110aa013402f88410422016c00687db03be013c0e98849000e213402c83870702215c4278085131502260088007109a0164044837f009a017c420821100b600343ed81df009e074c4248aff098502260308855009a017c420821100b600343ed81df009e074c4248007109a01644c2898a80c3013402f88410422016c00687db03be013c0e98849000e213402c8011070a0e4c1c5885110ae213c11a89f8809f001c42683ff10aa0e141c9804f10a10146254804e800f00343ed88ef000e2144026805f1082084400687db03be016c2b3804f809e215a003c315009a017c4208211001a1f6c0ef805b002230ec02883370706215c17c84a7000e210c041822f018e015441d80890caa0182044c1911092064c53a885480c3012c537400780be21040da8383001a1f6c19b804d00be210410881df039e16844f685590a9a001c547405f801a1f6c026805b00be083411988570456210c0308851011221341c3807b035a211a044c08900c2214402f823310ae00343ed84af10962b8c0c1884e8113017c106822b10860184428807b013a0224426409d801a1f6c257832302322152044c00d00c20c541a5406180be08cc42b804d001a1f6c030884706862134429884b068a0272036c34310990186030884d095e2a2c47a8b6a80c300343ed806100be08cc42b804d013a211a030c05f0466215c00687db10960d14429405f80ae013402d800d0fb6012c008806110a227e4427807d00be21341c48305009e211c42b8b2304da09c410a84a7109220ec0c8855080c3013400687db00be21341c18b23094e12b442b82150c1a133a02fc23d095e00441d28b58809b2114026805f108212bc594405f81122144422804d00b2004402f8061070e0e0442b884f045202140634061817e045c421821700f600343ed808910a201b442280610096034450240bf908e211453d856880bf045c42181b5042e00343ed8847011221440368845009a012c062837f07460e9442a885700be172c0c9883a80bf01ec50d85a900bd02264228011009a0e5c05f8841011201645278843036a013c42b8061048a07dc17a859913ea079a05fc225095e2d62044c04d072e0d0c044404d80c2213402680bf009e215c067812101132644044412190960c0400687db109600e4429832d07220c642f285630639033e426800d0fb6212c199884d017e212c180804f10ae0e44030800d0fb6012c18c8a030c3e092c424883f0446033c0904185801a2b1a05fc04d109a01840088851017e213c0d888430106293c5268841030a015441d800d0fb61af4321821d033906c64268061001a1f6c42880bf109e290c2f189d303620bd442041b183ca02fc026801113aa131a05fc84d10a20e0c00687db066e01b40268061009602fc0c288430496089c4248569185a08620c2c011170a293a05fc04d002202145268841109a018405f885713260e0c00687db00da012c42382ef109215a410c80d1941e0bd205fc383001a1f6c036804b108e0bbc41f8849031203444218219141e18ea026c84d018a092c4ff837f00c200343ed8185108220fc06780bf10a2013442b83a7074206c442a884f140601f433e819d964a2122026c00d0fb6087c423820305de210c2b4819d0c86) (ReplayFast.packedGroup 6 0x6ce00b81b281a3005c0684377802e0dda120c0170481123600b8a2c8917005c49b4313802e0c4a244c01715650b4e00b82d2841f005c1074475802e2e92162c01705890ede00b83b688e3005c3d043b5802e0ed2234c017153d119e00b8afe8877005c4c540c7802e031a1dcc017077100ce00b803287ab005c1ea442b85ce079411b8b4c884f11f459943e188820f3c07f8b3707d50f1622e809117650eee1fc8b2687670ad404b864d02fe0d34515402b818202bc123802a876314ec4ba43ad963a1c2a1cac08702ed0be612784f4849b245451841ff874e2822067c01706362fc401940bb855e2b5a02cc4d50a65015e0f281fe80ab03fc20782f904c5014e289896e8047033c3ef4017802e008c1ca82830b15008e126801780a619a434e83b1004601543608017087a1b9436a840f01fe255c35a82210dc1008e1d88bd71006008a02ac39500ae01541d640178d82005a011c05900aa255200bc3b1072a005c5bd8b04802f0e541598017004604440c08b3d0176016402a8905040e2bc457689ca87630e542a289050562115c29043ad84ae0b0c13f43958d8a014c1ca84bb05110e4615788b080b7107c04c4053872a0a1437783910dd2015402982e90c5216cc34e805b04c90e461ca83ad050a016402b86ef0722259437a43ad80ae015415b827f09e61afa1d1c51317990e764f98034872b016402b8055085a10121c8c05900ae1354259438f89e6267418d438d84ae2b2214fc4f5053e2c9a075c2ab01d50e2e26084c5045e2c9a0f4c1e904c613b427788ce87132a24464414b8246052a1c3c54509390e163e988d50f7907760a281bb0082077403780ab00a60d140ee812300c10e0e03b807d10cd0d46215839f16290d3e25289ca868f1d3411d878e868b10142798316864708ec3a5431f80f601dc03e887c862f2dac46341dd862e06ec25b81dd016e05140208053047a09a42028b6b11d50c5e0918316863b13d418dc3e107be00ca18cc40d0e610c5e02089eb016212dc591431594fa1012184ca85018a0c02125c24b030d0c1e3c187a70f521d5c4788772855b07ac26141ed855a07b41054145868e312c2578031028a02c40ee40838106153a182c0af01860f2201fc053007e303a181c1770302114444c430181ca0f2217fca1d03c50be62d982be85ef102c45142f59356109a086c10d06550bce27b880a85df1e845aa42e989fe141a164c2bb04bd0afe30985d1035226ec5888492857b0e8404c413382661f9a138c23505c1097e1748a290c5909763af84130ead092e26c84c0847f25f458a8404847b101453e82310859089605b87a113e230aa069c0e301a5088e17485d10ba616cc3158ab884432e04457421f88d60f64201421991ba235c46d88b50c421fea10bc7d3081e1f0a083c6c1020d074e15d8646821b12045814107820e043401940cb88ae074a01ac0cb0069084e1ca8ae480570a0417b4021805600820e7c455039d065e03b8c0082d3065c0b44211873e2ec2107c2af1545083627d8a9c84070c1c4d841e989f2254a0f3c1c104b9074e28e8bbc825f0b4453f412b825e04aa010c0190041074622a83ba839f151424f41b5808e26f20d9c04706262c020d8c19915fd06b609987e4804b009433d8339172d009601281ad067e0cec41741ad929e0d044124025804a254204ec63f134a181c04e8422833b124421183a9069a0dd20cacb2b0541064e0d4840f0cdd064607e8b8c831b13dc4164025804a25620c4cc0909e9061e26284c1030b08bc27041838a762c7209fc4f7144103ae16480ea827b06f41af413188fa1b62092c47d07b22b12090c4e51686130a08fcb3f1579046622284fb11a1045e22389e281b315144d140d1880610040928b0a819f20a41b28826819315145ab40bf92fa02941a540a78a3a1272052c395013102761b1836713b1022e0238a26811311c424d8397080d01b6231861080cb00c40fa822f035d018e14e829680c30104038405f823e095c466405b81fa0522028c2b502f5013e285813f0b0e18c2026c475080d012e24185568093066c4e540398f2e130a012c67b067a20c2009c1fb0b5a0982008c1ed0989003e1ab84c4801b0abc54a400b8a2613e459740078a362eda002c25f09c1000e1a984c08003000400188410422087410b88451092210c42382ef0025000e41f8001000e02ac00687db0022310c4248213189e0884422400180020294002883b000e032400687db00062104005883f0262212c4d68bd08017001441d8007001a1f6c42880e5107e188442240038376001c05881dd16e212b418f884c8003000c4208c430001000e002800d0fb62c1c00180051076001c064800d0fb620fc0c3859e8007001441d8007019200343ed804b03be21140728851107e04c40c3800f0bb21564005800315f1003e002883b107e061c00687db0262003a005c0070192003402487da800321240058841109600940048001000a20ec0c88007019200343ed8039108a0394428883f067a04c44f74039804a0024002883b001a1f6c41f82e513b50096002883b0322001c06480b1001a1f6c02585d9140a163c501802510962dc4591884d094e1572012c00510760644003800d0fb62144072883f108a0b94505400b800a20ec4248191000e032400687db0096002c5c881df108a0394428800f0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c3cc844500a912763ab849d0e7e094411b879f0d821ea439682610b66174408a89610f05045614181148d83116c11b86c10f3d127611b879f08b61b143d48c110a861272362c53b18211b064df849d8f0606a41f5c7c916cd08de2c5823705061e0a11bcb3b046e2d843d442378eae0c2c385879901fe28642d985d10b6216f4128872d0a822eac1478a2f176a05440f282370e7e0ad422b8b4d02fa128c14d849c84c7098c27783ea8d7f2bd44b3462589e6189235ec74504761cca33ec67d0e591a760e481c7006509a613484f48ab706040be80ed17f1153e202840707b2153a0b2c3f909e9020e157845106ae156c0b2897b0105187e262824b1619153625b854d030d11de27d88ac870f11ac225838685370114590897a826b18a4313860312be11da01ccb2b0c3e00e2099c29b15f504b634e86bd0df904ae0968135026604ac09c87f2826704d409987e88d7b08ec37f46b58e8608ec3c2469d84761c1233ec9b30e7d19ee0698bfa87e72dac04c43d587aa0fca113c2270ae90e6e1cd84e08cdf2cac56a82a08cd3118c4dc88ae8cbf197c56e410796820c84083465f936e22ba32bc25b1171044e08982788adf0f642b74655837600e22d4c56b0b51193611d873a8c931f4c22387b8861b0ca41aa830c8bb70d54326459385660a422c4c25715550f2e33185a70b260f2a1d3cae3074d15be1ab838a885b1f4c2c487a6864b124c261424998260922071c57b14c6038c1be4067824615bc192842d03b20d14033814e844b0894190823c889f13cc18b40fb855e117407d408393121304262809101050e9e1d384c0886b0d5401941ff886a0abc0ff443588ba0abc21a852081f70a4407d8488886b058c227408188a210d404043bd877a26a22d3c3530a9b13042a2c35307360dd2299c3550ae1123e1ea84f4891306bc26181f300650a460848b9883ff11741ab8a590ab6058c0b281fe832328640c88290802f058c2288ac10116005a107c20f03e612220e7c5450b4e073a23bc5db0c7a2d3a1dcc53d077202c424785e50a6614d423b854c824323c415d81208c8f079414742f385e6138c2768498819f11044e140818102033a125c0c5049502060408085086d190e1598b828c83076c25943e9856a2e0a1e0c44908220c441f4411d855e284207dc25702be041408e83c101f518f62658bda8a0b13243d743e989ee0fa4314850509c625721f4c5f707d118ee26083510a7118d606289c88c4b076413f45618a0e18b42b0462188b6043c0c0414d850205320d1c4dd0345187e0eb80048c372a9c13c46198e6a111c3974611899206321d1c5f30ec60e8c3ad460d87e21c2a305cabf0ebd17fe3fb85f38e7613243ad438f8ebe22bc3b142d385a60e3a1f4c3e90c291606255897d098115462a2855089a313442c044df89be1cf2003c2d9000e174c27a45f18e8e11143a1432386461cda2e9c6cd0ba609fa2f7c4d5098517a65a585e48bcf0b7c2a6420b942e266c105432386461e322f2c4dd09b6031a2f1c7ab09921d0a26fc4c90ee90b4629f82d109bd14be14a8aa503ca0d34262444f86ae113c21b852f14b1178639284c90e5d177e2e7874a892f1bfc264870e825f04bc5864337902e0cdc24b41a3818e0db416f81a28bbb131426084dd1619174e1fd826f0a6d173e26487b88b23164438545af863616ba1d3c3a7030d172e30c87c708821ef22e4c92907ce22a22cec327030d0196032859c8b8f02c405984e08b5f0d7418645ad898a08bc26045a9895a130a2d3c4db173916860fa80048b3f266418b459d86aa131210bc2170e41166e54884048b332b8c5b984c0866f0cf419b892a8b2f1cd41d5872e8b2702441e445918e320eac38745838fda160a002c005098508be11781f48b1f248c49083331021125e409832f10290cd624b881f066a207224bc339092d160e2c189468b130eac3dc458390420ccc4a5457f8b4a078a241c58902850e1646a8384843f048c10f4385870a1e621d9c8af01fa0eca1b6c48306d913c627d84f08177114405d448f8a7a123a1c1c0790705067621f819c8af3111447e4179805e05e2036c43f00d915ce28a8b4889132a8424445718652114a1c2c503070902a61c980a889d72e843b244c7808e0fda0b2c165098e10dc2798bae898f059421c441d8556131a169c41d082e1c620e7ca8308e6073c16943e989d60fa22b6c4c3098a136c04c4569808a011c0c0456796d600ca250c47d0941133e3a7876b099e1d4a06cc45701b1158e60a8b9b0f790c6618c87348ac313fc3eb4385882e0e122aec1a1090900e6595803884e306641384559904222ac09b88fa891f0b7c247455781fa0a620cac257032915462258520832b0654573447f87b211fa2a7c0af016612122a6c2dd018d0b5e16a82d7018d139659983a70a4d11e61408114877314f423c83b90945134e4d08af3145d133e15d879a859b0b3406344cd864a2d02263c2c50911129622083cf0bfe286224fc2b50937025c22e817c8243079409043b388ba0eca249c4d709b2031a23cc4790939120626a853886db1204063402380461f8c1b1836d0fc1123e23c8536871f1e7c20d870a802f005c1c74083802e020a1a2c01706890c7600b831c8637005c18d4317802e0c5a1c4c01707110bbe00b82ee836b005c0da4225802e08920d8c0170361) (ReplayFast.packedGroup 6 0x9043b284eb0a1618a431886330bee180c30a85870c1e175c305838f01a203340d5810108c2108c1c08490820305540a9803b140a17642bb857d0bda04040d48ba90c8a0dac1d7833d028106ae0d58bdf17510336529824109d6059c07087530e9e0ae406682390e4d034605d8a53048213ac28586290c0618ac07080d10e9e1d8c3af86a102fa2a94127834d16d6009c34e85dc84832d84068417d8c0a1704297416781c203440b38a530ebe02ec3b18441079e17741a68b33059e117c21186050c56142c54184ea80b314fc26a82d1067e01620b3c0d10a7e1a8416784e501cf302c12040d181c21dac3a780e701a20aec06c875281a31dac07381670e7618b431985d701b203443a941678ed603843a780e7132a005422b875303ca0ad4103862d0c5216fc0be815115b103860568a53017613dc15780e1183613ac285862b02ce25c41d14167817613dc14683a281c30abc529875f0d421dac073845701c2104400b8569139a28cc10784c5098612dc60b40e18ed6039c22b8a530ebe02ec3b184410d422af43ff86290be617dc301838f01fa0e9c157856902f605440af815b154a1224070834d0a8a061a073c0bb0ec6294c3af876509d60eb455e40d18e361c9a05dca5301a2059c158855109d61a840e480bb0ed60bb422f80f701cd0bb60b381c7039202020b3ca530ebe0eec3ad844901761dac06885f30ffe294c1c384ea81a302ec3b58a530ebe0eec3ad844901a217cc0c640d181761dac1dd86a102ce1d3c068875314a6117c0e9846b09d5034635081c703920c6c529875f05da1044068801685db1a841dd8167039202ec26780f7899624b423a40bb96c21a8407b82ed098a06f405d831b17150bb607b82ed0177011c02280ba85db0d7435080f708d22c620b3c011038e07240b3835d006503de228874f0a2a294c275875f07761d6c22486a105da128458c835d01ee1a742ff43bb824a2a641ab854d07950ece15d874e875b0f3c09a43a7877e26a2146c9af0a7a13ac14686290a150a363af81250ec60f3c29e84eb017a14fc3a987650a3a1a842d585f70c060c3c39d850b0af218cc04380950bae009c1c9874f0bba0d343938aa504761c6c14681fa8727284412b81f30acd0d163268726867f17bc1dd8bc8861f0f3c1d943078a7e1522155c03d0ab500de01b82aa85f70cfc00b42c780ba005a10bc563042d0b0e2c2814285570c3c2af85950ce5097e29d8b6c817b097c05e429f86ae187a12fc5cb04be07dc0ff856e850f025c331425f84be02f2141c1630719097e2f88255856a2bbc24d80ed1696176c34e424795de03f450c85b10b6616f42e8842b14e5085624d81510c3907a627c81e8831716cc301880081c32d2c24940738b8e01ca067c5411226281c067826f080d035648b893903be20da067c2550a1e0f6c5498402819315a40e54007800e095c5dc82c305562dac2b4820e800f2e7c15582c312b60b1c28d8af103e22db40b980d902de0bec1238a49163e03844e680990982001c2e384b70b02009400b400795e207cc155825709aa19bc0034055856614fc4b8401780aa1e9c00b87a90eae03243b9825111822d843cf838508361832064c2af002e1ea460d80170f5203243c180550f4e2b7c3ce82af142206f40f28a1f02be095c27b86c90f3e07c42b381c9008a1cfc396823b12d20a7c5aa8793079a15e43cc40c9802e1ea402a8c0d0979005e00b878301b203243c9875700aa1e9c31686290b6626843b9879f088e02b4308873e8193005c3c1875700aa1e9c31686290b6626843b9845d01921e7c31485b313421dcc02a87a703fe1e744808134802f033c00b8457056e0aec3b982af04ae0a840de8bdd02be1b242b48566802f033c24382e300aa1e9c31686330bae13f429186c70d921b0c31b8b9504be0b9c26582150726117c0c580d513c2130c0f28757060e0abc00b879d0a121272067c0550f4e18b431985d70f3e18a43ab872d00aa0b8c29185470c4e257c2d987a705061cfc15a83e90f3a118c4ef877304ae003406787988507015417185230a8e1e9c27b823b0e362ed413082b70ee6093c1578b6d07220a843c9879d03ca25a209fc51912d604fa11bc0fd171103ae47b8a1880ab0a0c15b82370e1603ac02a87a915960a1c12b878305761dca141c0550f5208dc38580eb068a2c7414384b50f061cb43d182830a0226d432586510b66175c38d873f038e1d5c56a814b177e03f450c8772868b08dc38580eb00aa09f425a80388507117c02a87a90a3615043cf84630f3a0f642008ae3086508de3ab82830ee60d143cf89bf046e1e0a1a2c0eb0b150a0e075858b01d61e7c1418b470f050a0e02a87a904a20aec0d48b7d01fe1e6422d83ea846f06a41a240eb896a015414187830e5a1d5c3d480eb0e7e08ec2698773055e1d5c075823701e21e7a11bc2830f060a1438581a90cfa17442d9826501fa03fc569879881d703ac3cf8237015a1dca1a2c25700aa1ea44ee8b190f321e7407f840f0cbd03ae142870b0eae015436480eb04de09ac2c48b1916aa1dcc3ce8c190f3103ae0e481c70b3e0d141d38bf280ab1d5c02a877301d61e0c5b183ac81d70a0c07543ad8a760eb43cf853b00aa1dcc15f849d93ba1e6215fc44501fe103c15f82638b6617dc13140558a761d5c12882370f3e060c3858115093a)) (q (ReplayFast.packedGroup 6 0x86e157807900f62cec43886ac842f2b342a94215937e1bc2105c4ad0f2d07fe22e837506fa02540f141eb85960b320f4c97d1009053601881eb031d04c61f8814d16aa096c09883d116e9078e042843482630534098418f89860af4262414d856a024c310413196962d5412c83d482530b7c605406997da2262025cb4b006b00d416c804b005a007401884751132071c4c68a5305be0b74034812307fa2c04094834b142e05da094c3b515c205da034c04b006a00740188475037a0b7c16e890d018e0ef42b6404b806a012c01a82df05ba0b64094804500d20ed43534129806a009c2b3803309e609cc19084048227044c3b24069803e07240fa856c80970f6423e8a77080500d6025801d0082011c56980350a7e149c213814d097612dc3cb806909ea093c09480a9042e1c843e183e10f9504a612785630a1618a42d982610e021564135812a806b011c56981c9003a009c25d832d096e00d409482890262158c0f14131974e186c3cb85388253011c02087b2806b09140238041008a007419181e9026200d45738b2316561e5c060834f0a6a146c28e808a806b048c09484f304ae2b0c02487c3006a206444488c5073a239a01ac18f0b920f9c01a418f8002225c44e839d0fd500d647288131106230c0c78b79006907a614489271242229c40883e702761c520f1c50b0c5216cc0e9c24f02f1012e25d81d306420f6c025840083b30984054417984c202ea025c0270642114c4e682b507b6012c5b5825708fa0124533817903b2146c0bd41d98a6a148425f820b0696084c1bb83ee83a7009c238803309ea06ec5d3827f07f62cca0e0cb0104aa006a0d3c341002d069619c8016831708a4113416f801e1ad4207874704761e220a7c0ff03d1044e4d0877a80bb08ec02e81a903c6168c4d9410b89d2141a084cb6b0b31041620c84130f79013e22b8972801f0414007853b00be1ca415781a5143e05bc290400f80be1ca4007804f0c32069407e87270e6e069c17941058e721444007804f0c32069407e872709f604142f088ac820b0bfc02fc00f009e18640d280fd0e4e145412881050e5628644c785b10bc216f402f87390c8e005202fc28b00be1cdc027800f0c32069407e872704a2145408287350e56263c2f086c50a76053c39841058516017c168404f8e4e013c39482510a2a069407e800f0e6a28642d885b30b7a174402f8737020a150c29d851d0e561ce410a8a65145e0a3c39281a903f21bec1f880bd131d0416027805f0e6e2c74027805f0e6e1c9c0d280fd0e52003c37d8105135e1cc4110873309760f2a082c00f0e6a103c4d7873080bf1ca40d280fd0e4e003c39a8be10e621b4c085841b0df5013e0078007009e1cdc12f87390e4e1cac0d280fd0e6a26bc39880bd03162ce402f86fb0352197c0898733056e0f643278ac080bf001c0d2804f0e6e19e40828109050a095c12f8123138e2b2c02f8231006607040ec80048317003c39a840b068d044e12b82af034a03f4393800f0e6a0e44151873302a210fc2318add0316184a027c7270e56069407e800f0e6a140c5f0873102161bec144841b0352088c15b82570226013a0d2c11508b60fdc08ac00f017a1c9c08a87370e621cd418c84fb0cf2142c31486310c5617dc301860f034a0abc14c87330a260f3c2a581a70af20c3c0ce809508c61ce400d8392834f02b42f041a58e6e142c31485b30e4e26843944115897604520a7c2bf03061bea08ac1330e62003c39a8017081602f439386fb01fe053c0d4872b0a86045439c86430e6619a4110859716da1ca208ac7310e4e003c39a853b057e0454395414f802e1bec398872701fe003c17b873482670a140a5412187a20c3208fc441150d03ee2208bc48107020c0ff40a981761da2044c1990265000e26b800280d313cc2e94067806216ba02fc3db0b35003e00782b916761cc402f86fb01b21cac5b0873900ce121c33b8675082a18b431485bf15d21ccc5dd865b02a21ca456c82c903a614c410d81a7034a02a2033c0ff0e4d017e5b08739001e19e42c5873709fa03ec393811f01fa042424c88ed049e1ca4091814f00d2019c4e382250112017c5ac411f801e052a07dc00f0b161cdc45e8727043e005c59d873116c21ce427e8a630a26115c2208411126a202407e870d074e1782007ca530e620c1c39380fb0e6e0a1437d8b610e7203fc2a080d90e562db43948251143216c42dc85bd0bfa2e8c147801703ca104c00788af0e6503ee393830701b2294c22b8503051203ec598873881f71cc406c872b0cf218b4313811f0e520abc12b80fb0522132c31b82b702462dac18b83890c4a065208fc95f09fa23b408f812107c613c210fc21f0e650c1e3938a530e621cbc18385e108ae0cfc39b82850df61cbc2f080ff089207a418883478976005a19fc4490cf206341e087390772005a183c457056a2ffc39b8a690e4e1ce407a82ff815a1ca2176c311002d0b464df87368573162c39b42b18a82112c5de413f89ee04fa02cc4d5060e0162146c0c50131092628e851b049109061a38738847304b437d416785fe26820aac7d905761e320a9c53b13820b6412b85d28283101c5f984ab08d904062808a5c81c313242a540d1939a28cc21840cd939a026205dc69b0d3e13dc529875f01761d8c28983cf088203843a781670ea6) (q (ReplayFast.packedGroup 6 0x1dc03d8c1e807b110c21440378c5a1bda017c037005e00043168b610ded00de01780010dce0f5c1748017096e1baa017c6bb000e1acc31485bf0aa602ec000401180f201f434b8aa50d31002611d800e80031bc410a8037005e002401e829d00c612fc2ba81b900020a145e34001811200bc12b806316d601a402f80110012270401e829d008607cc0f886bb055e000413c83fd0a1e092428d807500662e6436580a505560cd404b4001811200bc12b806316d6017c004803d053a12fc2ba81b903e601d40198043055e2e644be80a5080e00040358025012f02fc00b4001805e0abc0088069001200f414e80630112095c5b5805f008607cc03a803317320fcc12186bb00ee0004335809710ea22341728888812f05bc09c886e812b041400b4063801200bc01e829d0d76004403e8077012a222c439807d00ee018a04ac009005e00f414e804303e21aec00882af00fa05cc29082490a1a24fc47c82e5124900f6004803d146a0e0a01ec04302ee0224017825716d6017c00481f300ea00cc5ee8043012a2aa428d850f04de00f2044c043005e057c32b406988b6010c1fb406385ca09144424043805e00240f9807504ae2dac0778192807b2dac0f44009805e095c02f8011055e026c004807700f60a9c08e82a1007a09bc021816b063e2164436821102da2202021c02f055e095c150801100be00f4142807500ee01ec4e684c3098a063c1d084bb05ae0184048887f0fba000409d866a807b095c15782a702be047403e807700f6246c43d821102e605ac48f807b114a095c03e891b16d601dc43d8075008a00f4019804303761d945df83f70cca03fc3de405f805e095c157807508a2058c15381f301160c72017c02f002201e4034805f0d0219fc5ec821701fa018a034c6a500f201ec034405f805e017c359406990e21a4a02fc2bb00bd018e3468683035204cc32c405f80f201ec14985bf009317445da805e8087225448e402f805e1adc03c807b10e21a8a01ec37315c100be0178aad007a010c48989f7179612fc16f8075018e01e403d819711be036c06e826f04da0862021c03d002200bc024807900f6294c46b807b00f2065c29d8b1d142e1fec126802711ba010c11c813711350126556807900ee15ac25f85750342300c23383510122217443583f9096617d4432403d805e004401e84bf13ee15d40318c02807b00bc024803d085e066c0c4403d80ee01ec4898199040a21ec13384f4805f14ec008802f007a01f403c807b11c2004409e801100f201f403d857500d223840de822e80d3004401780498a7600f60b881730a4100be1c1802f12260a5c1c5402f80ee01f403d887d07060d7c01680688023004401e80ad009200bc1c18097122622640448660812f025c008802f070601dc03e807b10fa02b404c888b114206c204cc07d005e01dc0088099112200f4056838302d2216c024888f0012028c04f80a10a4a134408d4099812e00f40568011005e0e0c0b4804900fa01dc138888b080e01f403b838302d2216c03d887d030a026c051807d00ee129c25880d710ed025e01e80ad002200bc1c180c3139603e4388402f809202b401e802f018a030c55683a105c2025c1a9814c805f0124056803d002203c40cb8099169a28dc0174099829a065a017c9cb005e03b4577809881e30124056803d097e27dc0788abb012e2bec10284f4812f01244fb80ad007a004403c807d00ee21a443588630a4a04c404b40f1809202b425f89f700220ad403c807702ea11744f4815910d221ac0bf88630a4a03f40784159856a06bc156801100ea05640818193808e00ca0bac03d162a25f42008049807a004402480c30336067c1c1849f047d012601e80ad002201e403b807b02ea064c1cf8bf5090a00bc5b5804910be218425f82670ae9064e1c1818995f60a5c27a4175876212141cf839906f105b60d6887e807b0a0c01e40f18d6e085c351403d856a00f429d8b82807b114400882b500f201dc03d86bb007a217c4f480f110c500f635d801100fa01dc03d815d007a21f455d888b01e31bdc15d86b2807b06e41ec801102c201d4237835d08a20ad40da8180802300f4008808f040e01d426284c3155a068a04bc6b70dc61b6c55286090b8a154c351403d802200f4373838d02d900f600880970dce1b440788017075600f2078c0110dce114437b86bb011e024c03a807900f60a0c3598ad90b86183c0988ab108f611fc36b845f018e064c33582850246089201ec451007a01e403d820711c500f610985cc802300f429d80f100221b9c0b186bb0d661bdc0b5807900f62b642e1860f02621efc36b845f032604cc3354011807a14ec00886e702db01e403e807b0d761bdc35986dd05ea2b62008c01101e300f429d81b90126025c078808106b606fc0c440f1807a14ec0dc809701e214ec0dc814d82d225f43f7840907e6030c10240f1812e0534049807502be080c019403d82e625ca01bcbff03a2086c078821f006e05b401e8349044500f615780cb02d100de15784b9065a121c1108175007a2b8400f8037019602fa01bc09f00f201f4474889f11b200dc3fe4223829204ac33542218dd601e403b807b10be0e0c2b584bf10ba21ac254834310c9087e22b8bfa83a315040e8821b8d3e03c418582af0cd6086c07f82170d52104c32982b10d5d) (ReplayFast.packedGroup 6 0x2d2c25b8017007a18c430786290c0616cc01380ad0262071c34e811300fa113c194845300ce10041a6803508be047c08b87aa8143095405080dd0002000c25b812100f215bc2d48135138e09f409184f30aba300c3f784ab098504d600b807d00c222da090c0a1096e0374000850302420a240308007026a13d42d4802509560ff4261813d04fd04d62b784f304d62f5451284ab098603045864121807a18a42d985030242093c0ec412185022d2c09a85a902422b9c05880c1045a0c9209ac2810a06020a090c0dd163200d427a83cd048a028400084b7002e00f431485b30b522c340898ae7098604d445084ab0482298c19b40a181ba055c01384b700060f240a680b10a06260405084ab098606f4586861704ae001c27a828907fa0522050c4b701ba000400183c9077625e40ab8305120e140c14480070141037609080dc82af009c25b8003060205344c08017001e000403e80790b5224220a6cb4b0a661a720a3c87903be221a09fc3c3004904ee59a89cd08e904e64e682ee826f11440b182af0116297a041c083156d04ce12b8a1115e2271448c83b70a8d04be21980348237007400f81f5031d045627b8615031a1d42027c45b135e131c1898031009d02761e784450139042e0a38b52804b00941a58016820f0e4401a410596b600d2070c2d706bd006600c80ab13d501ae3fa84f4809f06f40c74035809e26fc01a404f8f0e013c3b1405d9262003a027c03500ba1d14027852305c6005405681e504121de202ec10501c21f340fb82e3006a1f1c25d84b5002e01ac007805d09a61c5c3bc828504ae00e44e3410581c21f340fb803505c601ac26980990ef1038601a8523009d036e11d84fb0d7e25da01ac0350f9600f431485b3015a038201ac745006a01ac3e5803d0c5216ac08289cd031e036c0fe41058f9600f408386290b6604143e6808301c303843b14107806a1e1a082c7cb08ba00d4035803d0c66175c51782e7056e1de41578257054203e60f980c8806b00d40038778806b00d43b140f1939a03b60c78b0d051a187a01ac7cb006a03d43e640d1898a063c1ac801f01a1039e157825705ae0a845ee81f102b6031a070c9a10ef103765a583d108b20fd417740db8a0a1d12041c11d010628ca06bc33b002d033e39180ff0f8903161f383e511e5026622b8098814b0aec0c840978a0612f2041c45d055e15a2000c001023a07c412b82d9006a140c031809716462e9a031c2af04ae0b6c15482d908ba169c063809116d62f04148807a8003029412a8083006a2d8401e86330bae18c4307862f0b4a18a430185b3017a148c05d85dd022626841308265069a0d5c20686b10ede1cf4277825301fa1de40d5811f085211942308157022a163411d81e10e36018c0e680008187012c25e40a5810600f431485b316c2044c20680bd1696029404f81c9038e02ec130824f062d029610680ba810700f431485b30a0602a44d0877680fb104403e4059807a18a42d9809f010500d616784e5006a14fc5a580e6806b016428180a51696073c01a84bc814b109c003812f139a15b2051ca33031d0286159855501222d74081409f8be6268426f409b83920c5a04cc2af121501ee157820e80f301e403d409789aa095c16c863b09e9022601e862909ee18540c685130f9900f60448b3b0c5a025c3ea850b082e026404b80890262141c271862d09ee26bc25b844d0f2a1d043ac87b10079026604b808907a2142c28384ff0c5a1bb43e8841708361e9438f8ad3131a041a04bc50b00960b4c1f880898112141c27f862d0fae0224285862d0f8a104425b801681132d84285804b070900f607089a70c5600f2041c13f09c613b4500407d882e1ef2000c00114c101ee25b8017000e091412b8277056e09ec27a83fd12ca090449189210b1e0cbc19889fb127101e600b84af03ba160a03bc34d023d01d61aa854c80d306640cd8912809f26fc3c387cd0e66013c3a280750e2e01a4196807700ba1f1a03bc473019e27f2027c7cd0ec601d438b853b02621eec15f804f0f8d01d60c187cc80d71af43c340698f9a005c5b086df0069018e0f089a1036e087416082fd03a9017e571859d0b31010e07f8262806f0cc400b402f869612f2009c413002d004627c8a788003000428180a9000200443148507006e00bc274807700f6004a017c02f001200de00080110c52141c27f86eb0a1618b401b868f16be1a34206841b082e1a2432c84cd0d0900de01b8001002218a428384ff0dd604c45af8001002218a428586e7081a1b5a01bc001002218a401b403d82160982008c69f0022180c2d985ab00f201f403b807b00be018c132826101fa13bc56d803d0086080403586ce807b01e403e8687007a1a2a031c0110b6608dc132405f826200462df806300d2004402f406b8a2e10a2008c06300d2180c2d9806b050e0044481826480d701f403c8603154a16fc36782830d56154c34a406980d601a42d5802f00ee01ec00481fa80d716ac017807700f61a240fd823b0ce101a6343867f00fa01e43018aa50d1616fc2a980830d01018e031806900fa01e43018aa50b7e16cc2d580430d1619fc2a982650aae1a02034c0690c0616fc03a807900f600440e481c7015a0c6c34882f9052901a62df8553015a1aca031c5bf0b56010c344805f8d2e154c05686ac8087)))) (q (q (ReplayFast.packedGroup 6 0x15cc0404007819a116c3b0800d0016000c003803d0576013a003c43d000e011c2b9803a8017116c017845708b6033401080a9006a10f43b0800d0006016400581510a26027401e88f3018a03f41ca8370806b0334289843d08b61d8431185650c7218040068021005e047c1a6836500a60d8c260808309b6152c2fc80fb01fa002c0a8851b02ee023c2f380350a6d014e044801f00ae131201ac00b02a2137403d81768043117403a40078a2610f431c895f0a56139c003400d88ae033400680f7009d003622e807508be000c28d845b0a6e115c22e80cd087a02a4017803d00b20944025809f05da03c425280e901fa17ec2fc800d0bd605f4043842106dd0036001851f02ee19b41814007887a014c31e852c80070abc12b80031696021400380a1133e11740458316800f003401784f9004211042898257055e000c15182b7015a256c03f808912ed000e003807f00c62d2c0018007055e25c42a3800d005e02140548035053a0b5409980050f6e01f2001c1510042003401784f90a26018c0428007011a02441a684c50006016c01a80a880b7001c03f400d810a00344d780a0801b26bc056800d12b600840af8b4b08b60f441fa89cd00b5003601089af001a110c03a400d801a018c2a380210a262b4407e847701510246220883280b700cc0f984c3098a0e8402d408d815a025a042c0ad003d00d612b82af0546057c0ad82a100420b8c2208513006a036c007403580c62d2c26481f103e601d45b68547076e07fa010c0dd00c603340468085015602d405b80b9004200d406c848a811b033404682af133e05ec04580ef0065023606880e101cd019e078802e80c70abc08e8aaf00c607cc12b848f021e2b4a031c2af183602b45578113143e0374289811d03e6054412b82db05b21d8405e8063090223fc2f284f5079a024404b863f0c0e10a418b81950096023400087070786027c033889306d200bc0a780a881230abc557825705b6179408e84bf01220dea031c2af015a287c06e811d03e2054422f8063012e040a089c0ad055e287c06e81510a36117422d893b012e117c081c00b005d03e61e7802e81ef118c02c403581ba033401a40178666005a07ac33d002d03c6205801681db107c4e54035886e00d2073c439006903961ab803481c7057401a40e186ba00d206ec163006903461ef8034819b114401a40cb87b200d2064cb4b0911031e092803480f7023c1b6407988fa00d2033c07b00f2046403340bf82c200d2000c0010e4102ee00081548147000432440a18002173a04fc0010859025e00085de81130004191408380021bca040c0010ee101fe000878c80f700043d6407980021d7203ac0010f71019e00087b480cb00043aa405980021f4a027c0010fb1011e0008780807b00043be403b80021db2017c0010f8500ae07f88f280470a040a5401f80021d2a001c29d1221000605d80010262000a000c001003e008c07a877680030004011877f134216ec319803c803f00f431485b300060ad4000801f08ae036405d8015040e2ad4132401f8a0602a401e86290b66008c00089a10efe00f431480030b66008c08981c703922d2c1d680350102117c07b82f0800700bc000802300062d2c30f801f08ba0a7c1a9801b00760acc0158b01030228d400280c1139605ea015c2b300560f1406381eb122a2fba01dc00300360004011801f053e00ec00e8047008a168406089cb02ed00ee01180030002007c03280391696140c2388a330986001411a8ba6803f008c00080f10046000430f801f16960d7423a401f8002008c00f80ed005e016405e80cb0002008c00f80ed08a215a2017c001004600bc00f83d3135e03b2017cb4b0271008e011800194a60002011c023055e115c0568137005e03e4068402f9696169c1d380e68047019c2818b4b007600d4011804f005e2db403a85a7077a151c162807b0b26158a017c03b00ce140c056800301a207c44e68a33008202fc260818707360e94017403b815a04da011c03d0c5217dc01188af083e140c05682af000e151c0418521001a10f42f180888047027c00180ad007a18a42fb807900ce1954196800f012e03a41a6803b098a13041258187146a28cc1cd837f008201fc011836906c6051a04fc0fd0a0602b45a58067055e273404f8b6d02062e642d383bd0a8e28d420e409f8a26107c05682af01a207cc064843d08b6178c3fb4097883e140c03c80670006003c2b086290c062a940a8895b0a8e02b4157899f16da025c32a89cd017e20d204bc041039501e60568b4b147a292448a80c701ca288c3538137000603340c340678006025a026c74904761e2a001c5031696009c25b806716be000c0268b6b16321a740c78581037a28cc05086170082046c03c80070f660a22026c24f007a18a42d981788007019c01e86290b66027c00e81c9008a261c0e98b4b09ea013400140a189b21902026c3bf024e0ff41db8325092607c45e44003877e000c5a584b7014209fc0ed84af009a0eda050cb4b01c2130c21d8140813f019c03ec027169601f412c847103c615c203ecb4b096e115407184f5062e06f40f784c3095600941db812712821892033c0a100ce072403e83d31632000405e825700b300f431485b3013e016408a407d8142019c02084b70b0204fa033c0a100ce273409d80a280cf) (ReplayFast.packedGroup 6 0x9bc013807500ca05dc1fd8020804f000c034802304de03cc5b7806480470064044401f8076000c02e8a53121e2d8402b8011004a07041e14011800601340084019800609b4031820b00520194119836d00f2007c01681e701da01745298b510386006404c8024803f016409440018002288c0bb40198006017450b8019003e09b4032829702ee2d44487803e80432d8406f8045078e021c51d401f84d2000a00ec05d000500560488a6a802301640864007802a003a002ca63166a273400d8041000e00ca001c00500062c8c02481dd0021001600e823d00861474001822b138a09d40eb8231016e001428d84f5062e186c065801f0115007600184af004e00e2002c003004e030400e84af1656001200ec12712820c52001c00f0076000c04080af00420c14038802314c600c2001c03b0086146c010801d00ce000c01140118042019c01180430a36000e0258011006e000a00ec02700ee15ec00e8a63016201840f6805304f90076021851b00422ff4020801d039501de010803b00fa008c4c1806680e3298c4844011872e2b8c0084037806e207417d8942806f00dc0d2881a80cf00c441080f5128d00c606b81a71035007600e8031005211c4033804b021101be078871280cf001c00e806f0049001e003801d00ce00c4014847100e201dc0a289c680ef008401381230a9d019e02e807080af042c013401780ce024c00b8818800f012c03b80b300620cac0128007003a00b405980b100ae01641e184e1019101de059803100960cac01280af005a00c400e802900ee123406580ed14a6009c02e81110133037c0bb4077803a00c40148471005a012c059807709ea294c19580af03762b9c012811101be032c0768176812f011c380800f0e06023403381670126005e00b8932812700dc17d881480cf204c49581a5125d0136255806700c6099c0b240018316000200ac015009901a603480008123005431a408f802a0902046c015047102260a98000810f0ec40004085802a1ad2041c0150259020600a8a3680ff19ec000407d802a0c2203dc015148d01de00a88a080eb2d94000406793ee0002032c9130001018e2ba800080bb0a14000405b8a1a000202cc53b0001015e2a0800080ab00543c24053802a0b82028c0150e09013e00a878a809712d4000404989720002023c0150489010e2878000807b0ffc012403b8976000201acbff000100be2418494805700543a94023800212ec0114027940e0002011c001096a2534013800100462b8c50389630b8e1302011c94900462532013c81f05f62512011c037128900862c58000803f03b41ee88be802b26fc000401195360f0a006c0dd17b9002e07f80430585001e000809916da0f0a001c821128e005c4a5400194a6000c005802f09f200f400080bd0a2a16d4054400181b2000c01e8001009e02a40178015001615ca000c0a900fe148c288802f000e002c001803d0176007c03a8449002200ac47985bb0b8a000401080a5056a003200fc03d048e017400f4015817a1104082400b8016025c0058083002a011c0e381c9004e014401940158152002c00a80ad007a01d4023804f005e094406c805908c6199c0008035094a03f4011403586ce0a9408f4015815a00f4017800b006a0164054800b008e02ec28b801503ca00ec0754035890e0ad40238547000e1482005c0a9009201540058255000600bc02780d900b200d415288cb069a187a01ac0e5098a00d42d64049801601fc02480a900a62d840274049815201fc005825104aa014c017801f009e031c13085b3134e17440be804903f22f9a024c00b04a2014c02782610b72183c2d885bd0c02031c07c805914e60adc0258049033a117c24084bc80a7095400f820903f2134a028c0e108a613042628329064e061201ac1c5006901260338058808f011c04b8049019a265a024c007008e025c041804901de032c03c812f01c21a72024c2b500a21c340c080bf01c617a404984c1055a03840194047812e02a4529802f008e16e42fe82b518360164589800108f2011c2dc85fd14a600bc0548097056a306c056803d04a2269c0be815100ea001c02480fd02f5012601783cf0a2e0fb402582ec808f02a400189a1007900d606584f48043036407e845706c200d40828003007a011c0c08021012e081c00a404786c20ad41f880a9012e00bc22485728043036401a8105009e01fc07e8457004205ec0a880dd007a2b440178047002100d601a83f1005d00d6001844306c2115c27c80350076014c024851d00ae054457584a306c203f414d817680af0f3c2218bc30849012600f80d9007a01fc0108c1b0c2a0124027405381b2000c01e807f01fa115c01082b500a2306c0a8804f0a32011e2e28bab015100ee07e803500760d3422b8097056a13141038180806b000c01e80d900fe03f422b8609006a171404b82b500a2306c0a8804f175a005201dc3cf08ae047c214845f02a2029c0bd403589f225b4010c5110a260414027400d812e028c2b9800b800600f2003c4570016001c2f780c2800f001c22e809703ca000c01e80a908b600340668075005e081c4d088710b6205443008177023e03f41b384a48017001c006800308b6117406680a9012e013c017807f007a005415d825103ca29cc35c85c30996181c03b84c0800f10f4001800700ca)) (q (ReplayFast.packedGroup 4 0x95c06d84430019006652987aa802f00743914015801e00540258766802b00ec001802900321d945b084a7003e009c00e870100c20b1c0568839002a005c411402980321d945b084a7003e000c00e870100470b1c011807b183a20e2011c93d00e6206200cc019003e00ac2808003003a1c040d4806d0a521d3c0568107068a29b200fca530076007412e8700803300043b540058076001200bc76b076600aa005ca53012a02f4163800b028600bc2c383a9165a175400c865d0f55000e00180230076007425384cb001e011c26184c100c22cac5718017058e004c0148a53003d00a65bf8806802f011c0468016804f193401540238076000c25384cb00460074023808d0982018457180168047007425384cb001e0b1c26184c100c22cac571880d095220c2001c4a709962d2c156803b09822b8c00184f30135000e03580028043016c001401f80aa00260048742803301543a1800905d5004616387f10fd6004c0424001800200a400840018046007c02c8047010200044b980cd0cda03b2008c0030042008c02e8019139a00ec00880968033000c02e802116c2294c0078019010e00ec1e1859101aa01bc5b087188043000c02e8027004100a6001805d004f00ec03040218006008400f812b04de00f403240218006007c02e80d30256) (q (ReplayFast.packedGroup 3 0x12c00a800f0002013c001871d01fe06a4005400394a61f02000c01d000600d40018001094e00ec12a80610786017c0124003802a000c007801d0002023c52980cf002e099401d85b7058e15fa001c00f0042002400185230a22129c00a800d007600740028101056e0aec008870316da0abc12b8107092e110406d86fe8023004c0114005802a020c07f8004801b002400a801d001a03fc028400d80a200165298047007600140088b5100362cd40d94009801e294c00680090eee00845b6400d94a6015400a82bb12621d0a004c0150032002452985e28013294c02a80030a02234c288800902020adc3bb8743055e) (ReplayFast.packedGroup 1 0x1d801d0096000438e80050096003c00082c70006004c22b807f006a001c0238818800b012c00087cf003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19102 : (runProg 6 (evenMask 217) (s19102,get4 s19102 0) p19102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h98 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s19102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6786 u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1101 u18 18) u30 30),(R (R (R u107 Z2236 107) u108 108) u123 123),Z3733⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6979,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u91 Z1426 91),(R u107 Z2444 107),Z4199⟩,⟨⟨(R Z461 u14 14),(R (R (R Z7464 u80 80) u98 98) u108 108),(R Z461 u14 14),(R Z461 u14 14)⟩,(R u1 Z1663 1),(R u57 Z3029 57),(R (R (R Z4796 u56 56) u90 90) u120 120)⟩,⟨(R (R u78 Z704 78) u80 80),(R u7 Z1981 7),Z3428,Z5586⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z6844 u28 28) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u7 Z1149 7),Z2310,Z3830⟩,⟨⟨(R u7 Z309 7),(R Z7075 u80 80),(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1495 u125 125),(R (R Z2505 u80 80) u108 108),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R u107 Z526 107),(R (R Z7689 u28 28) u98 98),(R u107 Z526 107),(R u107 Z526 107)⟩,(R u107 Z1793 107),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z4901 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R u71 Z2019 71),Z3506,Z5691⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z6888,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z1222,(R u62 Z2354 62),Z3877⟩,⟨⟨(R u71 Z330 71),(R Z7223 u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1579 u27 27),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4486⟩,⟨⟨(R Z571 u28 28),(R (R Z7737 u28 28) u108 108),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1836,(R u126 Z3302 126),Z5257⟩,⟨(R u65 Z849 65),Z2074,Z3593,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z6922 u28 28),Z163,Z163⟩,(R (R (R Z1310 u18 18) u28 28) u30 30),Z2403,Z4018⟩,⟨⟨(R u71 Z366 71),Z7337,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1603,(R Z2876 u120 120),Z4642⟩,⟨(R u78 Z632 78),Z1924,Z3357,(R Z5380 u90 90)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R u121 Z2128 121),Z3647,Z6725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6810 u98 98),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1114 82),(R (R u107 Z2241 107) u123 123),Z3741⟩,⟨⟨(R Z268 u14 14),(R Z6988 u108 108),(R Z268 u14 14),(R Z268 u14 14)⟩,(R (R Z1446 u84 84) u90 90),Z2459,Z4215⟩,⟨⟨(R u78 Z477 78),(R (R Z7593 u28 28) u108 108),(R u78 Z477 78),(R u78 Z477 78)⟩,(R u65 Z1700 65),(R (R Z3094 u28 28) u64 64),Z4842⟩,⟨(R u7 Z713 7),(R u7 Z1990 7),Z3439,(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6858 u98 98),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1165 71),Z2320,Z3859⟩,⟨⟨(R u7 Z317 7),Z7119,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1499 u125 125),Z2632,Z4375⟩,⟨⟨Z546,(R Z7697 u98 98),Z546,Z546⟩,(R u107 Z1805 107),(R Z3233 u64 64),(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨Z777,Z2030,Z3524,(R (R Z5706 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z6892,Z88,Z88⟩,(R Z1232 u120 120),(R u62 Z2365 62),Z3881⟩,⟨⟨Z334,Z7258,Z334,Z334⟩,Z1583,(R u62 Z2792 62),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z7749 u28 28),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,(R u116 Z1863 116),Z3318,(R (R Z5304 u56 56) u120 120)⟩,⟨(R u114 (R u82 Z909 82) 114),(R Z2081 u120 120),Z3609,Z5822⟩⟩,⟨⟨⟨Z185,Z6929,Z185,Z185⟩,(R u91 Z1369 91),(R Z2426 u43 43),(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R u1 Z392 1),(R Z7384 u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2941 57),(R (R Z4698 u56 56) u120 120)⟩,⟨Z651,Z1931,Z3382,(R (R (R Z5415 u56 56) u90 90) u120 120)⟩,⟨(R Z1049 u53 53),Z2157,Z3665,(R Z6733 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6829 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1135 7),Z2256,Z3758⟩,⟨⟨(R u78 Z288 78),Z7026,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1470 u30 30),(R Z2475 u64 64),(R Z4259 u90 90)⟩,⟨⟨(R Z490 u90 90),(R Z7614 u108 108),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1723,(R u62 (R u57 Z3125 57) 62),Z4861⟩,⟨(R u7 Z722 7),(R u7 Z1996 7),Z3470,Z5655⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6865 u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1172 71),Z2339,Z3863⟩,⟨⟨(R u71 Z321 71),(R Z7154 u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 Z1541 126),Z2658,(R (R Z4409 u56 56) u120 120)⟩,⟨⟨Z551,Z7713,Z551,Z551⟩,Z1820,Z3257,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨(R Z782 u14 14),(R Z2054 u56 56),Z3563,Z5731⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1242 57),(R u126 (R u78 Z2384 78) 126),Z3886⟩,⟨⟨(R u7 Z340 7),(R Z7274 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1588,(R (R Z2849 u53 53) u56 56),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z599,(R (R Z7799 u98 98) u108 108),Z599,Z599⟩,(R Z1895 u53 53),Z3328,(R Z5339 u90 90)⟩,⟨Z940,(R u121 (R u107 Z2112 107) 121),Z3615,Z5846⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z6939 u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u91 Z1375 91),(R u107 Z2432 107),(R Z4151 u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z7427 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1641,(R u57 Z2948 57),(R (R Z4723 u56 56) u120 120)⟩,⟨(R u78 Z686 78),Z1950,Z3388,Z5519⟩,⟨(R u117 Z1064 117),(R (R Z2185 u108 108) u122 122),Z3691,(R Z6744 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6835 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u7 Z1143 7),Z2260,Z3764⟩,⟨⟨Z296,(R Z7049 u108 108),Z296,Z296⟩,Z1484,Z2488,(R Z4283 u90 90)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z7627 u108 108),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,Z1788,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4886 u56 56) u120 120)⟩,⟨(R u71 Z745 71),(R u71 Z2012 71),Z3500,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6880 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,(R Z2346 u125 125),Z3873⟩,⟨⟨(R u71 Z326 71),(R Z7195 u80 80),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1555,(R u116 Z2700 116),Z4422⟩,⟨⟨Z559,(R Z7723 u108 108),Z559,Z559⟩,Z1827,(R (R Z3263 u123 123) u125 125),(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨(R u1 Z827 1),Z2061,Z3569,(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 (R u91 Z1276 91) 121),(R u126 Z2391 126),Z3983⟩,⟨⟨(R u7 Z344 7),(R Z7301 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1592 91),(R u117 Z2864 117),Z4582⟩,⟨⟨(R u78 Z626 78),(R Z7823 u108 108),(R u78 Z626 78),(R u78 Z626 78)⟩,(R u117 Z1909 117),Z3351,(R Z5362 u90 90)⟩,⟨(R u91 Z958 91),(R u121 (R u107 Z2121 107) 121),Z3620,(R (R Z5872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6966,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R u91 Z1390 91) u123 123),Z2437,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z431 65),(R (R Z7447 u28 28) u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1655 u80 80),(R u62 (R u57 Z2971 57) 62),(R Z4756 u84 84)⟩,⟨(R (R u78 Z700 78) u80 80),(R Z1974 u118 118),Z3422,(R (R Z5563 u56 56) u120 120)⟩,⟨Z1080,(R u107 Z2226 107),Z3710,(R Z6760 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6788 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u82 Z1103 82),(R (R (R u107 Z2238 107) u108 108) u123 123),Z3735⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6984 u98 98),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u91 Z1427 91),(R u107 Z2446 107),Z4203⟩,⟨⟨(R Z462 u14 14),(R Z7469 u80 80),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u1 Z1666 1),Z3071,(R (R Z4823 u56 56) u120 120)⟩,⟨Z705,(R u7 Z1984 7),Z3430,(R (R Z5595 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z6852 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1158 71),Z2316,Z3833⟩,⟨⟨(R u7 Z310 7),(R (R Z7078 u80 80) u108 108),(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1496 u125 125),(R (R Z2506 u80 80) u108 108),(R Z4311 u90 90)⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z7690 u28 28),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,(R u107 Z1796 107),Z3211,(R (R Z4902 u56 56) u120 120)⟩,⟨(R Z754 u80 80),(R u71 Z2021 71),Z3510,(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6889,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1229 u84 84),(R u62 Z2356 62),Z3878⟩,⟨⟨(R u71 Z331 71),(R Z7240 u98 98),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 Z1580 91),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4501 u56 56) u120 120)⟩,⟨⟨(R Z572 u28 28),(R (R Z7741 u28 28) u98 98),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u116 Z1850 116),(R u126 Z3303 126),(R (R Z5274 u56 56) u120 120)⟩,⟨(R u65 Z851 65),(R Z2077 u120 120),Z3595,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,Z6923,Z164,Z164⟩,(R (R Z1311 u28 28) u30 30),Z2404,Z4022⟩,⟨⟨(R u71 Z367 71),Z7338,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1606,(R u57 Z2938 57),Z4647⟩,⟨(R u78 Z635 78),Z1925,Z3359,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z2140,Z3649,Z6726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6811,(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1126 u118 118),Z2253,Z3754⟩,⟨⟨(R Z269 u14 14),Z7003,(R Z269 u14 14),(R Z269 u14 14)⟩,Z1447,Z2461,Z4223⟩,⟨⟨(R u78 Z479 78),(R Z7605 u98 98),(R u78 Z479 78),(R u78 Z479 78)⟩,(R u65 Z1703 65),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4846 u56 56) u120 120)⟩,⟨(R u7 Z714 7),(R u7 Z1992 7),Z3443,(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z6859 u98 98) u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1167 71),Z2332,Z3860⟩,⟨⟨(R u71 Z318 71),(R (R Z7133 u28 28) u108 108),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u126 Z1530 126),(R u116 Z2645 116),Z4379⟩,⟨⟨Z547,(R Z7705 u98 98),Z547,Z547⟩,Z1814,(R Z3234 u64 64),(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨Z778,Z2041,Z3528,(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6893 u98 98),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1233 u84 84) u120 120),(R u126 Z2377 126),Z3882⟩,⟨⟨(R u7 Z335 7),(R Z7265 u98 98),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 Z1584 91),Z2825,Z4506⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z7750 u28 28) u108 108),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,(R (R Z1866 u98 98) u108 108),Z3319,(R (R Z5310 u56 56) u120 120)⟩,⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R Z2082 u120 120),Z3610,(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6931,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u91 Z1370 91),(R u107 Z2428 107),(R (R Z4039 u56 56) u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z7416 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2943 57),(R (R Z4699 u56 56) u120 120)⟩,⟨(R u78 Z683 78),Z1936,Z3384,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨(R u117 Z1056 117),Z2159,Z3675,Z6737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6831 u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1137 7),Z2257,Z3759⟩,⟨⟨(R u78 Z290 78),(R Z7027 u108 108),(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1471 u30 30),(R Z2477 u64 64),(R Z4263 u90 90)⟩,⟨⟨Z493,Z7615,Z493,Z493⟩,(R Z1735 u50 50),(R u62 (R u57 Z3130 57) 62),(R (R Z4865 u56 56) u120 120)⟩,⟨(R u7 Z723 7),(R u7 Z1997 7),Z3471,(R (R Z5660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6869,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1174 71),(R Z2342 u125 125),Z3864⟩,⟨⟨(R u71 Z322 71),Z7158,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 (R u78 Z1542 78) 126),(R (R Z2665 u113 113) u123 123),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨Z553,(R Z7714 u108 108),Z553,Z553⟩,Z1822,(R (R Z3258 u123 123) u125 125),(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨Z783,(R Z2055 u56 56),Z3564,(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6897 u108 108),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1245 57),(R u126 Z2386 126),Z3895⟩,⟨⟨(R u7 Z341 7),Z7275,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1589,(R Z2850 u56 56),Z4562⟩,⟨⟨Z615,(R Z7800 u98 98),Z615,Z615⟩,(R u117 Z1900 117),Z3333,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨(R Z942 u27 27),(R u121 Z2115 121),Z3616,(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z6940 u80 80),(R Z192 u84 84),(R Z192 u84 84)⟩,(R u91 Z1379 91),(R u107 Z2433 107),(R Z4162 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z7437 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1643,(R u121 Z2963 121),(R (R Z4724 u56 56) u120 120)⟩,⟨(R u78 Z687 78),Z1954,Z3390,(R (R Z5529 u56 56) u120 120)⟩,⟨(R u117 Z1067 117),(R (R (R Z2186 u98 98) u108 108) u122 122),Z3696,(R Z6749 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6840 u28 28) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1145 7),Z2261,Z3821⟩,⟨⟨(R u7 Z302 7),Z7056,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1485,(R (R Z2502 u80 80) u108 108),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z7646 u28 28),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R Z1789 u43 43),(R u126 Z3202 126),Z4887⟩,⟨(R u71 Z746 71),(R u71 Z2013 71),Z3501,Z5670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6884,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,(R Z2347 u125 125),Z3874⟩,⟨⟨(R u71 Z327 71),(R Z7197 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1557,(R u116 (R u114 Z2706 114) 116),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨Z561,(R Z7727 u108 108),Z561,Z561⟩,Z1829,(R u126 Z3291 126),(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2067,Z3570,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,Z6911,Z160,Z160⟩,(R u121 (R u91 Z1277 91) 121),(R u126 (R u78 Z2393 78) 126),Z4002⟩,⟨⟨(R u71 Z361 71),Z7320,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1595,(R u117 Z2865 117),Z4587⟩,⟨⟨(R u78 Z628 78),(R Z7827 u108 108),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u117 Z1911 117),Z3352,(R (R (R Z5370 u56 56) u90 90) u120 120)⟩,⟨(R u91 Z961 91),(R u121 (R u107 Z2123 107) 121),Z3635,Z6713⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6972 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R u91 Z1391 91) u123 123),(R u107 Z2438 107),(R Z4182 u84 84)⟩,⟨⟨Z436,(R (R (R Z7449 u28 28) u80 80) u108 108),Z436,Z436⟩,(R Z1656 u80 80),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨(R (R u78 Z701 78) u80 80),(R (R Z1975 u98 98) u118 118),Z3424,(R (R Z5569 u56 56) u120 120)⟩,⟨(R (R Z1097 u18 18) u30 30),(R u107 Z2228 107),Z3712,Z6767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6789 u80 80) u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1105,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3737⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6986,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u91 Z1430 91),Z2451,Z4207⟩,⟨⟨(R u78 Z467 78),(R (R Z7470 u80 80) u108 108),(R u78 Z467 78),(R u78 Z467 78)⟩,(R u1 Z1672 1),(R (R Z3092 u52 52) u64 64),(R (R Z4835 u56 56) u120 120)⟩,⟨(R u7 Z707 7),(R u7 Z1986 7),Z3433,(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6856 u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1161 71),Z2318,Z3854⟩,⟨⟨(R u7 Z315 7),(R Z7108 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1497 u125 125),(R u57 Z2522 57),Z4371⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z7691 u28 28),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u107 Z1799 107),Z3231,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨Z764,(R u71 Z2022 71),Z3512,Z5701⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6890,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R (R Z1230 u84 84) u120 120),(R u62 Z2360 62),Z3879⟩,⟨⟨(R u71 Z332 71),(R Z7244 u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1581,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z4502 u56 56) u120 120)⟩,⟨⟨Z580,(R (R Z7743 u28 28) u98 98),Z580,Z580⟩,Z1851,(R u126 Z3306 126),(R (R Z5289 u56 56) u120 120)⟩,⟨(R u65 Z854 65),(R Z2079 u120 120),Z3596,(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨Z166,Z6925,Z166,Z166⟩,(R (R (R Z1314 u18 18) u28 28) u30 30),Z2405,Z4023⟩,⟨⟨(R u71 Z370 71),(R Z7345 u98 98),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1614,(R u57 Z2939 57),(R (R Z4662 u56 56) u120 120)⟩,⟨Z641,Z1928,Z3373,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩,⟨Z1023,Z2147,Z3651,(R Z6727 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6814 u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1129,Z2254,Z3756⟩,⟨⟨(R u78 Z284 78),(R Z7005 u108 108),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1461,Z2463,Z4227⟩,⟨⟨Z481,(R (R Z7608 u98 98) u108 108),Z481,Z481⟩,(R (R Z1706 u98 98) u113 113),(R u116 Z3115 116),Z4847⟩,⟨(R u7 Z716 7),(R u7 Z1993 7),Z3446,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6862 u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1169 71),Z2334,Z3861⟩,⟨⟨(R u71 Z319 71),(R Z7145 u98 98),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u126 Z1535 126),(R u116 Z2646 116),Z4383⟩,⟨⟨Z548,(R Z7707 u98 98),Z548,Z548⟩,Z1818,(R Z3235 u64 64),(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨(R Z779 u14 14),Z2052,Z3531,Z5715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6894,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1234 u84 84) u120 120),(R u126 Z2380 126),Z3883⟩,⟨⟨(R u7 Z336 7),(R (R Z7268 u98 98) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u91 Z1585 91),Z2842,Z4510⟩,⟨⟨(R Z596 u108 108),(R (R Z7759 u28 28) u108 108),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1871,Z3322,(R (R Z5311 u56 56) u120 120)⟩,⟨Z924,Z2083,Z3611,(R (R Z5836 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,(R Z6934 u80 80),Z189,Z189⟩,(R u91 Z1372 91),Z2430,Z4046⟩,⟨⟨(R u65 Z418 65),(R (R Z7419 u80 80) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1633,(R u57 Z2944 57),Z4708⟩,⟨(R u78 Z684 78),Z1937,Z3385,(R Z5417 u90 90)⟩,⟨(R u117 Z1058 117),Z2161,Z3689,(R Z6740 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6832,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1139 7),Z2258,Z3762⟩,⟨⟨(R u78 Z291 78),(R Z7038 u80 80),(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1472 u30 30),(R Z2480 u64 64),(R Z4271 u90 90)⟩,⟨⟨(R Z514 u27 27),(R Z7619 u108 108),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1765,(R u62 (R u57 Z3131 57) 62),Z4866⟩,⟨(R u7 Z725 7),(R u71 Z2007 71),Z3472,Z5662⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6870 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1175 71),(R Z2344 u125 125),Z3866⟩,⟨⟨(R u71 Z324 71),Z7176,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u126 (R u78 Z1546 78) 126),(R u116 (R u114 Z2694 114) 116),Z4414⟩,⟨⟨Z555,Z7715,Z555,Z555⟩,Z1823,(R (R Z3259 u123 123) u125 125),(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨(R u1 Z823 1),Z2057,Z3566,Z5736⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1253 57),(R u126 Z2388 126),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z342 7),(R Z7283 u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 Z1590 91),(R u117 Z2862 117),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨Z618,(R (R Z7808 u98 98) u108 108),Z618,Z618⟩,(R u117 Z1903 117),Z3337,(R Z5350 u90 90)⟩,⟨(R Z943 u27 27),(R u121 Z2117 121),Z3618,(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z6942 u80 80) u108 108),Z194,Z194⟩,(R u91 Z1381 91),(R u107 Z2434 107),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z427 65),(R (R Z7440 u80 80) u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1650,(R (R (R (R u121 (R Z2964 u113 113) 121) u122 122) u123 123) u125 125),(R (R Z4726 u56 56) u120 120)⟩,⟨(R u78 Z695 78),(R (R Z1971 u98 98) u118 118),Z3413,(R (R Z5539 u56 56) u120 120)⟩,⟨Z1070,(R (R Z2187 u98 98) u122 122),Z3707,(R Z6756 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6841 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1146 7),Z2262,Z3823⟩,⟨⟨(R u7 Z306 7),Z7057,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1487,(R (R Z2503 u80 80) u108 108),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨(R u91 Z522 91),(R Z7647 u28 28),(R u91 Z522 91),(R u91 Z522 91)⟩,(R Z1790 u43 43),(R u126 Z3203 126),(R (R Z4895 u56 56) u120 120)⟩,⟨(R u71 Z748 71),(R u71 Z2016 71),Z3503,(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6885,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1207 u56 56),Z2348,Z3875⟩,⟨⟨(R u71 Z328 71),(R (R Z7198 u80 80) u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1574 u27 27),(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4469⟩,⟨⟨Z564,(R Z7729 u108 108),Z564,Z564⟩,Z1831,(R u126 Z3293 126),(R (R Z5232 u56 56) u120 120)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2069,Z3589,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,Z6919,Z161,Z161⟩,(R u121 Z1279 121),(R u126 (R u78 Z2394 78) 126),Z4006⟩,⟨⟨(R u71 Z363 71),Z7332,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1597 91),(R u117 Z2866 117),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R u78 Z629 78),(R Z7843 u108 108),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u117 Z1914 117),Z3353,(R Z5371 u90 90)⟩,⟨(R Z966 u84 84),(R u121 (R u107 Z2125 107) 121),Z3642,Z6719⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6976,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R u91 Z1392 91) u123 123),(R u107 Z2439 107),(R Z4186 u84 84)⟩,⟨⟨Z440,(R Z7454 u80 80),Z440,Z440⟩,(R Z1657 u80 80),(R u57 Z3019 57),Z4771⟩,⟨(R (R u78 Z702 78) u80 80),(R (R Z1976 u98 98) u118 118),Z3425,(R (R Z5584 u56 56) u120 120)⟩,⟨(R (R Z1098 u18 18) u30 30),(R u107 Z2230 107),Z3713,Z6773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6807,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u82 Z1108 82),(R (R (R u107 Z2240 107) u108 108) u123 123),Z3739⟩,⟨⟨Z247,Z6987,Z247,Z247⟩,Z1439,Z2454,Z4211⟩,⟨⟨Z470,(R (R Z7479 u80 80) u108 108),Z470,Z470⟩,(R u65 Z1698 65),(R (R (R Z3093 u28 28) u52 52) u64 64),Z4839⟩,⟨(R u7 Z710 7),(R u7 Z1987 7),Z3437,(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6857 u98 98),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1163 71),Z2319,Z3858⟩,⟨⟨(R u7 Z316 7),(R Z7118 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1498 u125 125),Z2613,Z4374⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z7693 u28 28) u108 108),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R u107 Z1802 107),(R Z3232 u64 64),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨Z775,(R u71 Z2023 71),Z3519,(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z6891 u28 28),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R (R Z1231 u84 84) u120 120),(R u62 Z2362 62),Z3880⟩,⟨⟨(R u71 Z333 71),(R Z7250 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1582,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z4503 u56 56) u120 120)⟩,⟨⟨Z586,(R (R (R Z7744 u28 28) u98 98) u108 108),Z586,Z586⟩,(R u116 Z1854 116),(R Z3315 u120 120),(R (R Z5295 u56 56) u120 120)⟩,⟨(R u114 (R u82 Z897 82) 114),(R Z2080 u120 120),Z3606,(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,Z6926,Z182,Z182⟩,(R u91 Z1368 91),(R Z2423 u43 43),Z4030⟩,⟨⟨(R u1 Z389 1),(R Z7349 u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2940 57),(R (R Z4663 u56 56) u120 120)⟩,⟨Z644,Z1930,Z3375,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨(R Z1046 u53 53),Z2151,Z3663,Z6731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6825 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1132 7),Z2255,Z3757⟩,⟨⟨(R u78 Z287 78),Z7024,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1469 u30 30),Z2472,Z4251⟩,⟨⟨(R u78 Z484 78),Z7613,(R u78 Z484 78),(R u78 Z484 78)⟩,Z1714,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R Z4856 u56 56) u120 120)⟩,⟨(R u7 Z719 7),(R u7 Z1995 7),Z3469,(R (R Z5651 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6864,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1171 71),Z2336,Z3862⟩,⟨⟨(R u71 Z320 71),(R (R Z7148 u98 98) u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u126 (R u78 Z1536 78) 126),(R u116 Z2649 116),Z4391⟩,⟨⟨Z550,(R (R Z7708 u98 98) u108 108),Z550,Z550⟩,Z1819,Z3245,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨(R Z780 u14 14),(R Z2053 u56 56),Z3550,(R (R Z5729 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1235,(R u126 Z2382 126),Z3885⟩,⟨⟨(R u7 Z339 7),Z7273,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u91 Z1586 91),(R (R Z2848 u53 53) u56 56),Z4523⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z7798 u98 98),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,(R Z1894 u53 53),Z3326,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩,⟨(R Z938 u27 27),(R u57 Z2089 57),Z3613,(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6935 u80 80),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u91 Z1373 91),Z2431,(R Z4138 u84 84)⟩,⟨⟨(R u65 Z421 65),(R (R Z7424 u28 28) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1637,(R u57 Z2947 57),(R (R Z4722 u56 56) u120 120)⟩,⟨(R u78 Z685 78),Z1946,Z3386,(R (R Z5518 u56 56) u120 120)⟩,⟨(R u117 Z1062 117),(R (R (R Z2183 u98 98) u108 108) u122 122),Z3690,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6834,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1141 7),Z2259,Z3763⟩,⟨⟨(R u78 Z293 78),Z7042,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1476,Z2482,(R Z4275 u90 90)⟩,⟨⟨(R Z515 u43 43),(R Z7623 u108 108),(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1787 u43 43),(R u62 Z3191 62),(R (R Z4880 u56 56) u120 120)⟩,⟨(R u71 Z742 71),(R u71 Z2010 71),Z3498,Z5665⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6874 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R Z2345 u125 125),Z3868⟩,⟨⟨(R u71 Z325 71),Z7181,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1553,(R u116 (R u114 Z2695 114) 116),Z4419⟩,⟨⟨Z557,(R Z7719 u108 108),Z557,Z557⟩,Z1825,(R (R Z3260 u123 123) u125 125),(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨(R u1 Z825 1),Z2058,Z3568,Z5737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 (R u91 Z1274 91) 121),(R u126 (R u78 Z2390 78) 126),(R Z3978 u84 84)⟩,⟨⟨(R u7 Z343 7),(R Z7295 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1591 91),(R u117 Z2863 117),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R Z620 u14 14),(R (R Z7812 u98 98) u108 108),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u117 Z1905 117),Z3341,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨(R u91 Z954 91),(R u121 Z2119 121),Z3619,(R (R Z5867 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6965,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R u91 Z1389 91) u123 123),Z2435,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z7446 u28 28) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1653 u80 80),(R u62 (R u57 Z2966 57) 62),(R (R Z4727 u56 56) u120 120)⟩,⟨(R (R u78 Z699 78) u80 80),(R (R Z1973 u98 98) u118 118),Z3415,(R (R Z5548 u56 56) u120 120)⟩,⟨Z1076,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3708,Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6843 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1148 7),Z2295,Z3824⟩,⟨⟨(R u7 Z308 7),Z7062,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1490,(R Z2504 u80 80),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R u91 Z525 91),(R Z7649 u28 28),(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z1791 u43 43),(R u126 Z3209 126),Z4897⟩,⟨(R u71 Z749 71),(R u71 Z2018 71),Z3505,(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6886 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1210,(R u62 Z2351 62),Z3876⟩,⟨⟨(R u71 Z329 71),Z7220,(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1578 u27 27),(R u117 Z2761 117),Z4474⟩,⟨⟨(R Z569 u28 28),(R Z7735 u28 28),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1833,(R u126 Z3294 126),(R (R Z5255 u56 56) u120 120)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2071,Z3591,Z5772⟩⟩,⟨⟨⟨Z162,Z6920,Z162,Z162⟩,(R u121 Z1280 121),Z2401,Z4010⟩,⟨⟨(R u71 Z364 71),(R Z7333 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z1598 91),Z2869,(R (R Z4640 u56 56) u120 120)⟩,⟨(R u78 Z631 78),Z1919,Z3355,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨Z976,(R u121 Z2126 121),Z3645,(R Z6723 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6978 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R u91 Z1393 91) u123 123),(R u107 Z2440 107),(R Z4191 u90 90)⟩,⟨⟨Z456,(R (R Z7461 u80 80) u98 98),Z456,Z456⟩,Z1659,(R u57 Z3020 57),(R (R Z4781 u56 56) u120 120)⟩,⟨(R u78 Z703 78),Z1977,Z3427,(R (R Z5585 u56 56) u120 120)⟩,⟨(R Z1100 u30 30),(R u107 Z2233 107),Z3715,(R (R Z6785 u80 80) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19102 ok19102)
