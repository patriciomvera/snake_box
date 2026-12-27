import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s35817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 116553870114856) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8412670172889455689804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778560549) (lf 891789699013197836) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209030) (lf 1035911484024225803) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120685952419553286) (lf 918828887084269612) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333810761) (lf 1103463281693196296) (lf 57730333810761) (lf 57730333810761)) (node (lf 1144045712428351662) (lf 8781397866791225835556) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473609) (lf 954875280517398604) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1008916274136809524) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 134700912476192) (lf 1745107) (lf 1745107)) (node (lf 140204310388927) (lf 130854232637528) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48930482233367) (lf 1035911484024455192) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259547) (lf 1116992771199942710) (lf 12819259547) (lf 12819259547)) (node (lf 14832853205) (lf 720650714149552136) (lf 14832853205) (lf 14832853205)) (lf 3244321))) (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 900825483422728232) (lf 10805780625) (lf 10805780625)) (node (lf 125908377182403) (lf 1144026463994724428) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 891794095985967124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 126453166161960) (lf 1269899) (lf 1269899)) (node (lf 57727649128485) (lf 9371810775139363586092) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 1103463281961631756) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 792724800862027814) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 1008926172358901850) (lf 3422773267) (lf 3422773267)) (node (lf 11879686289) (lf 1026940568519524404) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 134702523793446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 8191264204709729747014) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349897) (lf 9371810764144247308312) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575607) (lf 8412697187890150195264) (lf 12953575607) (lf 12953575607)) (node (lf 15101321435) (lf 792708308187611144) (lf 15101321435) (lf 15101321435)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 954875276826345512) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1117009263874359380) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 909809595080851478) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758734477) (lf 126450682724363) (lf 13758734477) (lf 13758734477)) (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1103466581033435156) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 101166478983210) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981044251920580612) (lf 125351439925259) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578662) (lf 7527172402059630149686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122059885166742) (lf 134703731900490) (lf 122059885166742) (lf 122059885166742)) (lf 3178765)) (node (node (lf 1794203) (lf 8412670144302153367576) (lf 1794203) (lf 1794203)) (node (lf 9371810785588483047582) (lf 9372062987713613070400) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690018337) (lf 999873891047030792) (lf 53332690018337) (lf 53332690018337)) (lf 3277119))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 1035951066443415592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 9371972933313251541088) (lf 44535120453701) (lf 44535120453701)) (node (lf 876589) (lf 792721502327144480) (lf 876589) (lf 876589))) (node (node (lf 1302667) (lf 1035933476740448320) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 9371954890327439704108) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 134702523662358) (lf 7449862223) (lf 7449862223)) (node (lf 206716307046488) (lf 104465953390654) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 87421443301523) (lf 1026904284635398168) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 954863183674900534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601361141784) (lf 134703731114058) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326229)) (node (node (lf 2214846487) (lf 1116976278525526040) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231053472) (lf 8412697192288196706376) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181475939) (lf 8191020978444014092300) (lf 7181475939) (lf 7181475939)) (lf 3260743)))) (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 7113965608) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 8412697194487219961932) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370084) (lf 828744804740546580) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 110511187435657) (lf 94567328481320) (lf 110511187435657) (lf 110511187435657)) (node (lf 819750800901554310) (lf 94565113954348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 1103472077786349576) (lf 110514274869385) (lf 110514274869385)) (node (lf 1949872) (lf 101166076330020) (lf 1949872) (lf 1949872))) (node (node (lf 5436219409) (lf 112159515033676) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 1117002666804314164) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794259) (lf 1103473179177041956) (lf 1794259) (lf 1794259)) (node (lf 1153061708849987774) (lf 8191246185913173721150) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 48929945329673) (lf 7527091320773662916632) (lf 48929945329673) (lf 48929945329673)) (node (lf 12752142490) (lf 8265042170506912530496) (lf 12752142490) (lf 12752142490)) (node (lf 15101305037) (lf 738665111048454152) (lf 15101305037) (lf 15101305037)) (lf 3195173))) (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 1035933474257109032) (lf 15100813457) (lf 15100813457)) (node (lf 125908377215173) (lf 8412724220483030745172) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 909808495569223700) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887652990688889487364) (lf 139646432772107) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 900814490588217388) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 1103473177566429196) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 123152416636980) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 1103503965637296166) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 108858631192646) (lf 3252619) (lf 3252619))) (node (node (lf 828746454143238280) (lf 8412616101106624823320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691372719) (lf 9371927879724791709760) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 101164197281800) (lf 15101321423) (lf 15101321423)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 1117004865827602472) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 1008926170412744794) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738601) (lf 720660609754202138) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647185) (lf 7113965579) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1103475377126588436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040055) (lf 93465468338218) (lf 2040055) (lf 2040055))) (node (node (lf 10268876933) (lf 126450951569419) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 8412616117599299239990) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568218308758) (lf 16443179112) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293453)) (node (node (lf 10403094669) (lf 8412697165899917639704) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028256) (lf 8412634141893413404744) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457315872) (lf 5903624713299868942348) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408193))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 125355869642914) (lf 125351439925288) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852103) (lf 1144037459111002208) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 101165808025632) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1008916274136809479) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 9371972904725949218860) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1103469879971020826) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437688) (lf 107764488273988) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10671562903) (lf 1143997876691861528) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651826838) (lf 981884781439172662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 134705073340504) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277079)) (node (node (lf 4228112411) (lf 864785690750451752) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9150593976835685220424) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 10625612834976808763408) (lf 918834384642424872) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926090784102505085681668) (lf 8486511192379956658252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273482311) (lf 720657311219318804) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 900803497552822404) (lf 112159514787880) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8486322024707295297670) (lf 7822239236948668891180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490503816) (lf 134702523547656) (lf 13490503816) (lf 13490503816)) (node (lf 974899) (lf 90166933454884) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 1026937269984591883) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1026932871938015284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1103489671851704356) (lf 14698569875) (lf 14698569875)) (node (lf 2105599) (lf 104460584681534) (lf 2105599) (lf 2105599))) (node (node (lf 84122774184073) (lf 7379562404179991855128) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 918839884214009920) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 6494001586253917896712) (lf 1810637) (lf 1810637)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 123708011454617) (lf 954873077803057192) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747289221) (lf 9371954912317672259668) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 720658410730946582) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887797121270128132100) (lf 1035922481624170540) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 10994736874783047434250) (lf 8043699245025388494892) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388921925) (lf 1103490769752735756) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 101166210678822) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 123154362876000) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 1117018059967332404) (lf 1466531) (lf 1466531)) (node (lf 14967005383) (lf 1103489672254357546) (lf 14967005383) (lf 14967005383)) (node (lf 3514795) (lf 111057654382666) (lf 3514795) (lf 3514795))) (node (node (lf 1270031589404983306) (lf 9371846792941266337816) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200686117023) (lf 8486529200181396406336) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 891787498379329544) (lf 14967070927) (lf 14967070927)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 116555346772008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 9371972930014716657754) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196222757233557544) (lf 891797395594592282) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 647199) (lf 1008906381149601846) (lf 647199) (lf 647199)) (node (lf 96768634470564) (lf 8486484153190006341676) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465223) (lf 1103490770289606676) (lf 5436465223) (lf 5436465223)) (node (lf 17114783927) (lf 101166881636400) (lf 17114783927) (lf 17114783927))) (node (node (lf 954846693886673028) (lf 1144040757645852683) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505339063) (lf 9371846809433940754486) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 134703328395332) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 14832279693) (lf 1008889886529028120) (lf 14832279693) (lf 14832279693)) (node (lf 106115691389089) (lf 9371864833728054919240) (lf 106115691389089) (lf 106115691389089)) (node (lf 140752589668572) (lf 6493920523659648335884) (lf 140752589668572) (lf 140752589668572)) (lf 3178821))) (node (node (node (lf 1368199) (lf 126452897726475) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1117019159478976552) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1117018059967381604) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538449985582) (lf 87967910199328) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695919) (lf 1026930675532202056) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1116987273641803820) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 134702523695130) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007261) (lf 1071965575314260038) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 774702705905336344) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297241) (lf 8486511180285328752694) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066955) (lf 5460866824533992112136) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 6375858207) (lf 1026915279751708712) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 9150611991234194735176) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 828755799320117260) (lf 15504007331) (lf 15504007331)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 1026920777309929512) (lf 10805829785) (lf 10805829785)) (node (lf 117111478853827) (lf 9150611993433217990732) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 792714905257377812) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 123154362794024) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 7527136367765052981292) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 134699301863432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 999889284209819684) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 116555346771979) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1035944469373550644) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 134701180977188) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 999906875724726340) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462601) (lf 8412580072309605793816) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956063) (lf 8412670166292385923136) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 747672311913824264) (lf 69825498701855) (lf 69825498701855)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1035937872303685672) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 9371972926716181774420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 101165136805910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 112711552868493) (lf 112711552868493)) (node (lf 783720904639398026) (lf 918828889097732140) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1103503963892465676) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 91266445082662) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122323) (lf 1035953265466703883) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856916) (lf 136347495776308) (lf 169328347856916) (lf 169328347856916)) (node (lf 14966907031) (lf 134701986414640) (lf 14966907031) (lf 14966907031)) (node (lf 3227913) (lf 130849266532440) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 8486421091800106762264) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 9150620994035402981440) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 74773770665992) (lf 17114587295) (lf 17114587295)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 1035947767908483112) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503777987) (lf 9372063002007264231514) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 828753601639006240) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 900825487650652224) (lf 1187975) (lf 1187975)) (node (lf 96768634421388) (lf 8412724198492798189612) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989323) (lf 1103469879702585366) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 909823888732012592) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 83566373699608) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 100617327796375) (lf 918834386655871030) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 1103512763743715396) (lf 53332287234073) (lf 53332287234073)) (lf 3178773)) (node (node (lf 120956615032972) (lf 1026904285038542872) (lf 120956615032972) (lf 120956615032972)) (node (lf 141300197744801) (lf 954873079279550536) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589668512) (lf 7305577262904345001996) (lf 140752589668512) (lf 140752589668512)) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 900803497418096664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 1144050653250650152) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 1144040757645885542) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 828753601907441700) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 109960223342664) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 100062672109620) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 1103475377931894816) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563640414) (lf 12348751952) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619768341) (lf 954846689523826712) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475160) (lf 9150611981338590085174) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867162) (lf 828744803935240200) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293467)) (node (node (lf 14966595743) (lf 1144008871808172072) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 9371981927318366765128) (lf 14161600707) (lf 14161600707)) (node (lf 6778806309) (lf 909828289194442764) (lf 6778806309) (lf 6778806309)) (lf 3342673))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 123151745187880) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 954875278302806092) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 909804097522712588) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 84122371432581) (lf 83571944275992) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120685952352403462) (lf 954857684640104492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1103464381204840456) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248936113) (lf 828759099465662500) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957257) (lf 1008918475777507404) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1026930672914726964) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 134700912541728) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 122058139566174) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 48929945346057) (lf 83569997676568) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819194011) (lf 1144014369366818870) (lf 12819194011) (lf 12819194011)) (node (lf 14832853197) (lf 6125057697579801018376) (lf 14832853197) (lf 14832853197)) (lf 3277089))) (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 981890277923356712) (lf 12953329817) (lf 12953329817)) (node (lf 117111747322053) (lf 9372062994310682837068) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 891794097059708948) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 9329000488) (lf 1400971) (lf 1400971)) (node (lf 57727112224777) (lf 7822320301741961707564) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439491) (lf 1103464381473275916) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1035947767908483083) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 119853881704500) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257522401300) (lf 1103489671985922086) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 909835983359918150) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 7527172385566955733016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575599) (lf 8486484164185122619456) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 855785093397463048) (lf 123710025195727) (lf 123710025195727)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 1026932871938015272) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1144030862041235540) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 82470352060438) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046280383705464964) (lf 126453166161972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 8412670155297269645356) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960038027460) (lf 1103469879568367636) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986798647) (lf 101166479114282) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 125353654567012) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578646) (lf 7822320307239519846454) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104726) (lf 16443179088) (lf 135254830104726) (lf 135254830104726)) (lf 3195149)) (node (node (lf 10805797013) (lf 954846691000483864) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 7822338331533634011208) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 1071931485487693832) (lf 53332689952801) (lf 53332689952801)) (lf 3309887))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 123152416636968) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1035951066711900256) (lf 48933166964805) (lf 48933166964805)) (node (lf 827469) (lf 909828290536620064) (lf 827469) (lf 827469))) (node (node (lf 1433739) (lf 918844284206678088) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 8486529189186280128556) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1103486372377247766) (lf 13893198023) (lf 13893198023)) (node (lf 140754200477940) (lf 104465953521726) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 100615582834835) (lf 1035911484024356888) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 16442392656) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 4228128799) (lf 1143997876692402200) (lf 4228128799) (lf 4228128799)) (node (lf 1153027619828400288) (lf 8412724213885960978504) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6778806339) (lf 666609717644263436) (lf 6778806339) (lf 6778806339)) (lf 3293511)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 136347495333928) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042054213) (lf 981896876067078220) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 675621314945531924) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 684626317392527492) (lf 100059182333963) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 1116987273641361452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490503876) (lf 1103473177297993736) (lf 13490503876) (lf 13490503876)) (node (lf 17181819056) (lf 101166076461092) (lf 17181819056) (lf 17181819056))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 1144024264971190324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 1103475378200330276) (lf 1728707) (lf 1728707)) (node (lf 1153061708313116862) (lf 891817186803892286) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 48930482233353) (lf 8412535036313332006936) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752076954) (lf 8412616123096857378880) (lf 12752076954) (lf 12752076954)) (node (lf 1843421) (lf 8191093033839028895752) (lf 1843421) (lf 1843421)) (lf 3162407))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 105560230330408) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 8486511196778003169364) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 81370840432660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797105876965343236) (lf 1008900883591462956) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 58826892337187) (lf 9150485875051465343020) (lf 58826892337187) (lf 58826892337187)) (node (lf 981896882577490058) (lf 134702523580428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 101166210482214) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1026943869671735392) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 1117015860944044084) (lf 1499315) (lf 1499315)) (node (lf 1098995421161226388) (lf 134701315325990) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 999907975907491910) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635278472) (lf 8486403077401597247512) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115691372703) (lf 8412724209487914467392) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114603743) (lf 101164197412872) (lf 17114603743) (lf 17114603743)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3539315) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 1008922871206674472) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 8486529214475047567450) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731139051561) (lf 828753601236353050) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385035) (lf 9329000500) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 9371900847131911159852) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960037978252) (lf 134702523645972) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130743) (lf 93465468403754) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441557) (lf 1117019160485757030) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957911) (lf 8486403093894271664182) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 134702925807678) (lf 53332287332425) (lf 53332287332425)) (lf 3326221)) (node (node (lf 14832328845) (lf 9150566928849641881624) (lf 14832328845) (lf 14832328845)) (node (lf 1441187619047604256) (lf 8486421118188385828936) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 6051198665889813790732) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440961))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 125355399856260) (lf 1117018059967332392) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874311) (lf 9372063005305799114848) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324327) (lf 855771897110446112) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1035922479409578028) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1103472078994309146) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 107764488405060) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12282175639) (lf 774702702281457688) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 9150566945342316298294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 16442523736) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 6375596059) (lf 900814488306286632) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 9371954905720602493000) (lf 6644342851) (lf 6644342851)) (node (lf 15369789635) (lf 720652912099065868) (lf 15369789635) (lf 15369789635)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 10625756950164884619280) (lf 954863182198259752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681079912863791333380) (lf 1008918473831350348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 738671708655091732) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900803498022609030) (lf 116557292929064) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663461) (lf 8043600165833586163756) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490487432) (lf 1103486371437723656) (lf 13490487432) (lf 13490487432)) (node (lf 811091) (lf 999889283538681892) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 1026937272601968724) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681310224) (lf 112157300195380) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 1103490771363348516) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 8781650082664010203198) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715094462613) (lf 7822284261949826400280) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356211759) (lf 9150503900445091135552) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 981894675969933352) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 828753600967917590) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112709673787525) (lf 94565113888775) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745468587) (lf 8265060173910305767468) (lf 11745468587) (lf 11745468587)) (node (lf 5436448843) (lf 1103492968776024076) (lf 5436448843) (lf 5436448843)) (node (lf 2007269) (lf 1071957877524906022) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 123154631311456) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 1144039658134208564) (lf 1466515) (lf 1466515)) (node (lf 14967005335) (lf 134701583630378) (lf 14967005335) (lf 14967005335)) (node (lf 3547567) (lf 111057654448202) (lf 3547567) (lf 3547567))) (node (node (lf 1270064574753816586) (lf 7822338305145354944536) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819292335) (lf 1026926275271098432) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 891787498916200456) (lf 17114587355) (lf 17114587355)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1117009263874179112) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 9371981937213971415130) (lf 13893181639) (lf 13893181639)) (node (lf 7449960523) (lf 84669375381530) (lf 7449960523) (lf 7449960523))) (node (node (lf 647215) (lf 1035927979182309430) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 981879283881033772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 134700107169812) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 999900284157935664) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 136348502524010) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7822338321638029361206) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 134703328460868) (lf 48933972287513) (lf 48933972287513)) (lf 3260687)) (node (node (lf 87971266199692) (lf 9150593950447406153752) (lf 87971266199692) (lf 87971266199692)) (node (lf 141300197744825) (lf 8265096218100487585864) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709958095008) (lf 828743704692031500) (lf 123709958095008) (lf 123709958095008)) (lf 3195205))) (node (node (node (lf 1630343) (lf 83571943735320) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 1144040757645852712) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1144039658134257764) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538181550126) (lf 87967910264864) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7600842271574581133446) (lf 1035937874518523976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 1144008871808679980) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1103486372645683226) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181868252) (lf 111063023091786) (lf 17181868252) (lf 17181868252))) (node (node (lf 12282224791) (lf 9150359763266782461976) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184537) (lf 1008906379203444790) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 828739306377019400) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 10805829787) (lf 1035922479140667432) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 9371972920119112007752) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 855785093665898508) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 100062672109608) (lf 12953329823) (lf 12953329823)) (node (lf 125907571876035) (lf 9371972922318135263308) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 101165002588180) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 125351036780555) (lf 352267) (lf 352267)) (node (lf 57727649128487) (lf 8043645201829859950636) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 134699301928968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 1071946878650482724) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 116557561544788) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 116555346772020) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257522516036) (lf 1103503965503078436) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17249018049) (lf 107759119564868) (lf 17249018049) (lf 17249018049))) (node (node (lf 88520954912905) (lf 8486367048604578218008) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672815) (lf 954868681233039424) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913153249393756454942) (lf 8781397851398063046664) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (node (lf 6644080675) (lf 109958276907048) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 1035944469642133588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 101165136936982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11610988677) (lf 1144008872681259052) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 134699570495500) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 91266445148198) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029701) (lf 1035953267949748324) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347742228) (lf 139646433312820) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577716375) (lf 134702926594110) (lf 16577716375) (lf 16577716375)) (lf 3260681)) (node (node (lf 14698143899) (lf 918817893981454360) (lf 14698143899) (lf 14698143899)) (node (lf 17114325151) (lf 9371981922920320254016) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 999873890375893000) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 119853881704488) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 8486529217773582450784) (lf 15503843527) (lf 15503843527)) (node (lf 13355938164155175485482) (lf 747685504442744864) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302673) (lf 1008911876090232839) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1103472078725873686) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484952) (lf 96764003221552) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256632912558071889926) (lf 900803493189976088) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 9150503894947532996662) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 134703462613062) (lf 66526963769369) (lf 66526963769369)) (lf 3195157)) (node (node (lf 120957017686156) (lf 9150611964845915668504) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115288670369) (lf 9150539933640156676168) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589652128) (lf 7453151215494289850380) (lf 140752589652128) (lf 140752589652128)) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 900803497686532120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 819749693805723692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 9372063008604333998182) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718415) (lf 747687703466000420) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 1026926274868150324) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632368042000) (lf 134702523744288) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1720444884563640382) (lf 12348883024) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13745439023113) (lf 981868287690702872) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 9371972910223507357750) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 990912328639266970) (lf 6051252706886319079432) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326235)) (node (node (lf 10671579287) (lf 100059182432296) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1117002666804592712) (lf 15235342531) (lf 15235342531)) (node (lf 7047258181) (lf 101164465651724) (lf 7047258181) (lf 7047258181)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 125351036878888) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 9150539935839179931724) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 76972793921548) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110510650499205) (lf 83572212711448) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875298467) (lf 1008900880973856812) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 1103466580228128776) (lf 57729796874249) (lf 57729796874249)) (node (lf 2097390) (lf 792723701350400036) (lf 2097390) (lf 2097390))) (node (node (lf 3288604689) (lf 1035940071326973963) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1035937872303685684) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1103503965234642976) (lf 14295916739) (lf 14295916739)) (node (lf 1153061708850118878) (lf 130854232637544) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143619751945) (lf 1116976278525083672) (lf 18143619751945) (lf 18143619751945)) (node (lf 12013887643) (lf 7822320312737077985344) (lf 12013887643) (lf 12013887643)) (node (lf 1810651) (lf 6493992579054663139336) (lf 1810651) (lf 1810651)) (lf 3326241))) (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 1008911876090232872) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 8412697198885266473044) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 909808493958610964) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 136348502523944) (lf 1663115) (lf 1663115)) (node (lf 57727649128457) (lf 8265042159511796252716) (lf 57727649128457) (lf 57727649128457)) (node (lf 8043708269824413548682) (lf 1103469879031496716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 882806693175001126) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 119853881704459) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1144034160575987764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 1103490771497566246) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 108857557385286) (lf 3195139) (lf 3195139))) (node (node (lf 720660063086346376) (lf 7822320290746845429784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953575583) (lf 981890278997311552) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 891813890416492552) (lf 140202833862875) (lf 140202833862875)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 1035940071326973992) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 9372062998708729348180) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273269289) (lf 82470352125974) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 253969) (lf 7113965575) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 8486457131592242069548) (lf 3288703013) (lf 3288703013)) (node (lf 112713499443340) (lf 1103472078591655956) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114800375) (lf 891806191687614506) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235091) (lf 1117018060974129252) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512780695877238806) (lf 8043681236124437119030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254024700054) (lf 16443179096) (lf 135254024700054) (lf 135254024700054)) (lf 3244301)) (node (node (lf 10805797005) (lf 9150539907251877609496) (lf 10805797005) (lf 10805797005)) (node (lf 35738356162593) (lf 8043699260418551283784) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 5534689831825006821388) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 1117015860944044072) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 9371981940512506298464) (lf 57729259987013) (lf 57729259987013)) (node (lf 827437) (lf 101165807829024) (lf 827437) (lf 827437))) (node (node (lf 1695883) (lf 954873081225707592) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 1026915280154820652) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 134700241453078) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284664) (lf 909834889216999492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893331) (lf 83569997578264) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 9371900852629469298742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 134705073340496) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 6375612447) (lf 9372062965723380514840) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8486511190180933402696) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 8781316788803793485836) (lf 6778806307) (lf 6778806307)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 53330676293657) (lf 139646432870440) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788124324) (lf 693635713455046676) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 7379382255801213173892) (lf 109960223064104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981061849222) (lf 1144008871808237612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 1103475376321282056) (lf 110514207752328) (lf 110514207752328)) (node (lf 2097328) (lf 855774095059959844) (lf 2097328) (lf 2097328))) (node (node (lf 10805715085) (lf 1008922874092453972) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 954875276826345524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 134702523777060) (lf 1728659) (lf 1728659)) (node (lf 1148553160883421374) (lf 909831585313407038) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10330573015638421438472) (lf 819738702179123224) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11946770586) (lf 9150485886046581620800) (lf 11946770586) (lf 11946770586)) (node (lf 14832804045) (lf 738665112659066888) (lf 14832804045) (lf 14832804045)) (lf 3211559))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 106113677861009) (lf 1116998268757737512) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907571875973) (lf 1008922871877861460) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 81370840498196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 1026915282369413164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 9371846803936382615596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982089117834) (lf 1103486371706159116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 101166210547750) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1144037459110920244) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1103512761730449446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 1071965570348154950) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635262088) (lf 900803495471939608) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 140200686117047) (lf 1008911876761583680) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321375) (lf 855758701897170952) (lf 15101321375) (lf 15101321375)) (lf 3326257))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 1026937269984591912) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1026940568922259546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500509225) (lf 765696606027989018) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647179) (lf 136348770959412) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 8265123224305089069100) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1103486372243030036) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 855785096081817648) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235077) (lf 1117019159478976523) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 900819988146356278) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 134702925938750) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 10805747853) (lf 8412724187497681911832) (lf 10805747853) (lf 10805747853)) (node (lf 175926222913568) (lf 918844282260521032) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401054597152) (lf 6124985642184786214924) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522881))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 1144039658134208552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 891800694129475616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 1008916274136809483) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 9150620983040286703660) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1103473178505953306) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 108863999901766) (lf 2105589) (lf 2105589))) (node (node (lf 100615985488019) (lf 6715389545532692463640) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 9371927874227233570870) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558295504352788506) (lf 134705073422430) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 4228112407) (lf 954857684640038952) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 720652913172807692) (lf 15369789603) (lf 15369789603)) (lf 3391821)))) (node (node (node (node (lf 548883) (lf 3162463) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 981884780365135912) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681115943860034904068) (lf 8486529206778466173004) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 828753600833699860) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 116557561364520) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 8412535047308448284716) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 90166933520420) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 1035944469373550603) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132547092496) (lf 1008922871206674484) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48933972369429) (lf 1103492970386636836) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249067201) (lf 891820484265033796) (lf 17249067201) (lf 17249067201))) (node (node (lf 88520954929289) (lf 8043645190834743672856) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 9371864829330008408128) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 747672310303211528) (lf 53332690034767) (lf 53332690034767)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 1008916274136809512) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1026937270387376212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 765694407004733462) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11611021453) (lf 94565113888779) (lf 11611021453) (lf 11611021453)) (node (lf 11611234467) (lf 8412634126500250615852) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 134699570298892) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 855775194571587622) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 126450951569460) (lf 29140480991253) (lf 29140480991253)) (node (lf 14161600663) (lf 134701583761450) (lf 14161600663) (lf 14161600663)) (node (lf 3178761) (lf 6980042832) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033136959498) (lf 8265060162915189489688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 9150611986836148224064) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 891787499989942280) (lf 14967070879) (lf 14967070879)) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 1144030862041055272) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486189767) (lf 1117012562409242714) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181459531) (lf 6125057710773940551712) (lf 7181459531) (lf 7181459531))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 9150566939844758159404) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449747535) (lf 134700107235348) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 101166881767472) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 136348770959466) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 1103503967650562116) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 120957017735316) (lf 9371954879332323426328) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691323553) (lf 8412670170690432434248) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564941984) (lf 7010429357724455305228) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227973))) (node (node (node (lf 1122313) (lf 83565568262155) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 136347495776296) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852101) (lf 9372063007504822370404) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718439) (lf 1071944679627227168) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 1035937872303685643) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 9372062976718496792620) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 1103472079396962336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089087) (lf 111063023157322) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 864774695634239512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897432) (lf 9150593966940080570422) (lf 105565532897432) (lf 105565532897432)) (node (lf 120410684874907) (lf 828743704423596040) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 10805829783) (lf 94565113888808) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1035937872572366920) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 882806691430170636) (lf 1876069) (lf 1876069)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 1116992771199516712) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 9150621000632472748108) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 101165002719252) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 125353654517800) (lf 614411) (lf 614411)) (node (lf 57727112241161) (lf 8412580083304722071596) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1103503963624030216) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1117009264881107028) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 1117009263874179124) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 134701181108260) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2105569) (lf 1071964470836396100) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349909) (lf 864774698452910104) (lf 101715631349909) (lf 101715631349909)) (node (lf 96114251527134608588390430) (lf 9150539929242110165056) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357932668928030) (lf 828755799051681800) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 9150621005030519259220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 855766399552307222) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758472325) (lf 109960223064116) (lf 13758472325) (lf 13758472325)) (node (lf 26941055131685) (lf 9371864818334892130348) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1103512759985618956) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 999890383721447462) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 125351439925255) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 134703329247300) (lf 16577519767) (lf 16577519767)) (lf 3293449)) (node (node (lf 1269907) (lf 9150503878454858579992) (lf 1269907) (lf 1269907)) (node (lf 140200551833775) (lf 1116998268758081600) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 74773770731528) (lf 1843297) (lf 1843297)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 1144034160575987752) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1026943867457142880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876645) (lf 747685506053357600) (lf 876645) (lf 876645))) (node (node (lf 1433745) (lf 1008911878707740736) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1008900881645305900) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1103473178237517846) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 96764003287088) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632915856673923078) (lf 918817891967893528) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 8265096208204882935862) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 134703462678598) (lf 66526426767385) (lf 66526426767385)) (lf 3227925)) (node (node (lf 1302559) (lf 9371972893730832941080) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 9371900862525073948744) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 666609716033650700) (lf 1859683) (lf 1859683)) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 1008889885857349639) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 864785690750517292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1144050653250650218) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718383) (lf 8191102056431446442020) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 1117002668079775816) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 105560230330420) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103486373048336416) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 122058139484248) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48929945346069) (lf 1008889885857579032) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261784) (lf 9150620988537844842550) (lf 136352328261784) (lf 136352328261784)) (node (lf 999919527894007962) (lf 6125039683181291503624) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 12819095707) (lf 105557411659816) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 9372062992111659581512) (lf 14161633475) (lf 14161633475)) (node (lf 7047258149) (lf 101164465717260) (lf 7047258149) (lf 7047258149)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 126450682724392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 8265123241897275113548) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788370116) (lf 76972793987084) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 110511187370117) (lf 1116976279532273688) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875364007) (lf 1026915279751774252) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 1103469878763061256) (lf 57730333745161) (lf 57730333745161)) (node (lf 17181819056) (lf 855785095276511268) (lf 17181819056) (lf 17181819056))) (node (node (lf 5436088337) (lf 1035940073810214988) (lf 5436088337) (lf 5436088337)) (node (lf 26941189365801) (lf 109958276907060) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 134700912672800) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708850118846) (lf 882809986475393086) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 48930482233365) (lf 1143997876691959832) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752142506) (lf 8043681241621995257920) (lf 12752142506) (lf 12752142506)) (node (lf 15101305045) (lf 828752500516749320) (lf 15101305045) (lf 15101305045)) (lf 3178789))) (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 1026926274868150312) (lf 12953329809) (lf 12953329809)) (node (lf 112713432342661) (lf 981901274113589332) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941383) (lf 909808494495481876) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 136348770959400) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331929608) (lf 8412616112101741101100) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 927853687049044106) (lf 1103472078054785036) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1026943867054456884) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 134701315194918) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 108858631127110) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278484) (lf 8265042148516679974936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 17114341567) (lf 9150566950839874437184) (lf 17114341567) (lf 17114341567)) (node (lf 123710025195679) (lf 101164197216264) (lf 123710025195679) (lf 123710025195679)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 112157300195368) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 999881587628425238) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385041) (lf 9060565044) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 954857686116761644) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120960038027404) (lf 1103473178103300116) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130791) (lf 909820590197129258) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 1117018061242564708) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091763) (lf 8265042165009354391606) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830006422) (lf 134705074077790) (lf 135254830006422) (lf 135254830006422)) (lf 3260685)) (node (node (lf 14832378011) (lf 9371900836136794882072) (lf 14832378011) (lf 14832378011)) (node (lf 175926223028272) (lf 8265060189303468556360) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 5682263784414951669772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375425))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 1117015860944126048) (lf 40136939708425) (lf 40136939708425)) (node (lf 630829) (lf 101165807894560) (lf 630829) (lf 630829))) (node (node (lf 1302663) (lf 981894678989979720) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 134700241584150) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284664) (lf 107764488208452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 100615985504407) (lf 1116976278524985368) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 8412697182392592056374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 16442523728) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227927)) (node (node (lf 2080595991) (lf 819749693805658152) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1008916274808094792) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 675616916899020812) (lf 7181492323) (lf 7181492323)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 53330676293649) (lf 900819985864507432) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042021381) (lf 8412724216084984234060) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 828750302298767380) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 109960491499560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 7527091331768779194412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514207752328) (lf 1103478674856214536) (lf 110514207752328) (lf 110514207752328)) (node (lf 974931) (lf 8191237164420267802660) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1026937272333533268) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1008918473160097844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1103486373316771876) (lf 14698569923) (lf 14698569923)) (node (lf 17249067257) (lf 104460584615998) (lf 17249067257) (lf 17249067257))) (node (node (lf 88520954929301) (lf 9150404799263056248856) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465551409306) (lf 9371846814931498893376) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810645) (lf 8781388844198808289288) (lf 1810645) (lf 1810645)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 123705863905425) (lf 918844280247222312) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 828750302432985110) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887797121270329483274) (lf 1035922479140667403) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 90068884478223274941366282) (lf 7822338316140471222316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1103489670241091596) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 999900283486847014) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 125351439925300) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 134702523826218) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3449251) (lf 999910174259544138) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 9150485864056349065240) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 9150593972437638709312) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 882780299661443080) (lf 140202833862863) (lf 140202833862863)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 1035944469373550632) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 9150612001129799385178) (lf 13490512067) (lf 13490512067)) (node (lf 13282128667113555558440) (lf 101165405372442) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385055) (lf 900819990092513334) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 8412697176895033917484) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1103489670777962516) (lf 5436465227) (lf 5436465227)) (node (lf 2089207) (lf 101166881570864) (lf 2089207) (lf 2089207))) (node (node (lf 14295408773) (lf 1117019160754192486) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 9150485880549023481910) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 1103490773510832196) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 14832377997) (lf 8486511163792654336024) (lf 14832377997) (lf 14832377997)) (node (lf 106115691389105) (lf 9150503904843137646664) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490593) (lf 6272559594774731063308) (lf 141302345490593) (lf 141302345490593)) (lf 3547567))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 125355869642884) (lf 126450951569448) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 9371981942711529554020) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503516619794991923246) (lf 909815092638990368) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 1026930675263766600) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 9371981911925203976236) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412365) (lf 1103475377529241626) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105565) (lf 108864000032838) (lf 2105565) (lf 2105565))) (node (node (lf 10671546515) (lf 8412490000317058220056) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184567) (lf 8412724203990356328502) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 134706147213416) (lf 122610379350219) (lf 122610379350219)) (lf 3490073)) (node (node (lf 6375596055) (lf 1008900880973791272) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1026930673317609544) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3244383) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 1008906378532012072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342723) (lf 1026932872340865100) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 765693307493105684) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 123151745089543) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 819749697295401004) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 1103490769484300296) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 1071946878650351652) (lf 679987) (lf 679987))) (node (node (lf 792721505079361672) (lf 116555346771975) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783085) (lf 1026937269984591924) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 134701180911652) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105593) (lf 891820485338775620) (lf 2105593) (lf 2105593))) (node (node (lf 101715631349911) (lf 8265006119719660945432) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956079) (lf 8265096213702441074752) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 8191102041038283653128) (lf 69825498701915) (lf 69825498701915)) (lf 3457321))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 1026930672914726952) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 9150611997831264501844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720617126) (lf 792716004769005590) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758505101) (lf 94567328989228) (lf 13758505101) (lf 13758505101)) (node (lf 11745452195) (lf 8486421102795223040044) (lf 11745452195) (lf 11745452195)) (node (lf 5167996997) (lf 134699570364428) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 909818391173873702) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1144037459715145824) (lf 1220629) (lf 1220629)) (node (lf 169328347856932) (lf 1117019159478976564) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577716423) (lf 1103489672657010736) (lf 16577716423) (lf 16577716423)) (node (lf 3211529) (lf 130849266532432) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 8412634115505134338072) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 1035933474525855808) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 74772696924168) (lf 17114587343) (lf 17114587343)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 1026940568519524392) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 1144034160576118874) (lf 15503794375) (lf 15503794375)) (node (lf 7181262891) (lf 738678306798600224) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187979) (lf 900825483422728199) (lf 1187979) (lf 1187979)) (node (lf 95119165653132) (lf 9371927868729675431980) (lf 95119165653132) (lf 95119165653132)) (node (lf 5302214727) (lf 134700107366420) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 891809490222497840) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 774702701744554008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 8412634131997808754742) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 134703328591940) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 120957017735308) (lf 8486529178191163850776) (lf 120957017735308) (lf 120957017735308)) (node (lf 141300197744817) (lf 8486457146985404858440) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564941984) (lf 7231790286609372577804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260741))) (node (node (node (lf 22541129293829) (lf 864774695634010119) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628540153895) (lf 139646433312808) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 1117019159479009382) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911055) (lf 6494001601647080685604) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 1035937874786959432) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1026920777309929524) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 1103473178908606496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438225983) (lf 111063023288394) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1253401) (lf 900803493190074392) (lf 1253401) (lf 1253401)) (node (lf 136352328261814) (lf 1026920777712959542) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 666607517547266056) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083)) (node (node (lf 12819112095) (lf 1116987273641295912) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 9150620998433449492552) (lf 13624729795) (lf 13624729795)) (node (lf 7047258211) (lf 891813890684928012) (lf 7047258211) (lf 7047258211)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 1144014369366392872) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311491) (lf 1117004865827848268) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 855765300040679444) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 126452897726504) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 864785693569187884) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 134699302060040) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1144030862041055284) (lf 12953460909) (lf 12953460909)) (node (lf 12544182333624451366932) (lf 1103512761596231716) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105537) (lf 909835981749305414) (lf 2105537) (lf 2105537))) (node (node (lf 101715094446217) (lf 9150449835259330035736) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732696719070564040734) (lf 9371900858127027437632) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913288357382577569822) (lf 828759097586614280) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 1144024264971190312) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 9371981933915436531796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 891795196571336726) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552835717) (lf 125353386082356) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 8043735273822407524396) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 1103464382010146836) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800679) (lf 1071947978162110502) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122309) (lf 125353386131556) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 864791191127326774) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104774) (lf 134703463465030) (lf 135254830104774) (lf 135254830104774)) (lf 3326217)) (node (node (lf 14698111123) (lf 8265096191712208519192) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833759) (lf 1144019866924957760) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018385) (lf 1071931485487562760) (lf 53332690018385) (lf 53332690018385)) (lf 3162431))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 1026943867054456872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 9150612004428334268512) (lf 1646665) (lf 1646665)) (node (lf 876621) (lf 828759099197227040) (lf 876621) (lf 876621))) (node (node (lf 1695889) (lf 1035933474257109003) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1103475377260806166) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 104465953325118) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256632915856606773254) (lf 1008889885857480728) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 8412670160794827784246) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210304249880) (lf 134703462809670) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277077)) (node (node (lf 2214846491) (lf 9150620972045170425880) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 8265123239698251857992) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 666609716570521612) (lf 6913040483) (lf 6913040483)) (lf 3227975))) (node (node (node (lf 79791760605869319544422404) (lf 1026904284635267083) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 900814488306352172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1103458883646619656) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 747687705076613156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731785) (lf 1144024265575612488) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 954873077803057204) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1103489671583268896) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887615) (lf 12348883032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143619768329) (lf 1026904284635496472) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819259563) (lf 9371981917422762115126) (lf 12819259563) (lf 12819259563)) (node (lf 15101305051) (lf 828750301493461000) (lf 15101305051) (lf 15101305051)) (lf 3211553)) (node (node (lf 14966579355) (lf 109955995041832) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 8265096220299510841420) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 101164465848332) (lf 57731139018789) (lf 57731139018789)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p35817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a02851c06d00aa023a850c75301a9427e02a8f56a0e304740d8476782ea007c813408b8322022a3afc83d0ebd1d4603280d500ca1d44426876720e2055a84ec46d09e9426e1e28210a13313ac2a4507b8fb61cd23a6c0d520f61d327e5c2e51f95425e0c582128fd3217c3f4509581460bc407944a9814a12a2849c06501aa1d3442e873500fa001c1375091864203ca256c0a50959423e3f784f8a11b01c417980f2a11711e42795089a03a085a842c1e901324212843c33f0f25421608f833f200141de83b84aca10700f4056507f899e01941f6907ea103019483fc46d088d41f605a82d8a0eb41d406a507b90ba1fbc27a507980ca11b42255077805603ca83ac751203601f23abc75701a941ce37b839e82b301940bf8158a0e30cf4144506f8b863d42836d01b0fe51ca60328728a0d71d3406a426f84de09f2423c861108e1a62834c065052a010403c5067a0361ea2832c065008611fc03d5063878a0c4a830c5c309f1417e37b86729faf030416b479380ca402c40e879304f6004c0038fd6a017019439e876b20154176032817f02b91f0641e87c09fc303547f08216a0b7401c3ba47a1903a1e8282cc2f70d011f5642687d4a0af09a4135905584820b523f2c7c50fc91de63e1881d0ef1414e02d82cd20a30904133474f8e9e03527f3c0d51fce06c27a8c0d509f23d443a6504f85ee1a12826c10f0649412e80e8210a0930c7c16a4ff7847e3fda81fc17f207d411e0ce837ca08b019407b80a900f6410e80d8744a083047c0ab4fc380e23f0a156c09b055940fe03280ff03c208440ab903da00e1e023cfc83d0f3d40ee3fc87c50e9540e63d0881d0e9140de08782cf064940d642987caa067016c0ec503185e60a223cbc8430f2d402606d80e720113ed627f85551f693f0e1798fc2a05f3e0c2e4502d8d721b72815c867101b218440650298cd21a1a429c85510a51d563aa80d48ffb21843fe486390ca218c7d6475b8eb6217c39b502782220654045502589da16ea811c23f04cd40860378201069e05d23ccc85d0f31407e11e861905051e3e426878ea03b1e0480dc84d0e7140660338158a02305fc108500180ce40023d3c7b10db91e6e3cd87a7061d3dbe0298f6e8e87217c3a14fc99f920c3a7fec85f0f351e2e11583e28e5b01a480847238f161e4c391872d0e6a1f8c7fe47df8ea20352394c0d50e9a1d4439187290e6a1f7c7fecffd00f9405e06a84470ea2405642687dea0271e4c40e87e2a02308f413e500f87da1132806c11f2005402e03c800502ad1e9e42f87a6a013014c0455005a00a0352801d00301a9401e4268766a00b1d9c4268750a0071d4c7b48156a00303543a887290ece057a7ffc3110f571cb43d54ffd8012111a3b1c85d0ec53f760338fdc9ff7019c02080ff02fe3fe603c8fc781aa3f1c39a4ff785fe01c41a682889feb20f43bb4fd39fa61e2a7f9c1e702ad3fc617f83669fdf21743c54fed80da022a3b9c85f0ee51f6e42e87da9fd703543a887290fbe11127f4c0d51fcf1dcc42f874e9fcb1df41094fe381aa3f867e3877c9fbf036c1924fdd823e3f6e06a87510e521d9c0ac4fd9824605d23b4c769107a1e427ebc15700f23f563b18fd390ba1cd27e8c77f1f9f217c3ad4f63814a3d8a7e6c72d0f2520ce430883284df1e4c06a872d0ea909a6134802104dd3f2e11e827a9f9303543d28fc790ba1d327e2c07105fe3f0e11f8288812301b40484fc180463efe01b82669e971ae47a54fbd8e2219d43834fbb8dae0db40b5832d06c91ef635a84230b1a149a399c7330f793ee635a86e69f6f092412586ae9f1716447c54fb58a3a1cc640086df0e6221627d9c16b06cd3ec605b84ca9f5f1aec32086da9f5b1ae437e47b190a21cbe43087b08d97214c39787cb078d0dbe36586b10e360dbc37346e38d621c5c3714fab9eca00e27d4c6c10df93e9e10683c88f7321943dc4fa58b8e1ff443088209f471ad4280858f029614a27d0c86310ca1eba7cfc58f0de5212642486988fff21543ff476f8e621dba3fdc7fb101721944054f9d901621944274f9b822a0c927ccc6b10dc53e5e39787bb06853e561c4838b06620ae23d9c8550f653e4e1f08f9186460c6c0794f8f8b2202dc11481d69f1b093c17e82b89f17089c05b81d69f130be415c4f878b1a10bc2614f858b8e3e0e42988551045181e35986068dcb1c3c3724f818d820e541a04f7f803e00d421c4f7d848609041c64f7b87120e347bcc0a304820bec15c4f778a7214c409a4f7580da044c045454787ee151a7b9c0a509c60fdc2564db79ee636dc2358db29ee736d46dc846f1b611ba636486e88f7f21743df4db5890211a46da4f7180e61b4c22e4f6f80da04440cd808c9edb0024002800109a211a422281591ed71f847b4c83d0ed13d9e07280eb00713d9612182450d5d3d8e27284ac9ec31b243714f5f8d0a1a3417b8f5d89da03ca7adc589098d3d6635186a90a851bae38d86ea8b97165c2e54f57822201b40d0808a902b217440a4f558b12132a7a9c06d0226023a7a8c85d0fdd151e05284e3094915062a386a50a813d3e2c886f2905721844154f4d8c563cea7a5c6dd1e931bec7a3c84f1e8b21944314f438d521a9431a862f06020a227a0c64d0aae1b8279fc6bd0dbd141e282850700713cf636f8691066d3cee12382f90521) (ReplayFast.packedGroup 6 0x203c8c8c8530dbd463e27f856ca31b1b3c386518b80d21f8c80a8fcd0fbe003c13e5189813a136c3f35187813e04340795185803e099a7aac4a9095a0fc47aa518380be09aa8c0c7430fb945fe1f6847322fb111c8bdd07b00f92136033884d1ed6057a8bcc04500ce03e405488490e831d8c3a051778d6609aa8bac04302020a9423f807ca2e7162c0ed51718086119c223916fa0f601ea8b6c12b217d45ae2d885d98a1215da2e9c5d90dde174a1ebc2f5064a0f5c3795169832605d28b3c6af1eca00e42f5826ca2cb07b419f8156a1a303f402484bd01593cbe15e90d09e4307d41ea82329e3f3c8426984dd1e3d3c8679784d11e41189e31086270d5d458e86481d2a2c31c6437943fb87f60fe4357515f8fca11127f3c09b05ce3f9a8aec4730c2e01fc7e9cfd304f9410619f90410ed209ea8add0cf087145660a8858f03ad455e2808526a2ab1b8c1be51538cf61c128a8c2f5022a0f54192514f846e41a47e9827aa29b134c3f3514b80de08040795149879e0c928a3c6cf0e2616ac3845145807a11e425e807b2287410c0555141890601ec89fc73f227b1fe427c513b840605d289cc11321ff014c87f5137a2520f0289ad00702b944ce17b8324a26313543a650af80de42ba897c563036944b638a8706a25707a40d8512986560e32893c2051eb9449628087bca2471714279512187ce111288fc60f08b94476867843ca23709f400b8446a2330d741ab86aea22f0b7c30a866e9ebb0c0c7ae51158eba1d12889c769050140e601e80f72071444625e80aaa21f1d8c876510d806e09aa885c3370e5e1f241e351098b8a084a883d0191ed20062882c3ef0871440e0048444a07b1704109903d20313f960838fe4a20314640a04fe58b8a1f9c7f250ff833e3fb287ed01920b606d23bbc79d03ce047c3bb50fb8f560c4a845d08b010143e67e98fcaa1ef406c03e50f580aa3fb2831d0630f3943ce1f38446a1e30f441ba50ef824605d2876c1e7023e4062875c30321d313ac07950e7808a02a2872c4250c0d438e3c787f2a1c31c0c18183c08f370b743cd50df9f961da47f950dd8ec63fca86dc11f03be1d043b881b0a1b30fbc21d46998e661a6286bc3ef087943560cf81d2a07302a481c82aea1a7401c80c50d185ba08e43cdc79b055d433e1fa83f30d5d43360f587e6a16b01e47ea8ff28dff0c0c37f83c0a1631c4c36785ab0e09427603c908b8e6a1d8c80c50858222066c841c0531fd942063a180a8a0d71e447b4815ea0c71e3c7e5506182fe3fca82fc6d706d5411636b83628eef401c0af4369823a1dda1b0c3610d4e0da2809d013088d407e01e80a8a01f047c0af475180e21d427fdc4e120bd09be034826e9ec3042484e472380d61c8a6dac1e11ff51dde173877690cb040c845486189a6418242fc2e120c52176175908490ab01ac80f484d89b2403a425c09720891ba635886e89093078485a415983c20562422c4d12101210e04b90829083120c6da407d80ca01f203cc06500f101fe032807e80f7019403d408180ca02020d8c099036109ee034827a815b025c05640b1812e02c2157c09b055d06d604c81b4889301ac224444780d6111a054c0970151126e04e849a888b01ac222444d80d61132225c06b089509fe034827e850701a4141427d80d209f2140c0690501057e033815e82b7019c0ad415d80ce05720abc06702ad126604e84988157025c05540af812e02ba158c09b056106ce04c81b2907f1ac47b0408b80de022a41ec1972161209e42a88488f7721543dd47ed90c21fb23d1c8610f451c9e4268726900f2134403475d909a1d723f3c85d20d51f3e42e87e68f9b1f3c3e647b78f9e1eda412c8271049204641388109003209c4004837908620da416c84310591cae432872a8f8b1f1442048318f8a20c240fc7c5103d1fe63e287f88fb31f143ec481d903a20fa40cc83d1031202641e88088f0720f43c1472590be1c923e9c85f0fa51e2642f87888d33212c34c472b908a1a6200cc72b00311c9e39380188e4b1c9400c504b81fe01948254fcb80d23f2a7f9c11f00ce3fca865c1df20e1432608580511fd940c60389030a04f01b48134fb98d923ee27c6c0a31f193e260518f888dcb1ac437246eb8d621baa252c0a50949030e04f80c28c131acc3044f4d80e23d32144c0710511129e05284a689570294255429180e20a42146c07105190a2e038828a851f01c414742b981460ae2294c6b50a511176039845c82eb01bc0ba408d80da0232049c06d01251836359860c8c171acc305452f8d6a14ba295c6b50a55149e35a85268a5b1ad4296408f80da023a373c6b10dcd1b1e36386e29ea701547a94f3b80e23cea863c06f00a2409a862c06f03ea065c0ba504ba09601e27ecc1f500de063c7ec5071813241c239cc739109a1ea418950c38e3a1a32860c71d0ba142fe03781f5032a05d23b3c06f03ea06543b34777813607a43bb81b0a17b0a4c187509b820a426a820c1e900d20cfc82047778eee0ac285dc5bb0f3f14242bd47778f3e1dda85cd00b0f8720743e150b780aa3dd2045c05301151dc642e8770a16b046c0bc8156a16700d421f50b180e207d41a98174a15f07d407950ad806e10fa855c23f04d542a60b18134a14f05a42a2501788ae15123a9c46b202d035606a8753107a20642cd50a585fa)) (q (ReplayFast.packedGroup 6 0x1b3633a86cd0e094a7e280926d8dae1aba348c68f0d2249b2931c6d1075a498a94ec1f723f94a6e35c86daa53317a430348af8c12181c03188aea52f1b5c29f52958b2e159a949c0c105a94a4620d842d007142ce00f90b2a51f0e541e4528d9d3a3aa432c8eb2a51709dc75852898bd24a1e22b86349fa73f4c03e4fbd8d9a3ef2942c71f0d0d4a0e0178288a4eb162493a52818b22131a93fc3390f6e216c36f527d813e0074051802f04d60b5a93dc09f01460b5293cc3290671405e3699016a4ef24ec44e863b114124ee3218649127549d6052809f098d49ce24b8566a4e313fc28e526f8d623e7a935c0a501421604935526d8a3a0ce43db8802a2b3027c016801d014245640e9526b8a0615ea934c22306f1499e04f80a305ad49960178266a4c71c543845261a2ee0b5a8bfc4d722fd497e2f486aea4bb0b5c92dc01d005e09aa92bd2570db9412604f80a32091496605280a10a1216cc2be4f979f2e21a292bc73310b549562cb85688f3f0294050879ea4a700f403d90431085494604f80a10b1608940eb524f863e0f8a926c2f9048e0a2a925c47f054617fc51b5249a0ca491e7ea8156a48b0bcc91e524380ba030a520ca4d14821024518424d849a093c35752418d5e093c1c6523f81360b743aa523d847e0a2a91dc11507b60c9291cc619089548de25384ad0b0646d291ac09d09b21f9a919c2a51d6148c617581f10fbd48be0c1815ca45b16fc2ce522b821e0b2c0615229822a07dc0795227822a48960fc80f2a1eb044487a52239bfe011470e522187921f243e5872f10a63cf2431c863109d487e2278038a42b01bc90a521da3fa03cc050838ca43712d42588dd68dcf0dec36481f70dcd48668b78444a42f377c0c18dc48dcf08cc38c83750dcd48560398540a42713ac3825211821a3772907c4d108da45ee8bd844a9e5f1964797520d807a12d4055520b8aca1262904c05f02a1481e0f3811f0361481617a8324a40741b427a52018f9a204a880c04d220147fe32c8670a3fb028c17d80f2a3f70bfc14451f98eba05023adc47d0a321d6c03d51f78236047c6e3475b8eb605028fad0810e6d3f6e0338fdaa1a7079c8698775036147ce0318038a3e308e416082aca3df17bc36a86aea3db02e416a51eb89be184c223492389c6248a802c1e1200a05728f4c2a9070d479e3d987caa3a30e848dfc32b070d46962c880c103b5468e2c585d4a33f192436d494d8b0e149a25fc4bf129a1c5c8cf519d8c0e100c28d49518a4e1aa4303494985f60f02497c6b11229248e1fb845c8883030416c4437886e008c22049158e2e1bca482c05d098222be1f884389103165c2e447ed8b02140c29444bfa33a12fc497871d1102214440684bf125e468c8cc457f8182132a25fc09d1102214440680990afe1fb425f8915231e248c8d289051292198445788f58b060304438c1c103b112fe8df89510132027404b8871239a248c2c0852d080610a421788f5120a13c425f4881a3a223d48df89510d72220449785570dbd47960b586d70a91478e36b8364a3a32204497857f237e254435c86df0a9a24548e3c4290a0214aa440c57f23a2162c8f18915238e47842aa8880a3c710a429751e1844a47728efc1f91ebd477638e85daa3b70ca41ca8342a3a346fc4a886b911ea474436f51d78d521824303806307e610e28e8c57f0aa2245449cc5871183140429446938b263eb22bfc1370d2624bc2bf89231182162c49c8915235f1ad446f4939a37e254435c8099013a463c27f880f0f66214c3ff833b0dba148412985fd0806183449c519b8dae05ac1b2457f8d2624bc2bf919b12721acc46fc71d0de5208e1c883888d27237c48a854d026e208c09b869311be24542a691af23a2248c2e38593239146be8e885091245237e28088de9bd71b5c0b5854291bf1a4c8df89510d72163c0a588810ab61b7c42c88250b8e164c2cb91af12451a4e349891511be156c7d1888091bf1a4c48a809723ae248c46f85930b86160428185790392070c6f551d98bda00e246fc693122a46fc4a886b90dbe213c42c8f45104a1be42e4866902961a14440871f041a237a8ebd1bf12a21ae404c809d0b2e464c2b551d58a02474e2c78526a39b165c2b548718132027427e85030ada248a349c137013a026c2a691d1124621c441087fd106614742918693080612ec48285831292196c330865d0cd222bc49c860d0d120b3c2654871826e15348e8892310e247328e8c099013a463c27f91cf901e1ffc28e48718b0a170c104854d237e254435c81c103ae016436f8137237e254435c8871012a214442787fd1e8a147429186fd09fa0e442bd8389024e0cc401c84a1097624128e6c54d237e25442e485930b2e248c8e5c509239316148d751c7a37e25448e2c6b90dbd470e42886dea3831c7c37948239042208c3fe88530a3a1a3c36f51bf8e22467a8ddd1bb067146f62f685eb007146ee34886dea373153428d8403099546de0e091b58a1215e2848c319212146ce34d86f2a3631a7c37951af838215e28d5c67d0cf646aa8d6c67d01e540d681a83c8a35717548d4c229043a03ca8d3c6cf0e11468e04c809d0afe161c8d1519fa33e164448291a58cbe25228d1c923231e24528d0c3910791467e8cc919d9272466e32e8948a3331acc379519785fa465612082b8a327) (ReplayFast.packedGroup 6 0xc7c94253e18866132a802c06720094f7e1b68360917b36c445e53dd8a9615345f848e59b6223926b4cb170cba2c6a45fc8bf0cba231a682cd690b7e171468253db8a3a4f6634b83389ad3340c2e18d68a7af07ec2a453d586ee35129e9c54b0a9a2c229e8c54d0a9e2612968c10325a14ab62ad92aca07b079481e515d853a45727f3c1e91fcd4e560819394a46f139c91b52df82064b7a945c64325154f3e0848312a46301a4918509781fe425a916c4d32459483e081920e909b07bc426535d85ce0e7a820c2eb20813d8626a8f609ebb027c7ae4f21822a3c829a8c04726a14b8e034935c9e2b0bcc971446788ce3c5295ec1eb25794a7e35a929ea473137c91c511181fa4442914c2f52451434e08f90d2a28b03f48a253cd85ce0ab2430c10710c1217e082885e90ab0ba442a484b807a212a2ecc5850bb14f2e2c093b4a71307fc9c453c98b2215fa927c71f249d4f1e1ca8fa8a1c30814870484980ce2122421c0f710854ebe38a93ae8d9b1c4436652af80a24aba375c3730dd54f1625484a70a060fc429653c381e2129a9e0c6190e454efe0e085790d5a0e329dec0dd01be0ae401b84a6a77713b417e80f2a7731a9c1c3433b826e0cea9dbc22b23454ed60e09390a76708fc14453b186560d8a9d7c3ad25854eb6179828ea75700cc00f826aa25b1b3c89653298246007c01a843d265210ea9d4c23f051945f6008844484ff45f413f53a78d5618d29d2c17f26554e8e35683668dcf0f4437353a187b64e12811c05520454e7e1f384488e4745f4391539d89da081438185baa56b08f495a539b9dee3c1432c8ec2a66f04542e94f998daa17a43174db79f3236da6dcc38d05923dea420cf991b7221046de4f99a66e3e629ccc6d70a720d9a9cbc40d081628ba9c6c03d27193d76036810b1eb94e5624185c509f11da63b4815ca72708dc175827aa723140c2bc538f8be200e28d4c5a923513e261238f88a71b03dc8fa8078a717013c23b85ff08254e2627285730b754e1e0959020a70b04549b08232a5a7008c1f892d2a2d3048c1a59168a7071b4c317538184020f029bfc2f305154df617081091ea14dee23a84bd009203f426883e708c61f7480a87d30fe610442a784f2a6f3405422253778bbe18ec9bac6dd108e214296ac61925a94dce27f851a9e2f214427f8f16a6e31be47a386dea67f08dc99f536f84ce182a9b6c59109913c5e3fe851a9b633c5c6d8536b83c24da608d9018a6cf0794109534383de40626d8d3431b614d963f68438a6c7160c26353618b16237a9afc073003600a48bb8d129b6301cc0368db11b654d7604d823d0e494d6e02280f901554d6638789349b6301cc03688411b614d5e2c788c0a22b011407c9114a6ab01cc03893538da618d29a8c2c301594d3e2cd881f0ed9147e3fe851ea69b1f341e3534b80e601bc35486a30a914d2635693478d4e15223d8c6dd0f620ce2792c10105320b7c78dc7e71fb61cd400280789e2f01cc03693371b6e4d1c2348db89e2b3c6c78a84871e2d3c6e23e8f2488cf119c23984711e354cde2389336a68f01cc0368db71b794d1611e826ea68701cc7cc472d85ca1cb28a7c295229d4d06431902ca67f0a4c96d494d8a02253299ec18103c2085a99dc02b00361ad4359843ca673070496c4e7b8da239ea99bc46d08e63cd299ac8d11b131b5c6c44f2588f23c92999c58d22ad3e667cc8483090a3ca27cccf25090e3c9a291c8510ffa148a38cc6c90e323e62998c7e1202a3da43ef800d20314cbe2f48608a65b1aa435185449b4336846cc532b85d6421a31bc72f067518ce31b86a30c654ca62c688c0a64f121c2388eeea64b11cc77f53238ec6055a990c6d325d14c7e35c86f8a63b1c44379531b867e0bac80253198e223d3a24cc3ed09313f760f38fdca62f214498ac72f066d44560559115028145f600b800722f94c4e257843ea623104c3e98736a61f1cd43ed8444a3034604055530da0d21cd413c87e6a2170ca4885470f8e1e48528b8c3e722e14c2e039806f0a891c3e36493010e1e3e62984d067061d4c0607580e700e601bc98085ba8dc71b24371530780e601bc982c5010a891c6e38d883ea6072344496827711314c062848544a5ff36a40c08d78a5fb05e46bc4e0f9c1e05fc0c28e089c1f383c0bd8e2ea0d741ac14152fb804e006c0a852f9872a3ea41e387cd10dd36861498da0a5ef16140e081d4a5eb23ac43c820d11b1361614d8d84a5e71c3c41f52f18b0a1bca73dc07100de0edc6c4c32b06d51b9673d829d1b111b1636286e4a5df0a6414a8e82a5db09bc00b844ca5d70a546dc52e980e601c4973c5e90c694b96038806f075a0d82971cfed25c3008414452df8e761f8423692dd888a002403d52db85be09ba391c72304f94b66195838888c70f9c2318444a5af08dc96ac2ed04f94b4e8e98150a5a313cc87bd0f70fe54b3e028810b01194b367b3845ca59713ac22e51538e22454a964c0df01ba1c0c34052c789824b161f884a4a5871b4438352c19f6e0a2295fcf4f01854af62b281b4a0e707c41779072a01f079c80752bb87a20e1a95cc50b07fe1aba95bc5730a8d4ad61728282a56707b40af52b18b06127c8b552af8216023a956c20d255740d437052a98d5e4a9e27383ff094d4a962d587130ba14a8e8d491a2a54301c4145802f01e5))) (q (q (ReplayFast.packedGroup 6 0x1c5c3425471a65e18cc3448f991f852ad632e8ab4a6df00dc011936ea8d303c406f94689503198432f8a80a8df19a434251b1a36215e2a36c3911f2951ae19583a107112ae6a3586650cc62ae2a35cae50cce305a55ac6610cbe2ad2a34c3250d154dbe1ff83f126dd519e0378548a7b71534348c69127b54ee632f865d1621244694b89110a7e0f049dc54658cbe1974607543f8cbe197460c542d84a60b5aa0dc391078d504605292910c0e18341ff826500711a2e273868aa7b30edc36887088a434f6429053fd865647ba9ebd41b16754d1e1fb84e3094d4c5e2458057092124669dc87089223246448851ed83e607dc1c5492596da3cfc62c491983fa08049a3838c92230e1c1c586a727ad22fe816882786524c5a3dad09123da03ca2e5d1cb0b960ad48dc45cba39603042c885cb05520ad445f9411285624643da93fd287e209c32e891092332494a168918a76b19343208a66a6534ed415a91b9276a4ca2a31d40f0dbd518605285070a4e14a41f8814700714ca615a80a5285251742838f73224a163405285270a8210c41f893290071517e2ab855b135151762c68431017e132aa2dc0ef07813e0e34786fc8db717247c186daa8b31b3c35753b58b1a4ed28d3c711234d515e6d888fea8ab36c447d48d99b622362a29c39527d151466d888f8a89f0acca1491530e1212b41bf83bb07fa0ffc1f886af243a1bc405c84caa89b03c42564d698a9a35a4370544b977e50c45d6456d818216448d281d7026e06bc19c86970ad9512621293c8a88f1ae4a205429805650a28b0c6b122c1172e8e588bf056a03042c88f73055246e4a08942b0b961ed49fe943f104e197441b87fb185120de35c80c10b2212542cb88370dbe214442c880d104a47342e481af0412075a41bc90f014a155c2ad8bd5106e2702413d42b01823dcc24a882728621974860c5912182316c36994458a7e1aa49c15441827a3ed2a1fd43f0cba30e2a1fc0c11ee613fc2c8865d286e430463054378a9a35a436f8f3f0d6e1aec3488b7b18de04f431789dd0d5247929fec591125e245c9fe865d186d4ff6898942b0cba16444978f73092a4ff43fd8c5ea7fb2ed427f8597281a203c408880d0ffe21b441093c716f251042a7886b13b5245e32e8c748f6b44c4a1582b523721ed448b93fd0cba30929fec6b90ff6030432e8ba1188e1534a1c86df04a6214442d8d6905b21cbc3e68697060a0ce4a1f83cca26350ac94249178cba31423dac591125e197462745cba39650ac2c880c128220ad48dc892f117e1254a1b942d188631049428c350b2212bc9fe85cb0ff630b22e5c6b9122e165ca2291cd252a06bc34b81d903ae04dc10483390f5e1ed43978f45104a1f242e485cb079a155c0849130a88b203c429902d14a31924528542da85646e47b987fb09fe16440608495288629dc35c9431285a24c405288390aaa274441bd3c90a820fc4213883694ef03046398c690a9a35a4370864914ed510e27f8591125e12546338c7d0b2e4a54942880f102220345de87ff10da20849e38b81287a51062e4851d287f082409b91a4a2631bf437c82ef073244c2a1ec54f10d62782a1bd42b0b220304a0882b5237224bc45f8c27189a315c62a92850d7250dca1c8c490bae1c7434582250de60b24a1dc37d1a1950e62a686df10a235a43978697066d50de12d8a5aa86b1b041ca86faa86708640795411a7ee46cc5db8383095a50440ec81d7006a008ca17c22102a122fe15a91b9117d50b636f88510ffa203428e918f026e06bc0ec51b98b221acc37980c123821c749e4841f237250a607584ac8aff15fc58d4d698b2235a28dcc591014a107c21984ad0072037c07781bd03b2075c0a182329ad321443fe91b8917f03042c884951ad250a4a16865d117e2ccc4978b310d7250bca1887fb164d50c627f8591281a203c3ff91b8a85f125433484e71eaa2c9ca068597102221b437c542d917e50ac2c88495125e15fc3fdc71d0d0915fe2c887fb080615fa45fc8bf014a50ac2c8871123662edc848868aa857139c25683f1279150a659194278cba2c8231cc6d30c714dd62f386bb26e91b26364853ea84b0ffc1f88606a847093c1208608a8431ae42a6941fa32650329f2d3e510d13b4e286803890d705ac2a048398a9a15445f3483782ca00e241ac6a90d4614fa413c6bf0cd64fb44138837072221aa413c4ff0bce1afc9f688351072209c40883271da6463aa0ec4252531506e1ca8af8a7b71b7c428872f0ffa4f6aa0cc2530806182aa0bd3170dc150562739413a57212b2a08c4ad005647f2769c1af07113b3e1da83649cbf3b3c72f85c31da5480662784ff079a480494a540f8c6e2142a06c4ff25293e7627f92950d723e72a05c6cf22a5502601c83331b6f143435748419b6e21023fdcb2316522ce459d84ff0a9a4a543fd851aa367454c38891b2a80f143409a54058b2e4d029ffd3ff18cd500e93c91e70799500643693c6a7ff165c62a4bb787764fda59fcf45278d28ae5de8bb7167e4a2c51553fd973619745cc53fb8cba2eaa9fcc02304d5175e38e85d69f3b3e7436e53f78e2246cc38452a385f64a8a9fac31d05b14fce7c186e0a7e3424416c53ef90c61b7a9f6c5e70cd6196a9f5c2410c1521ae43586faa7d340d479f53e7884a123a9f2c85320594f8e0f980f2a50b) (ReplayFast.packedGroup 6 0x3cc15c83a5070d204e38f86848f47172c8e584a909ce4a1455a468b84ba523a2e5c5cb23961e8c34546cb8d961b722e5c5cb0cb6472c2e58813106621be7b985e928e2181c273841f095920ce43780a723963dcc24a91b926de12b4078866115822b1455f85970df2219c4068833252a4fb427e8c5090df029c8dc86611595172e19d865d0b9520de195838e8f67029407880ef093a00e41e08333070d172e8e580a7123227a47b98c25187230dc5cc8c290b2e1ecc6198661158620dc01b84ad09ce029c8e58c251ee6172c41b80c105ae08fc31947b3814e472c61284950df21984433886f15861cbc40687cd0adb1ecc2b68ad7860a51ea4f4c65d0cbe300248cc0a7123227a48dc8661150527a632f8b0c9233029c436c65d162d1c2e38891cb074e2b5c38587b509ce12a2364c25d04b627a2053d1cb014e1b243d1c7b515ae1e8ca1484ad006e0fc4436867d05721c447a7859112321a845db8a7724391ed638891cb285202942c886f323664fdc5db869b0772513c3da4ad78e220e9c385891909ce19f4a5184ac94ef16447d8486d8e221c1434d8f4e8f471c44a3446c9814e472c345d40b0951029e8e580a70e2e1ac47b986f30b2217f625583fd0d9115fe09e851c814f029c19dc71d1535029e19d91cb0afe17f4359936f09563d3c7b985fd26de12ac25684e728e203c424a86ef0e3e1a2c05384ff0f46319ca3e8c77281a165c35f880f10221ffc43693c70dfa2e041c8832b287a0e1c28d82b90806296e2f693ea8f471ae43d18bad0d120c1452d86df15ae20e252dc0a5092a214442d880d0f9a463c1e381af28d91e8e24a9420858f2cd43218a08814f2b4c5918a5b18aa1ae4624854d174a1b7c42d87cd10a21cbc3d1825706162bd419b83c7014e0c9c1c891e9058d1a2e052849518ae2cec63e8c6918f22efc2a686bb0d221b7c09b885110b620343e6918f035e07548d08f948bfb3dcc24a8ab90bfa3d3c34f93b88bfb1a2c2fe8a7715da199456e4aed8cca50845784a778cca2b4a2fec66515e515fe8e585fd0afe46e4860457f8bfa472c19d90c10f660c7c9e4857f14ed17f68e594110bf9204ea1284aa8bfb1c7c8e5833b092a1a2c57685fd279215fe8e583f1095a139c24a833b0afe0304a148f73014a1ecc2e5830505ae094c9d5806300720cc47be8387035e0e4457a94432896463c9a6881295eb315462486b928712bb68e5833b092a1a2c2fe8a7798ae31f427f8a768bfb1254255803700460fc456885fd15b7198c60945fd959a165c56d826b0bf617f47474adb9f3a2b563318c1e95a3198c6054acd8cc63082345c6ef189a31cca40942118b90cee19d91cb0d152a869b784ad1527139ca39468b8e2e1ac47a787172181196e35993608baf162c379433b8cb60cec38e91cb152616242eb8aa101e2037c345822b06492a86a1480a5095a3d54011810d257e0714350838d25460e22549c33b0e3a472c860465b86761c748e58a930cb52a6e2c585d095270304a4b8f548cb71c74860433ba3960cec359943126de12ac32d86fb8b22470232dcf7326de12b427394711542125432d86fb1526198456f4a93a81a165c408886d0df2198457646fb8cc22b5232dc4950cb61bec33086b915b62a4c428902d0c8627ba549c5e709fe20344198847231e524c9f646fb8cc22b3232dd4210a9a198435c8a9b15a2179c33586df10a2213c4198f450cb650d437d82a915260e448df4aa1a6de12b4a3486ef1ee6139c255947101e25294550866115e92a867b98aa10aa215345f58ad7884a122a550cad709fe029424a866115de2a842f386bb0d221b7c09b8851101a211c8c78335035e3e540ea83910412488256bc66115ad52963308a8ca86350ac19d46f98cd61afc37c5411a85246e4a08542ba372472ca149411895600dc01a83ff282222ba8dcd1cb2372172c060826305ad470e194884723854ee634d853ea183525c254433b8676472c24a90c12772507ca10865d284f198456c541f8cba526a9dcc65d2403198456750c18cba245e3308ae88677472c19d871f063e1a2c89884a88f67172c949433ba396245c9dc941f21820cec32e8c5e8677472c24a85cb01824a4c16b830504a619745da8c4f24025034104880f234a1ecc19d50c1a84e472c7b985cb2856197462390c114be13fc33586431e964dd41c88327070d509e35c85cb01820b5c1299438a83f1254a1f94650d721534a0f865d0cbe30229dcc9172772509c32e8b30a84f472c24a80c1284e50c4a1bc65d164d31461548910922f5294a53891723963dcc060942b18a219746304c518cba314427f9436a94f1974a5354a9827a1a42a53c65f1835529632e8b32a94700dc15c54938552524aa50d36f28d212b2a4fc1af071552762a68b6ea937198457354998cc22a72a4bc4e70d0952562c485d0a92706bc193838ca9231a9c355862ea91f095c5264f1582263c524fcc25b13f152360109030a34308248d0472b86521b0c395548b8cba19845434e5f8616397a8ecc60d0c1210cc8ec548984b22802a43c66928ed413e827868ca0b3416434654858d563deaa41c6ab0c0d497e36b925ea90324bc638547f84ba209e4138f3ea36307048d8542f816e075ca1781d8a8fb1c7c38b8bbca8f708241e654798da6115c29f5477860a1a22a3ac329066d4efe2c293bea8e7)) (q (ReplayFast.packedGroup 6 0x27124b9c973236625e49e8897c92e7274c4cf89671cbe25ca8d9d1b30a9a155c4d251b3a88615444df5167837a028462a92cd28ce502a264d1b30b222a642649389098513260de80a10b221acc05384c9017a181c30686a90d561a8c9a59166a263038489848799b6221e2012c0a1004a509aa11d4232861512e9f6838684a300a412882b701e550c6a18940aa88f028407080e30782509aa21c9a717d62f4c5f4944717bd50f6050802f18a12dfe35c86bd0d762dfa990c6b3265e4c843698f65281550e607385bb269550c607482b8a8574d341c481f703a950a63338b12a84f0e241c580a327d9507e05080a30715504606b80e104664562a05d3ed00724fde0de8c50a7db0cc41998038a7d7028404f81d8a77308840ed810b03494ede2f682509533163c8c88a98a6670e2c1c480a30d4e4cca9a6c1d503b20434119533f85e20ae2999c715074e3e541c5931d85fa1c1a910c32b076e1b4462b836aa3d305047e88212a3731c541d38708a3231acc98e4a998b1e2a6428193cb038215ec27285271f0f10bc55ec3f1094d2a668c88abd15322ada62ac6b3066217b43574abd885e315255bcab70cbe198455e4ab795e6199c6104a999f0e163c8f4842f08522a644978aba9533163c35986b92442197c33093331562165c8e08a990dbe213c7a286f9278e2adc8dc8a8ea4431ae42c78c1f2382488436f8859104a4a8c60f85970b8e1724106933f0cce13c4554533f9f4626ea806c06720194cce2ad85571f46268a60fc55b0aae3e8c4d64abb983e197c3308aba983f2bc43338c1e85530aa4a4f53298b1e052c29752bf844e0f82951cad30cce302a910ca9f0cce2e4262ac58f0992181c30686a90d5631547bd4ae198d2198457051e98b1e25428e6c257066d46fe2f685e9259946ce30394850c193e1e8c88f8723662ace330865f156546e62f48acaa36724c456e89332366199c60951b3885e520c2c786b3085e132405e86070c1a1aa43518f7b037a459a8c8c0a5048a13949c485bb226303b41028f94a1831acc7a74b839eca099a59fc32b076e0e1a562c25728e928862f4860a8f7b0fc4255458d8d721af45c14245814e1ad45df8245158a2882122c0a70b1a1ad498e82448f670e443654245848a03040538ac528ba30942c694290d6a14049e483f128c212b419882b501e203bc16b83871eca1b5c1e042458f6609140538ac50f7a17f248ac13711811ef686087bd15e2199463847bd8a0230942c68495226224542ad85570a521ef40a589ac922b1ae448a8665153e2b4c2cb86df109e214c7a28a51278e0cac54b49158d7231345d989150b2e0cac36f8b77167e213a898cadd0cca317248ac6b9189a464452847b3814e163435a86f30e222b14053842f279214043d945fd95e619946394245848a029c48a8f730bfa430638b8fb18d6a3d3a48ac0a7048a160435a8914974b097412d89ee8a0b0bcc3434245814e1ad45df8ac5048a141425583f107fe181ca1f4505814e141435a93188a0b029c1228ac51ee63ec4a2e8ba52182141425680df2792108c04788410cba2fc2860cfb1158a091432e80a7174a0304a2e858d28521ad424a8c4f18ea317c2cb932905ae51841988f651efa0e1c35b81af07221bf481591cc9f63029c1228ac50a023ec262ccb6b174e0e5462c4fb18f66507a57ac597278d1ece3d9833115e93e7636a85f10d5d2bd62c6842f15ea14b42658f1383920e32784c25d04b627da747c20d15d9315e7c4838698ab07242964c51871a0e2448bc2fb05711ece612858d285210bc9b78af5122e132c256832b017a1eca48bc58d085e4dbc57a84cb095a0e3405e81bd1ecd091656280a7122e0912624c71f276d245e48b8c258d6a16348e04bbf8b0e237a122cac5048a288605389178956163c01b942900465182122c65d048910c63238a20848b029c21886b526320912218c6b50e3a3d3a122c0a70862517499480c1174a4a4c16b831904d63df4122833103720e1c94f83c088632b14053858d2852125448b8bb7266610c421194610662509c33086b9159e2a9c528855723212afe1068abe922f245c5dbc58d085e25425d2c42f27912bd69b7944d0f452bb681786de95970cac94f4ac5a796029a55fc8250b9128463248a109543018421d4a93826e49e252dc25714bd21be32e94988f6b0cac1d983868b97139c344456d820a4cfa1d1c06300be14b2053d1cb014e0e8c2b687b50b962a8462045cba39615b43da936f095a139c40980a70746472c2e5856d10de30ec35d87b526de12b427380ef01e2309c7b984951736528438e8711185a310c2cb8a5b16c20f041ca93411e12184c7894a5b8656294442986df0ab621ac4e14a518b2e203c43491cd10673eb40d788228f6b50ac2b6c5cb0e16029c1d18c350ada1994563456d814e0e8c62080a70746172c3da8c430d7215b452886dc8adb216c3e68851101a1cbc05383a31636472c2e591311736309c24a856c8b97472c05383a3180612ac1f883ff0cc6181c61a43a38b960e8c385c6b10e2e3d3a2e5d1cb09522a4c1d1d1cb0b961c7c1d186b31e9e1c2a3d1ca5b05711c2e25484ab09ce4a149b743a38b961e8c8e5871f22621c2ca148f73014a204c27384ad006e0ffc41983a305fa0e1c3508f4e90671a0415c91d10e3e1a3419190311066246635386349067) (q (ReplayFast.packedGroup 6 0x17e610583d70b2b19742fe43a58dc60f5c128caf129a9093e0e0838d1ef631447c481c1071a093c01b8389074a16148e585090b6215ec1288f8b094d0b1622b848a84ab16140e0820b0d5a1a9c1958333239215ec3cf85b10b6a4f4c07480dd28fa52c2105c5f907ae082c107cad90cc23172105d4d90bf20f5c1059333074e0704107854d058a09547de8ae5159e2a545438ae307d713fc2f391c2858b533c1054255a66606e405083a70e2a52d43309319127e1a6c383867b2985083e1eb85f929b5082ea6c85f907ae536c2a6820b15ca2a1c348813d12de513c56784ff041e3cfc8e188510bce19544068ae3155e159a107cab31529082ea6c83d70bf2536c2a694dd289e1984597893d12823134348813d13b2082c5598b76841713fc2a68691027204fc35e8f3f0652470c428885b296a1cbc3fe880d0f9a1644a3a9373058a09541f583cd078e5184393820f04160e4c0d787df0b2a5202a6ec66117652ae63888ab8a9b72b0c3308c34a9b317e437183d729ab2b9c3308c7086170c2c53545f98bf22b76332865d15b92bae81d84f28bf3513ca628af10cca17e42a694d50d2204f4a6b84ff0cba3ef44b88aeb1566177c8e18a968bf315341db94d529ae13fc32e85f7952e0ca48e185f90bee505aa6bc65d15a5535632e8a88a9a7042427a4af18dc6199432e8af0a98f1c44a6354d18e221c1aa67c6cf237216dc1d387150e0e4ccc0dc80a11cf6530aa66c7112585532e388868c9427192450954c98c76192453051c38d7a470aa63c6750d095316332865d158d263e2a6854f131d530e33e8f9129834afc07954bf8e2e49baa5ec4570c65315e1958c5727614fde01993f6a0ef029483b547da3ce4d1c2538545004651f4061818f03ad479e2c281c10942479c9f654b1846652c24fcc25d13f12ae67a78ab8a65306bc0ea49f993f22a327d0cfa128e93e560ea934d01da07dc7ca5241a48231428f3c149017a07624acc25912b13e9e7d391e70671108e2119328a1d301cc87454bb84ae29a2a5ccfa3158d52de0e0942aa96b2ad455c54b38a86151427485baa96307540eb805980b20542a57c301258152b603182669e933d2436f54ab8ab22f6aa53c50b28b1529627284a8a947142c3574fcf9f9e1f727d2c40709e2152c7d29372a943203c3ff9372a39b1a5c8e6549f80ba076297cc585125d3efe948860695333efc21c4949869a0e1a3d1c38d12920e222eec30b25f10f5e37183d715321e8c2ee5333874e4cca9e9c3c11f291e8e0e0858527a6472c3d186ad0af64dbca4cc4e5094d1e8e3d1838ca8c31b7c93f885b026e1f34a3d81d4a7a74f4c3039461085a106c356833106663d9c253857aa927164c8e545dd87ae177454054678bd2519aa42c67b0d09520e36992868bbb0f5c2ee8abaa8334e0c910c3010511464e22b8490956f19dc7c84ab382d648822eec3d70bba4a8a547c241267d219e2aa94a88bbb0f5c5478ab30a9a219ca0c85dc90cf15342ee854d09fe0cac4338ab70b2e51840d79255101e20343ff88210a3612ec2e348678656464c55b85972842194ca30931f035e219c4069254a3270cac2a68c210d7251840d79192a8cf115c9c154198d66519a333c6cf2371177633386bd0bb91cc635e8730955f164c3664a8f95322aba333ca8f0cce197c54b45dd89fe0ca436f88510e5e1ff4423833726e61774a0c4a8f96b2198454747318e624dcaa14c1b11fea00627c2cf850dbd2abe55786670cbe2b1a557cc030cc22aba540ca8128522a22a40c4ff0ad11e8e6288021006e0adc21c87a2a8fb07540ec810d018551b60b5905ea8d3008401b8438a8cf488459f86d1076e0cac38893d925863e3429986aea8c34f4c7bd8608a4bf1acc92f545d892e50828c9d19324a94a8e951865f0cc22ac292ac4ff24a92ace5598c130cce2b725ebcbd70c82190c518544f8b66472a1ebc3d70b224642a18d431133d51362a685510aaa269aa21c51b100620043db88591e792f5e5eb864d149d4f862c880bd27c150c62a7855317d1508e618855717b9502e618855b138d459e1988386a1832dd42a58b4e89930ca435e834087af0f5c2c886b323810f5e2c886b30992107c21983d722ce4f4c3048f7b0d5a1a9c9a58433083e43029e9c6ab0bda314272fce5f172d4d2e8e585090f3e16d49a586a70dae25241c6534b8d5e4c049f6516787120e2c0128331286143062c886b30d5e3154199837f1ece12b4263809f27da039c074913687af132420f80a1037a164421981c10372459c9a583d71532029ca11837706fa0cac0b583870766099c01490c1098e150405b90e8a1831644860534ba3b24d2c304532186160f1a8b3c0a1271216ec07580f109da4764860c4c7206e1a221ebd0c10992107c21980a1284606e421283d72642459c35386d7070e0f0437f92cd85ea1a228d9cb09166e1914505515d8c862c121ebd0c11532029c264841f08660284a1181b9038210942c886b30d521ab43048387242a502c11a823f07ae131a57fcaff16122cac2a58b1c95ff45749e9855715fd457658085511629397e2ab8b8492e72d742a88b4687af1ab43528591016e07240e292af07ae06b434486ff06ce14d44208e5f12e64574a218b00a2bb156c2a78bda9cbf3b0470d8e671b523b447768ead1dfe0b7401f818522b9267e4e989af0a96) (ReplayFast.packedGroup 6 0x1ede40188010f6e216479e8b2d16163d0450645238dbe148c5eb4b6b97762daca114b9fa73a16ec101905e972b059c0d24b8f971e2e542038b9e95371b5c7d946558dc2195478b8a9a9cbf03049404c6b9b524e346fe4bc1a52e1b5c356836296c743045b14b9d97822e345ce854b175d2f0672f85510a9a2e225ddcbfd188a152c6354b6b8aa215345f54ae396d62b8a5d4cbc117762e3c5cf8ba91e2e3eba6cfce9f25de367a5d3c06102a12dae5d38597175d21a65b58b5b16c62d3c7d28b748f771eec4344127824e04a43574c5781be03bc1194c1f811e08840484bb3844250ca5c9cacf1d3e0a746cf4b698b0a15da579ceef1b563bec6ff846d10951006285840095e32264321892c926b3e84a1a48d1926a2264468928b12592b9613b8f808d1f1a3c2b34ae397262e9c5ce8fa517192b76096854495a714442bc4acf85360a946c94ac7a7ca4c7a37fc38d070e06e437f4a9ba82e2c7a32ad417164916be2d685d28b1b06e40e580f305ee0b5224ec20f0b161954107858b0b5e0caca1e858d0e3a176c2e8849d038a0e3462882b7005246a22c6c32b0b1916be107858b0e3a3d3c2ed85d10d4208742c685af0f46071424ec4c71eaa12747b145af841e1c747a786a10b1a0874114869b077216bc83b8a9b038a3d6a55fcabf0aa215544d64abf97b215744e14a9b8712314454d838c95731b4c3184ab38a8a44ec29f4aaf89224c5c7f64a9f838215ea198c3310d6a165254dc02923f927d606e80db078125c61be836692a708942ed4331841e178c198493f8b1647722fbd37314b10cc619886a10b2b4d84107433186622bc432e94c5127e083c38e85950d7219945448ad3288213fc36f8971106608942c991a28a3b0bd41e0433195e20cc44a994c50cba147427f86650bee2a2228ec51d1645254e459820e916b0edc7de48b3876e451a441c395078d0f5e20683d690df0e9c8a3465584561c842ed45f98b42472a2f2c20f0bc71c84115858b0bb5176611286e68b4f16ac3898a9a8b4b522454145a3837244c22c6c20f0e3a07042c6802918a116362c581c123620e241c68f8f0b46169c8fe44a1a87a083c0e08c511f1e00a4079849f0b461762207c3bb03720e221ebc40b179d0ee61dc867d0e0d0e961dc931d070d0cc610787130b1616948d842558b1e14a2107c25507ae083c127c2550dc60f5c1988c71049e15342ad8c351f462762127c3d704aa0cc4207824f189a163c35a86e318e23e8c4ec83a518e61ae42cb86df2382216455f8bb2874b0cc41eb840f0d6a2ae2127c3d70dc609541988c71165e0e9412789f4881f0f5c3718255066231c41058c3518e61ae42078b770656128462684ff0b1912861958ab2881f0f5c3718255066231c45728b2f2976209a198c3d7081e0cc435084a08ab31c7c1f04331881e3dec105840f066209541eb824f0bc60e84a3586d718ae06bc1b685590bca1ae436f88510e5e2034900859724aa15a45618b17239a29322f2cb33187252a44ee45e3881e093c105833104aa0f5c2fc44a18df62ad2207c33104aa0f5c20785e3065612842fc8fa30bc917e6330948b15862a545748acf0a9a13fca1086552385178e207833104aa0f5c2f189f51f4621bc3308ae9159e25bc35c85970ab63a3a2f2c86f0cc22a545748aaf12dd178e207833104aa0f5c49f866115862ba4567854d09fe1ae42c6c59727dd15662a6855b1381103e1eb820b0d6a4c6455a433187ae0954371949a84ab2b742fc833306621ab4371865d04aa163c20785290a4e052c0a78559183e156c20c8883110a4fb22acc95512a6278401c855908322fea28ecb6928fe2b4a207c5f90cba09549518af1074a163c19586a107ae103c8e0858d0dbe1654332884f15a62a7c54b8f4515e9103e2fc865d0d420f5c55c43a58b1e0cac19386ad038247242bd84e5271e04dc93f944f0b1909561d28ae30bf20cac1d2865d0416163495182550cca2b4c57988b511662b1c54b84ff0b2e470c36f85e30bca214442787fd101a3d149b9851d24aa3eb420781391f2909562fc82550d422a1e2c291c084ab4a8c2fc832b074a1974105858d064e095436f88510e5e1ff4a628337150e18049b94f9583d250a2250c2551f4650442c7832b06660cc435693cb038215eca2785b51f2a4f4c0a780e901ba00e411984a10186075a9c7c58f0a5a076426093c4a4831b4c357919f8bde4e3a4fad3cb0b6627d22fcc5f915b927d635a85030382490436b85fc927f2acc2fe45f995e217e42ad854d0cba1994a5c89708bf34a8c49f8af107ae19742fc86b90b2e50bc33289f512e25104a5a8c25298927d635c8fa3158e13fc419919f13e950be2cb86b90cca2a7c36f88591066209427f85c9298a08347d189708bf319741eb85f90d6a199455c8af2a7ef1fe43c253ef90661b7a9f4cfa316354cce27f883390a2213c4068f45106615a2951c65d0cca2a227c5c6b927dd3dee35a858f23812b8e2a694c4927f24fc1278a86927f24fc36b8ae30d6a140492081c1150d2b8e49f8a8715674fdc0e08509239616141c48c510af616d42d883b3004200a401b84a7285e487249fc93f0dea17f45434aaf872a156c10693e8950f1994a6b45fd838217f48e5493f87ae17e435a893f25464c642ca49158652245419c493fa79607042d985fd8b6a1e8a127d43d049d))))) (q (q (q (ReplayFast.packedGroup 6 0xecc365826504c6181c2c585850d5617ac32b8f1926e12c966d8942926ba514252ed3ed007206f46dc4a2b807206f4a1346cb8766183232bc6ab0d5206f40a1865582ca04d21d9c3b307de100c97794ab27de162c2c286ef02ee0aec0e5865704a61a347a99245297619545a28af28cab2dfc36f88510ffa1b2c5928b650f6e0ca432a46cb96fe1b7c4278f4510a21ff43658a2b15e51b2e5798bd726e61be232bca5d0767100ca5593ef0b1616140bb92ef0576072c21c82650292015c16b82d9249a0c143658b6b171e52ec5bf86570dbe1f2c428884f0e5e1ff43dc8b65164a0ca41e683370412068c0a983450766531414b942e8d97072c977843904ca0b6418282d7249a52ac9f7858b0d722e8c5a28b9d0d9652eca67c3950f352e8e97781cb0872099416b924d00ae161420194ab27de162c377817705764714428884f0ffa3d14a5d94c517ae4dcc37c8a2ba8de2852511cdf31d46368c14e938c8df328ac5d18a230df153167588e8b1b5637fc14a938ca9770cac54d4c6b9b523a2463582951d5952e63408684a9574fbc1bb832b0d6652e49f794ab06ed52e62f594a38dae528a854c143215152c674a8dbd052a3aeaa55d1d72183162c2c290c0a943165c419549ba9425032a45c8e51b62153447554898ab62ffaa40c5db0ba208a410e8f5ea5fb3a2c6ff82c11d85383e7078d7f25fa35d25dccb8d177219145164db78da636da78cc0a101460e32783cf191e0d3df60528f7ca8fb16ec9c49461840a0e22749c6f71d2551760eb904703b150f60cf837ca873035c07183249e3b129c2f588ae9e333c6437b8f1ca8670d8ca36837ca86302948ec81bf03ad50be3208a72a8472b7c9364ad3837e2b4a936c50924d94dbe9b784a6983f03c4a114be580ae307a5a2cbd70a9a15445f28643146928568e28bd710a2213c3fe8f4526e650d45a2864d142950a6a2b88d928aa36c47a59133872a233a7efc0ed1fbd2e1e6cf913294472e1c3268a22a847037c19253ef8d664d849e25111809244429f2c9e10cbe26f29e9c1fb025605d29e5d1d70d0a1a0494c86d300c610e41f78548a30b00cc8c253c5841e316618f8c58a71f018c3034f7d87e200e278fca4b04ee30aa5bad01916db00343f343b397f209dc51f41cb87661acc8e081cf0396493c9774b6596da4dcc5b24a7589b23c7a0e5c3b30d6647040e586fb039e29d45ba83cf18b31c7c3464c2398fa197c6114b758e3e0e241f086ab063e043c921860a94eb0ecc35991c103961c7c02d8f7d16e90fce1f98a74855f19641574b7584ce2b8e18f868c92e70ff4252479b92e6155c3cd486995c631641ca8b750b2e21a29aec66b11e54bbe3598594a5470bfc14551db86061a023bcc11d22561de49ae4f9589d211727b3c36b06ed24960db81d503ea04d21d9d2ef00b624941d982670bda181a5d4c6c123b52e3e5c78ba8924b1acc9b092a30bda1a8c3548925017603041d9809f1ece41dc5a1930100713d9e2f680bb01824a6404f8f950c1936ce7b3803901d23ed2232c4651b653e56167868d0dde4c7425586a30d524dc429f8f950d114dc67b3943900714c769658688a5df0ecc30650778b0a41da951c3b30c0d473677e86f71e0141de28881bf16862da6a4c857a968716145b48579094e06fc7b3492587661bfe2f58606837706ec2bc43f38cbe29221d9c09f0d6601749b083f30b1e108437983b31232083c99780b5059a0b3c34486790cee0e341c386ff0372487436a92e892331a9c97493ec87671acc9b0820f0d660fcc2c786f30842017404f891904c60b341678689124a0e341c386ff037a0ecc7b38680924b0ccc8e693ec923302d41f9842100ba027c30486ab0d4617b4420891905a20e341c383190372452c1e0828b20ee0d9a48cc2cb05663ed2420c0eb16590fce359936107e64cbc42082cd041d21062f4932f0d664d8402e820f0182098c167843923ae1a2434683ef27fa19e437f828912311e6e5a18b470a9a2d3a32bc8530ffe1b7c492937318890fce3599361041e017406084390d664d842f58609059e1a3437782cd06a200dc15d86891f4a017421c83f3120a2a7c1f792af1082195c5c98a31146a28cc51f8a3d1476517451746579b563b0c7588ef71daa040414c823d0cae1e6a1a8c3770656433c1a8838683a307440e781ac944b47147c78859104a1724530866b14c5288e512859714454a2e36a920195be1aba8e6cf6701d21a028d1c03f00f52c9658f93731649295652a8d8725de39e2898c2050a81417e36b8db695472a942a68aa29f2b3e5427681ff037e16ea56fc32d20bd2b265558adf0a962b22860c6d702d652cc2a280ef08b941de7d1837c9b3f037406f868094ab29546cf505f865e00e27dac6810d113ece6d8888c9f4b0c041454fa19f4226942ad8bd29f4315542a689a69e931ae47a44f9589da42ec07686809f1f1ae49b84f2580d23c927aac5ed0c1125a61be89691d5a3a2414a8da89e8350c44cf94ab185d3cf632188f29e2f10e452ec5eb0c11295614f82931b2525a653c8a5514e629745068969027a1aec7da4e8f86ee3bfa63dcdab1daa0a647584c53a5222eee36b850d065e1aba5d7ca150b2e285a596c58f0a0e00e40a3852895c72b8c5d74803940e200632089fe8f6f1edc53c8bfd0c8a31ea3dbcbd70f6e4dcc52e864318a5) (ReplayFast.packedGroup 6 0x288e05a93f488cf015c048446588ce36bc2328dbc942b05c42a28f950a8525a60b8836692a32b7c82f4919a96606de0db81349223116c434c6772705210633c8688804b028405180e101c644dc0124655a7da00e40a181bd0a1a19523dbc10b01851e6e2f584210c0d1be678b860c8d971aac35183648caf161451145b18c521aba2c6c22b22e5148e3358b18885f1b5431a41cb8f362d8a0e3ce8d1d263a5a053c1cb014e071c2c7842f09950d4636a85072401071e97781c7265e098c0539299086a10842f493ef0d664d841a8935516590d462c793eb029650420e3c0a70b1e254497784a3038e0cac78c80a7084210d41a88b2d004e36ca1a8c0a7086a108497784a3038e1acc9b093ef03960c8418c83511f46039c0758db125ea0df41198f8711c6398c6f484b51cc9128e2f682630c110d461958f1914560ed4420921c838f4bbc053858f27de072c0e383510c1a1b2c303826504c60b542f5944714560acc3db4351a7de4bbc0e386b326c2029c2c781cb084210d47d1941109460b54159835089470c641a882d704c629721a8c2b50f6e28aa0e3d45728aa36c47d98f3d1649029e0e3929906a2107c2c892ef265e09949f781cb0d664d8425182d5014624642639299083e029c2e584ad271215c4344838924be4382251d2ef06a21acc0e39299083e4cbc13285e927de16c21a8c1c725de072c1a89299265e099421c83ef0bd2475c13186b30de64ff4251868328e10d460e385e925324bbc997826508720fbc8eb826303961acc015803127fa0d44251c2d505660a249a9435186420b247e186350c661a9c33b858d1b71071e1a881c70b224bbc9f781cb0d664d84a0884a310d2148c37c82d48a470b248f6938489471acc9b0859105b218343048433083e1a8c72f80a709ca3d8c9c49301286248a4a1341c7838e4fbc1a8837d25de072c35986f326c2128c29182d50566195c434c1db03ae0494904465798ae3ed2291c26501220aec16492450d06148c05384e51e39148e2918f41157e2d149cd44a38d664d8416c860d1efe18245d386ab2856076c0dc9384838f1bbc346835125de128c1328263038e4fbc2c5941106321bbc3038b650bd6485452e45239d823bd47568dfd1b523c04172823d0cb240e2251c60d038f4bbc1a886ef27de072c0e382650872475c34683ef06320b245b289108767185c51c41c79efe2e9c2c2858b06fa0aec16b82d9249a0acc19080930766071c7a093e5171e3ab46d48e891c3604f414a8a0a838f49342c586ef038e074c62b94b887672dac4b441c78b16071c1c28383208a4f4c7078c6b142a533c5ce43518a464bbc0e5835105aa0acc359936116fa0b641328241249a028c1d9945527de195ca5d87b71456142c43481c1153e128c5d981d690d3308c43483f31d9a3a8c14d8ee296fb0d44579c6ef0d19288e3cf907700711b2e131826514450d4697786cb04c609941a883b328aa288e30386ab0bd63c6452e46cb8c1a0d461d9945525de4fbc0e586b31efe288c129826504c60b247a9924508723df48eb93610d960fbc182817705760d4454f8af3184646cca5d8bb910d2442c5be8b4f0c8a2872365c3b325de1acc51192451ea609949b093ef08720b2418c82bb03961bbc2c286ca96cb1a1427686808d971acc1a88c2302ee52ec43486cb07824e0407782052795288e97783b305764fbc0e586b305ae493451193610c121aac351915b0292015c0ec81c10706308c0bb865728da21a43654a159d0e37cc6d18a152719288e9f792ef03960b5c18c83b305761acc61191d70c121aac35185eb22b6052402b858b0b0a49340bb8ba3298a52ec4348b6514452e8e8608376971f301432f8c4096cb0e0c1e08a2583ee074a50acea3052a368a45fcc3d0cd6310237cce5f0d12172c85243b38766148e0e5859109964bbc0e593ef0d664d84291826304ca16440bb82bb0c0a107c2d882d501460acc926865729761edc515806d28ae23646d891330d95195e1bb945d06562e8a2d8d3610b220b2472f80a71ec64e249a5838a8a470b5c304860d01460ad492686a90d561a8c2f58657086647649b891bf00de17f41b38377079b1b5c0b5854487674bbc359936107664fbc0e583cd04ca098c9ae85230df20b5405182b3249a52ec45f81c1239617f40eb85b10d4e4c045d948bfa5de072c9f783b30d660f34132826326ba148c37c82d501464d8430385eb0cae4dc23dbc383078207dc0eb46f9a48a181ca5d86ab0bfa2e3a291c3b3079a4d74977826504a61acc9b082bb27de072c20186050872475c45783ef153e2d9416a924d2976148c57f8b4516d622fc3cd4523a49a52ec5bf840302ee1b7c428884f0ffa3d1477f8bd70a464dcc09b81d903b60e0c1048be514462e4c3db86f9142a1bdc5124b6584a605dc15d83051ea6491457994bb168a2f5c3db8b7f238a148c428884f10b604dc3fe8f450f9a076c9b9820916c94d76977826304ca1acc9f781cb06ee0cac36b915b28ba07045c782d5249a2e8e1c1946c971f3c6435993611b72181c0de85eb26e10f361d986b325de4d840bb82bb27de072c16b82d9249a0c14304860d0d5617ac20184390292015c0ec81db03820e0c104946d06ee2dfca628b4517ae1b7c428884f10b61ff47a287cd26e62d941e68b8e96cb0ddc1e686f88d97288c77143b3a5de)) (q (ReplayFast.packedGroup 6 0x150a308c69d0d361a7c22b85450c5e18d40b581690c2123f609b86b111f62c2447e8bf7027a26bc44a86ed209e1a1433b8bb2912b1bc437686b103b64abc0d681a502d605a41bb8685156e1a32361c6790d0d184633c92828aa7224c37886b30dda1ac430885530aa2152c4ed895318bd18464498515026e1bc4359869d0d361ac434f8895166225145f88947027a276c48e85450a7e054c101816b0c2218bc31a869989da0c0448786991766076a34cc10b0921184635886b316622de419486ed18da4f9413b86c31a4a0d143088698923b1ac435986f10d361bb434f845718da478462f891d0a8637ac9f28b7904ee348469481970b8216fc72d491d8d621acc3788947128a1bb429c93b923be244e37893b90dda4dac0ff8f5e912b224c09b86f10d6615343218555112a244c29c891d13522f8c11281db255e069248ec0731126155432186b30dda1ac435a845723da275c49d93fd0b5a3d7a489c6f10d661bb435886b51226115c2e891ec92271bc435986ed13522f8c11285d4912b1bc435986ed112a26a44a98be2912b1a7c34d853f112a1512487c06f026e1bc49f580f2912b080c03786f10d661bb42489317204e176c4e6892b01123d7a449c6b30d3a1a6c37686b10d6a1a7c4498895122630dc48786430c9a30cc5ea94112851225634e869b0dda1ac435a869f0c7e19243258c3d123a247ca178bda91271acc34e869b0dda1ac435a869f1126293444a8a530c8e18ec5188a4f285f115ca14c5450c5e14fc10184ed0cf203cca0dc68d02261242a08c6b30d6a2f5422b8c32a7fb1bc4376822f0bb54fd622d8540a7cf1b541b553e5a2e64eb43434f9f8d6a3e7a9efc2ff25810ff61fe857109594dc615a838c9d434dc4460495192a200e2592c4ed16493a1636785b90e1139fe0ff94609b4314244b945778b0615da6c6ce7f1b42363273fce7f05320a547424e7f9cfe0a7c7505161a2c20df2723c1e703d6391a6ccc2a105263662972c101054a4b9210ac5c304294f3e11f9182861b4c6c14f830ca79714041e653c18b2e4c7a8f4c11b03c247a281cc58f20711ede02887b6a72314046f547318a9a1cc29c6c9390b0e4dc60308526a6db04940948578a6d71bc40ea535d85d60a02726c09b013239329acc4df27814c4602183e909724c449a9c0f700f94d460f181070ead22fe33488bf0e0e31129a6ce831d163b541498eb09d073a0c15082971d3d3a0e741829b1cf127de5358a0b04ba27da9a5c25704b22cc253dca7b15ee095c54a4a7b84b6096453d4b8380aa2e0a466c947117209744665283a50603ca98dc04126354cd61528080a5ff010403d4e39a5fe062c0bf8e38a6630a3c14583551f6d419e272857325890c36833830ca6370a7c03c530d8e7620242af530987da135c2235303807a01ea97ac7ab10bd4b9616e8312a5bf1f643a552d780aa181c13552d3822207d41195109820e442290ec24705f20a22804c123201205d290cd3b300aa03747f65215a69a07d40ea520180a605428f6cc5b18661534636464f8c2a4b5c3ca88310c9d46fe8c584472367004400b826ea24711a489151ad8cc219ba8d5c3f1293146a627084d50b8d45ce180828ea26f05ac0d5513382024c2403e50e78cea18ba860c4cf09e941d62f784590c690ffe35485790af60ffca4c505f89ca129282cc6ad0d4e150a81cc5070a4d40d62868544a0270c7c2ac5003a1224a4c9e480c1084e0b6412080389ff7018c7be4f978c3218547774c718d823e5c7d44ad5a87e2b546384fdd8566083a7dac3e9009e00627d7c06520e93e1e258938a9ebb07bc9b44f3d89ba118a78bc4d707da1112766c5c103ca425a3adc03f0eb53ade0f7815e95e314642084aed86da4b92571c581272108460f18210926f040403e492992520daa46ec4af094d03ae36b80e711ba1b3c35380eb00e601bc2a085fd0b7524c62c294b6925b07041c4492987223e2a490c07100de4f7a108c0ff0422407403d49038aae40bc7d748eb8a9a2bb246ec0eb0d9e039c90a85bb0d362a1a468c6cf00e601bc28485b30a9122ae35586a306cd00ae9ac89370e22234457189370e2236c44758ecd15e203ac039807100da00ac455866512521acc9f389031cf64c0c37985851242129475b8497126123467668af1125a1aec36e8857105a24dc46886691262179c30e8e7b260523467668af1125a1aec36c86dd10b61f3446e871100e21a1c1828f1706ee234278bd41b258524de766892d0d762bc4038806f126e1b744278f451e2e24a433288ab242a164c56393410cd20e4494288dd278e4cd278bcdb111d601cc03693e71206197c4984ecd92621b4c974865d12513a5e8e090e09d2718ac7d24e8d89a24b7a744c2e3279d3a1e0bc936a94eb164c53a43b98e220ee2732c0c126d92a7e2c28a9e9cc708147ae4e1b81f64d42707c0f921cd2b4e2c28ad29be70ff49694de980d24c326dec711235536ce1778ffa9b5f01bc8d44da380d24c6a635c06720052f9603393309773186480992d4974711e4021807a82b305fc96f846d1ed2056400a800524310c7604c8fdc862f0c7418b80f2971f161c9524b7d80a602325b2c06108712d8e81a86dc8cf719ec8d64b2585ee489a1d7c3b1075e03ca58cd0590d0920e641c8bd90aae30b20bdce1b1b5205ec71c486390c64a6a52ec5971f51) (q (ReplayFast.packedGroup 6 0x93e9b586f103b61ac40d683770d661bb430f83e10e66093c31c47338d420b2c1c3461f8d62187c1bb468b87060b4231ccba514b62b6230fc3cf04a60e0c168820e8bbf04ec09b880b0b8305ac0d2458d859e09a2108cc8919ea084468745238c061a5419b434585324d621a1c13b026e202c0d2834302d61ad43598b5f0cba2d821a1c219027604dc40581ad034a20a42e0834500de1a7434d86a10d621ad434f833d06ee22541a18b1d02d214fc2c9861f0b1a2c7c5638669070e487431c85231635163637683e10d6a1acc58b8a010d3616dc38383170b1a177a30fc6b50d622c741c89341074e2c7a1a1c13b026e202c0d281ad043220a42e0834506861a7c34d853f0b261ac435a8a530d6630dc12d816906520cf444a837700de054c30f839118e20e9c622461f8d3e1a6c29f86b10d6a294c19e869d0d421bb41f085df070e487431c88bf187a09dc69645df8d6613b418b82691a2e171467a4343865204ec09b880b034a0cf435881ad06ee08640a986bd0dba2144427872f0f720d0c1c89475202608762ef86b30d6a08744f645df8d661ad4345434580de054c359869d0d361bb435886b50d3e24346178c29162a05a40b5853f06ee2d7419486bd24ae0d141a182711e3e0e4431c83e109da0c5c3328ac08b8320a409d8137101606940378153035a086435986ed0d621ad4221883302d205ac1bb88950b8230bc6148b1516ba1af419485df08b6495c1a183911f25177e6158f1f0bbe187c1a28733105d170668385c11ad920ce09d8137101614e40d24829827604dc40581a50dda1bc42ea85bd0a72202c09d81770432341c64f8d5f007e03fc238930d00f5202e09d81770432341c6a4819919ce359c74381e10e93401c3c09108866b1acc02a826b048209a49578f5305a90aa634d869f0a89087612d8ac28277086410e81871a0e087410c813b0aaa156c0c48187026e0aa4443880b0669163612c8a82866b1acc35a8c291496096c58a42a9843a086409d8555112615742ad8189030e05f444c81370d661ac435a8c9119060df41bc81f5055216345e98c2914962c5412d8c8904d212340b886b50d6630a422784532006198c5ff42a98d6208740c48c9106fa0f6c10c813b0aaa156c0c381370d661ad42c68c2914962c5412d8748827706240c3817d026e1ac435a882912762c7409d883305520cd23a4cc8904d2018c135803704824a4c21f43358de20cd40ed42a987861ad43588b1d0d6630dc529825b110e324464483d107b6324c3a481c520a632141548c8c8e93323c17086b30d6a1ac458e8c3714a6096c6448269057631fc07d80a91ffe1d22443d0f51a3920ce358837d19c233ec9698c90905304dc405c6b113961636115858d066b4324643421d84320cd4358813711321ad44e285190a2a261410e89d3133e1acc4ed896704b6221c34d869f121e277c2ef86031052202c48f891d0a7e25ec1be8c57106525ee4bd84ed250a083a4bdc2270d4220cc0798fdd2575247635086b108a635241be92bb044e3f74079421d8d62261435989db12ce096c44386f10dda247410e8c32923b1bc43768b631066458411585da90671acc35a8d3d1a1a09a49d5806304d600dc21f900308790cd610c86a10d621ad419a897927a225f428a930b130e263c2c985a112f620cc816433593920cd448e49e5862e530248ec6b50cba270a19ac55113920cd432e89ac866b272410c89e50a2a146419a890f12394d5637891dc93cb086437891dd0d6208ac4e5c37d1a91272610c86b30d421ad44e085150a9a273498589dd205a263c2c985a1106627224c7c6f10dda1742405c80b0d621acc4ed85df0dda4dac97b81af139615a492a872b0b2627949ec898ea0f741ec78b530b8de24a9219ac5df0d761b749bb8851066a20ac3014d658e864d6a682cd051aca3402941c7db0fa135962e085c51ac9477e260843ea30303f478b84b52301454e0f693689a53040c5d14d258de21bb410f8c338b5a17525b1c6f10dda16a42e84b378d7a2d8a595c5b722a52ade61b93dd18bd253e2a8894e935f2f8c9ee8bd492a71bb4342904f11261a6c34f8f5f01e613ac29f494f8aae30a24a5c8930aa5251e82785db0d1a16a491349458d661ad486b493b8d62153c09e8b2a923f1a6c34f81f903ea150a48ec54d0aaa273a47ec69b0d3e05a42a181f903492296194839518e1226609b86f127d522563508f1891271a6c34f930a8d331bb4342861189d612422a9c6f10dda52022a5cb250d09086635988930aa608642a8854d0aaa152c4ad89610c76243c4b1454b8de21bb44a981370de24fac3598899146a297c30894c88433154c44981370d661ac450588a714d6229409e89670a9629c431e8a3d04321a6434d86ed0d3e037c2298f5f0a7d1a6635888a5114e1bb482786ed12261a322a5c6b11126282c09e8967114a229c09b8611147a152c53282251129184609b86f10d3a1a6c34f84570a8a14fc317863502d21a622a9c8930aa618fc324864b11fa184448e890f8d361a7422b862f0d3e14fc276854504061bb433c941b121d247635889df027a2cda308c8930c7e192432588fd026e1a6c37686b10d3e413c342868d0c22253c4a582191226114c276853e92271bc45d980f3021e076a308c6ed0d0a1a749aa91930cee022430842198d361a7c0b482191226) (ReplayFast.packedGroup 6 0x7c1088b31063e0c8458e8ba502c6320c19e81770232009c01686ed0d0a2c9464e84d303de055c3b687f909ea03f40608c7e97a72cc418f8321003e2c745d281631906019c19e86b3275632240bb8119004e00b401986ed057632540278c9f0d0a17fc5928c9d03de055c3b287430f12434463f82cb191a026c11c872504c20f9c14b8c971d26322a5b1c19d193604ec6404b3184220c7c1908b6316612e96358837719212d8e00f814316392cc618f832115b2321c083801f163a05dc64e88610b861fd458fc78326cd2c767f68a8295b3009c01686a10dda1a7c7af820303fe04d24a2d03b09e90866190845f042208644a28d671aa2356c239888919312a16926924505ad251656c80250432084422f86f10d661bb435a832106321a146a88437128a2a142634ad98422359a10cc21908fa11fc6b54ac789c236d210cc21104323262541c6b106fa3242525c6b106ee35223a0c0370046498223dc74102b9086622f8321011e014c02b8a0308f6333c10c8d5288f7117c1088321011e014c501847b1ac5280e66b813b1ad50846108847708ea35aa108c45f14064abc10889451aae121464a494580ba2512108c21108d6121464b4a038dda1a1422f86f10d661a8435a8321149610dc50184c705ae4cec2738a8321292a16350807309d603cc541ce7f0489292e6ab84811aa5280e37886b30d6a10dc03184c713fb0fc421e49cb85d247fa4c2cfdb17ca24ee00a8444920f241c7458eb1052a36aa483c907053a0a5c6c349079cf20a8c6c948f7871a07f41c3421f843e1752470cb9318f5234e14b829d1b1d230e72a829d1af522b615182971af9226627f91cf0acd22466c68891130a2262450c9fd0d92289a448cd8d05420a8c14b8d90911f044c444c057011d0096017801d01ae038c4e586d9111e224401282bb064a2224450828b117e099c1bb8e829113009445682bb003a00bc5014025911e224444488c30062007447094c70049230e04f80a3285a038c07088bf283e49ec1c883c1060a531c461910b11a5222600e802f04ce2222451c8f713da241a448d049127622b2447c9cb0c8622b44518641111e27b432f8890915b22b493e8a4a94b7162c8f04a4b8cba199445b497b8dde131a456c8ad149641244bd4a4b917e272c44e801d005e09ac36c80e301ae0a241bb934d24ce0c924bdd251041d250e331865f128523c635486a521cd22b68ac80e101ae23c44bd82329113272c44486490c8622b499788b091e3196c4e58a4b11e21934323889c91e3272c4788649111d292e32d801d1496035c7f69192949749dc4e54a0384ce4cba500c42922ad27b6052809f084a13124efc7110d09272e37189551396197c48549cb814a027c94049c985ce31aa4e2c09f014206740eb499f80620074012498f807a19449a988310e7d261614e82a5054639da4bdd049041d259e3a290151e2d24ee00e80a3005e02841c682670d56182248fcff50369247635393a6921f372c2ff8dd6906f028c05083b7106d22fe05180a1225122666c28d82910f038c0728680906703f425a84f48ea701ac07e8752905f405422348298fca4d42405c64904b6503c81647a785960bd41c681fd01e51636359858c8423327c1088d668c3f150c2748544866b13ac857421188da357a09dc8930432352419a861f042204dc34d869f0276247c2a284530f4d180e41593150d2a180a399c4530a890d0e1e890e08277084409d81a10e66187c0bb82190d62327c6738d39007e046c080880a866b187c1a182110276086434d86b10d6a1a7c4498aff123e15142a184e9066a06844148c9e8f4f1bc408a93eb0f4d20a601f82190276084430f88930d620d0c35a8aff123e1a6c34f85430a8a13a419a873302ee339c08d8d670206202e03d87350ec6454c0ad8d4d067a0f441bb47a78d361a84358922907b642347b347338c3e0d0c108813b04321a6c35886b50d3e117c6d88aff123e15142a184e9066a068464f84831acd1a2e08d815a866b04dc0d48111255e0cd40478d0d003a015c69e851927e20872246c5390919187e108813b032e08646a445df89a2112a1a1c211044a04ea127c6bd0f4e51d2108d355027604dc40581a502d604ec09b880b034a225435881ad06ee0d0c12782110c3e1ad457f851900de086437886b30d16327c2ef81db26d6469405d8a0303f60a7c229844f062e10fc69b468b8d62093c35a8aff1016124230fc6b30d62187c2a68b3114160964545461f8d660d165018b2704b22a12108c13b026e202c0d282190d6605ac30f9355027604dc40581a5035a0d0c0bb83450a3222543588377026e1bc435986b503b64dac8d280b50176084401f8c951912443421f43458d62093c35a8aff027604dc40581ad06ee0f0c1a18519034a05dc10c86f1193e00fc1a281da8bbf14e468243458d661ad48d280bb0a72113c21f8344849f0d0c28c813b026e202c0d281ad02ee086437886b30d621ad409f85df06ee22541e181db26d64d541278733234a02d405d82110a720d141f7843e868b1acc6888d5519fe3254167826b03ca34dc11f904b0532348a108c06f0d661a6c376869f0a7e08446888cff192a353c82982cf04d603fc69883e11a6e08fc23882dd224e348c1a28d5884230f0c35986b5087e10dc01b845f04d608441e7868a8e671acc30fc2691a39)))) (q (q (ReplayFast.packedGroup 6 0x4ec6998ce5013608e408d8a6702ae1d9439283e50d661ad405d80c1087e354c1f383e91aba4d1c6b040598ef630cc3bd81610d6a0c7c09080590673280c12fc13b1a8904863a08c4502ee33ec07f87410ef60b2c697823900820c1415d80790e6a1cdc3cc87710f12097c6478137039233c49e681df20960f1c3e4872f067204840d84c8f80ea06b263dc21900fd24966778cdf19f203fc85a477b8e82010418f8219124a040c3bd807b0e6a1d8c6478cab18f6328409d8cb698f71ac41bb833d18f6064c8238ca318e23292647c2190ef6326a638c1e102b91dee492810304321d0402086b1063e0aec0bb837d0ef631ea622c2a31a91249610c8c708ef7352415191f526a51d0610c8c8f0206311449282c90e821acc92d877b06320c7c64b8c7b02ee329c6548caf17461cfc3fc84f5099a134c2688cb926be489a654cc970dda1a1462289250d66018c135823f1952323c37886b505921d0421f84c700520c7c63d81770206496c3bd83210632139c65d90af0c3e48a414e8ca303ba4cac6564ca78d661ad42578ca700c610fa653c4af02ee040c65784b1174632cc39a8ca71963139c2534ca78fb632f49a384d5224232c264ec0f724a5323e10c8c8e992f0c7c0b08925192e326e15d884a992f1ac435a817706fa482450181891a89323e6228c7198e232d263dc6b106fa32aa638c31f05761ac4425817706fa350a492cc45063e0aec65382191249315e358943a988b1dec619c2cb0d4207141c64bd38dda1a1258ec4b1192a19643f887e909351dee18c831f0ef603fc07b8cf5206e32923bdc2191866058435986b506320c7c15d877b1a2e354468090370592018c6228cb50e824c4c929477b9866058418f82bb0ef62c745e98cff18ae32ba5e9c2c90e821acc35886b5063e0aec031843f095e31c46528bd324a531c6359806304d608fc01482c902c20c7c62286b30d6a1d0421f84af0de20aec0eb884b195231c43f9901b01020a7465d4c7190c213d465c84cd03fe187a58ecca7124b31c4425477b98661acc35a82cf1a2201743bd83f123bd1dee61982cf1a2201741658d0b01360c7c67a8c7100ca1bc435986b50d3e0c6468a84cf18f601ec002803f198a07240608ceb0af63f9c492843f03be343c8ee83ef163a1dec3ab81b505d2159468f939d1a352c7668987e50ff241fc430860f1a360a2c9ce8b1c98f7133c39f87f9272a3462619c319063e0aec2018043186631ec1678d1708f231c403d901b0e7e1fcc6478c951a29323e18f82cf18e2345c3fc88611a36139464793c90951323e2b98c8f19d531c63588c70991f077c03d873b0f06442468c4c7b85760c7c18c8c330086100c0b086f1099631ec65a8ca708f20b24622874100f61cfc3fc88611972323c2768c95196612942b981d6992b12c48604c8f997a1354a4c84f5096232ca63dc161063e0aec10c80430d62315c68b90d10e8a406c03d8c7182ee50ea62bc84b188b1ad40bb81852412280a619c0430d6233d4680903708f232948688745203601ec5e9c17706fa33ea5e8c6f717a12c7668e8d1f1a263424176829d26b1249635986b5004242b248fc2ed053a424a30fc6b30642424484a809f24b90586358831f0c3e05840a1837c887b28c42a68a3482c3187c0b0843d01fe03dc67d81cd195510f6013802d123e424430f812502c21acc9d58d0d00821bc43508321063e0aec21e81d705960e3221ec035003e050c26686b30d6a07341198cab0b7a02a46a1874b0ff213e422f8479087a34f248fc1610d664eac68680410c3e048c6708027005a00cc34d86a106320aec077891f02fe33ec91481cd06ca34ec655828901ee02a46908745052a0cfc3c79392923f03bc30f812319c2049467881e70d664eac686816100ca046401a801f004e00b401986f10d3e0c6449282052452351c2bc8cf101321bc435986b503ae0b2c0608d2f087e129411c8d3d1a823ed42b2891e924b338434d86a106ca34ec1448d21052a08dc820461f863e1ac4492837d0c3e351256cce930d09249656c86a10d3e1bc44924ad982ca1a7c013802d21221a6c376832115b242643424a67867a033c06281ed229e352c1a68d2691fb1ac49ea461f82c201d4013802d0d361a7c18f813b140623f40b2861f2121280e358837d1995154e0819140842304ec66541618642007c108808f063e2c74013802d0d3a1a6c37683190d0a154c33b80f3250e1bb434281610d361a7c31585448aa70c7c18c8321003e2c7410880330d361a8414585531496058c1b391391405154e18c803305161bb418f8321003e2c7434286b32756009c016869b0d421a7c2a98a671a12185c68984eb01e62cc60b48e7f0a85299e18f831900660a2c2a98321003e2c741088a6717a6023c359869b0d421ad424590b316620d9c89c8c330c2e349c61ec13b198d30ce6ae813b19a12f4e35883771a7e185c6904a6780660a2c376868502ee009c016869b0d3e13ac07981690a86081456c81ff21fe33846908d3b19e208dc14b90408aa70c64019828b0dda0c7c190801f163a0844342808f0d664eac013802d0d361a7c5e984eb091203cc2a981690a862b6487f8d0d1a7a17fc5334bd38642007c108808f0d661ad424590b305522cc600f808b204e4692533c6b30d621ad453391ed052e349a108cc990d6a1acc5e990b3095e) (ReplayFast.packedGroup 6 0x37840f781e51b8a372406e802517664e1c6e94b638006003c7e94ad9813a133c8494a859b8a485c843485580ee374a373c29f1b950c46171810909a201ac23586e710aa3a24152829b054235c46e98dcd1b96427c7fb8dc91baa078c18891eb07ca00441f6937d0e9a376c2e184af29323782188c6e710aa3a241508dcb054a35c46e9909f1b920a6c6e68ff71baa078c08482e306220aec268806b202a1f7c04d8f891b9d215642a82a505360a846b88dd31b9a372c84f8ff71b920f146ea485585c60424373830f0c2611ac268844b0fc620748d646e78c2611ac26887a90ce3405422545d99bbe11bc6f143d19ba606646b881b388e2377a03bc0771b9243140cb8035023204b409585d91b8e37440f581e91bc237547bb83d10dce37646ef90e101be044490889f508d237946b886f50b5616cca158591094a376c78b87dd0fc640543b9881d0fe606cc33884971ec101de0ef81e503c6371c6f08dd527a605dc0cc85391ae2377c6ec847100ee405480d92dc80ef14cc29d8ca10f5201dc9ef8dcc80ef14e41c18dcf1bb24f4c0cc8d711bbe11c40bb80771bca43841e183cf1ba20a64189407780ee48e4004916e80ef137c30c823d01360bb4037806919422ee42238299052a1f743f190150fca37446e58fcd0e7e215419e80770fbe17640bb819722e201ec6e48dd70076077c0f281e31b8e37846ea80a1025614ec2998f650702433c01c407781fe01dc6e492e3023243122ecd3d31b8e077c0f48dc91baa04542ec8f2094cf0bbc26a845d0a72183c6f08ddf0dee07c4339922d103220ea50bc1991ba50ab615e82ac937f403c82d9206924b3d047d0944d0aba155c4df416182c218ac18084eb124a0efc3404a038aaa156c61449c987261a024e2c5310a6e3eda492c62b22e521a67338d7f030638ba0ddc5b503751e7607f90108eef1ddc9e647898b7e00fc26985528ef72b7c8f1461f82e6170636b8542837716140dd43938e223a12154c591098508461088e2509723772108c4bd0962376a0b0c62b060213ac0b087110d01066e08190f719290586180862b09d63a14340413b820e019c0c085c5090213e43f987ef0fea401c3f387831fe60e4c99e40a981fa12d426789450151016618f8059024204ec5418c8716c60164648813b82c20484358831f03360df40d08cc30276340a0cdcd450422058609081610d6a0c8487f9201033633ea090c05902c21ac435a8321063e048419e8377174a01b4154805324020644047817719c2117c47e81e11a86041c2e291090f0a1fe4430821909f213ec6a38d3f099a133c257861f1a820ce62da854685530c7c3588121067a0ddc665813b11f904860b0831f0b820ce409086b524020aa2090c5c106720c84090808b0e9308446a2474188aa21a2090c2090b820ce409086a1034e014c3a082cb1e251d0612f86f10d361a8416b81d7243a0e0c1b243398412016418f8a83067206aa2e0c12104120164359869b0dda1ac434f831f06fa0ddc1a9834d02ee170464181a519264f3c6448741150a0a1456c85448e830aec1658c8d039208e43c48c848b8344e4090831f0d620ddc1a985c1197e078466a837d02ee334c3a4815c8b8344e4358831f02420ddc1a68353057604ec67285c11a96212416582cf0eca34cc68c8ffd04724f3212fc6b32155048602c81211916349c690913918790486090825f06730c7c02c8a8302d62e9212fc12106420c7c04582a90332332c090831f0642022c154819904bd0aa6358837d0671048609082a8843313442e2846909f1048609080590de21a6c35086b106420c7c15d807304320df41bb836b0ef6320c63f917919022714376869f0e821a123bdc6a10d360c7c358812104320ddc1b5837d22720aec2e0813b0dda01cc34f83210d0a335c0128741a24e37aa2e0ccb719ca45e466a421984120164378869b0d420c8418f82bb06ce2e946558ce122f2332c029808f1a8a47742448d43099634f42e284bd16a9048610486f10d361a8418f82cf055204841b38a4b1a1a0a5c8ee8d45142e17146a141218d421a6c37686b1063e0ddc1b5868500b20b3c09086b1063e0df40bb8073059613ac30f81fd0432320c6468c9f190a0a5c86f4219a2724daa090cc892272346409d8cc480b3048407f8059063e1ac41bb85c1069e0d3419e837d02ee1dec165874104324bfc39a87631fde1e748a780cf052a3f2c0ae8cde8f3b33744249061198e0724676412180b20c7c35883770b820d34090833d06fa05dc3bd82cb0e82010467c8cf7052a3f2c7f7873518f51706090831f0d6201641bb833d06fa05dc3bd82cb0e82010403a85c1139206940e4879d124a0a8c69a479d8ef601d4358831f00b20df4090874105960ddc2e089c9034a072419e8177057608e450180ff0f39280e67e8cd90f1233a23cec77b00ea1ac418f805906fa04843a082cb06ee17044e481a503920cf40bb80410f3a338c67990b5054635323c4c7891fe51e763a082390d620c7c02c837d02ee010415d93cd0f3a406c10c807a93930cf40bb819306a6330c6648ccd198e03fc173914e8b83048418f86b100b20ddc1be8075026e17020cec09b1391048602c86b1063e0df40cb819d02ee1dec0908cbf038a434c66047898eca3ff49e6412180b21ac418f837d032e0ddc19e81770ef60b2c3a0804100ca)) (q (ReplayFast.packedGroup 6 0xbcc145833d1bbe193c6e48ddd1076115c6ec483b820e31c440dc2190ff21db209dcdc50c9e372467881131bc60094038805500ae243c5108dd71ba60d341a48dd51bba11dc09d80871bbe17145f185d30e3a39fc7af413b8c9e044c17980931bba37246f1802500e2377c24585c5030218ac22a89cd10fe379407985d309aa07fc09d8dc68eef32dc1518dcb1ba60d4c7e14767822a42ba231c4d10fe6405423146c787da111a327c64f19663762327c3351bc6193c6e981a1213e372c1508dd11e2a0f6c1aa91548c9f193c19a8ca90ecd193e6f1833500da04443278de103f2009427480f306024234344464f9b8a1ddc363860f066a33cc6ea8de50dee07b46ef883b1036193a41dc335249a373c3bb8de509c233cc6ea86f7103a20ec27189cb1bb520ee3e183350eee37946798dd5009e0a3419e90728eef0cd4275804f1d251b1e6f2833519e637546e281ed1bbe138419a8cf31baa1bdc177867310762064327d22d1bb90cd66e68de302220cd46f286c71ba232d485b80931fda372c22f8057052e193a363ccb5196637646f1829b0222024c87a845f0912372c327c90f0c9d0cd66e68de302220cd46598dd90d8e32d404990f50912243c30682d2866b0bdc6e68de3004a044465c877707b60f541b0833517811dde65c833d00da378c01282f702223e6c15d8cb31bb213ac3639229199242bc6e78dd503e6371411e8776997301b46f1802505ee1d9c6e28cb91f360aec6598dd909d61b1c9148cc91b9e37540f9823d067e1dde3bb8dc6978301b41b09027003a2c945e04cf39ba60bfc1a692e11ead332e889815c991f117c23f845d07de375a363c4eb022201b4051929d05fa375407990af05d607cc6e28dc7067e403c3b58fcd0d8e08dc665827a94cf009430b86151bb243ac6f246c7991e372a2d0cde509aa042430782db01e2115c3638dc500ce07b41418dcd05f2373c91f881d0cde19cc32c86f71bb637842d08f72850707b4033833f14ce1f7c800878f00260a0a533c00d001e41aa363c45914cd168629c85a11b8a15cc6e381e723ee1fb42b18ddf0d8e24940bb90fc99e307840f18cef9b8a0d6c6ea4ceb8c5637646f180f501be036c06e80d719d635c40888cc91bba37246e882dd057a0a8418787ad0ff208646ef4ceb8c5637646f180f5008211cc151807d0e6a1cf467587ab1ba20b7415e830e99d7377467584d109aa37643158de499d73774020860f19d6483c6ec4ceb822a372407a8065013618ac6f282e91b6a1f9c6e281e5177133a66ee84d109a62ee46ec4ce5822635c408a8dc91bba03d406e8ce51b9a33ac674828a99db3f5482e4ceb81ea044c6b88ddd022a37246728dcd01ba33b46ec8ceb051533b608a8dc9022635c46ee80f502b133ae07a81131ae2377408a8dc919ca373401b817f03c2019406f8ca108ba117c4e28ddf25fe37842e287350e76406c3b188150f06330c0ae859d267a375419e86f5078627d2674cca109a2134c6ec89c51bc1339604d817f03c20b9414a914f1b6a4cac19e84d309aa374c6ea8de11bca338e1e790e099c305dc0bf8cdf82ea371266ecdc91bbe06942e285391bc2134c0f2859c855b0b74156478783de07ac0f28dc51b8e37248b687871ae133663ed8c9b1e9a3cec6ec860f0366112a66ac30501ea117c104811719a202246e28dd3069e4e1c90e8dc71b9a02640ef806905be2ee4669c4d320dd33460898dd112be378c14d82a11b9a333e6e98ff71b95257e0888dc91bba044c0448ddf03021714861895e999b18546f14ccb852e378a5bac7f30fde401c5ba4cc980da044c0794cc783c60b843f34cc381360b9c3ef4197832e374a660d0cf23e532fe6e983531b89329e22388138c2e378a3c3ccad1ba2042414f804100fa1cd43ed87871b9a31ec6534787995a3744084829f008201f439e87ab0e6a1f6c3c3860f1026329e6f284e71e2e376a409cdd1053e0424171924d061e0af46e74787a0fe376c2738ca71bc916be08892111ae232b414f8041196d0986123823f05ad013e017823f1b9627bc1238021011e378c12584890c16243c169908d1bae013c6e7823510260aec13087870f3216bc0fb93cd1ba916be6ee8ddf1b9217142d78a5e902708fc12380211b9627bc0478de304961224305890f05a60bcc192816110250b4e6e78dcb1ba20b4c15e8cbe93df091c12981110226374416989ee997f0a844f849ef848e373c15e8ddf1bba37242e28ca1138a174c6f182a113dd32f60fb938499730f6c6e94cb7820601f2659c111088632cc2458093196b06846e94cb380ae3d5c6e94caf821213e2656c4691bbd32ae15e90bc99530d4c6e94ca788da329626f844a994752340474c9b869a374a64bc4891111324e04d9344991f427c6e94c8d8536378a645c3111bc5321633887f29903186426f90150f1e111c00b92d498f70424176829908da4d62622c0251bc530f62b98f7291bb185414d872d0f2a1f1461e865911ba376a61ed117174b13546ee4b638136026448bcdcf0706371a137c2df00d209bc7e48235047a0aec48b8dce923f18545b1891e91bb0a6c30a80d103ba37741888dd900e6138c1fb8f73187a37545d291fd1b9e1cb43ca87f911ba534a61ec1f103d237842b98dc6974b37741888dd909c601cc5d28dc703ce07ac619cdc5177314e46f04ba58ae6) (q (ReplayFast.packedGroup 6 0x37143278dc9197306046ef416181b600840b087c38f863fb20b0ccb91ae237140bf816099cb1d943b68ffd0fca339411a823f048e372c6e793cd05760af491d8dd099cb0a2c749860f1bb2378c26e847308951dae6e481f71baa07e46f081f31b8e03b465c828b051211bc307833d1bca3fcc3b5881d1b6532e66e481f703e60924123838e96db47dc80c47c382ee3714103833d0c9e372401481dd01de069c1a68dd50f86013c2378de502760bbc6e88105078a0c4c89a87a88f87193c0d381771b8a081c19e8dc918e21d943b98541040e0d340ff91f703fe371c8958dd4840f193c10381ff03a5081e01480ed0512036c0108fed01de013c0b485408053036c07680291b8a1f0c1038b6d0512008450bca171fd92db60148cbe8f8700a46e280db01da05dc3e18d711fda008465482888f8700a46e280ed1ba62f041a993b2805300a43e18d71121e081a014c0db01da0a24010823f005205dc7f68bc11ae100a690e8dcf013603b41448021051e019c06d82070c9e023c6e4845f16da18ac0148de51bbe37746ea82e909aa041c2e2913d26a12db607682890042036c103808f08be193c6e4921d1b9e026c147860f03ba37646ee810709a2112c4c287e105ce3da46ea901903fa47da3e1c7c301b60a1419e81530c9e37246f1813b1ba20a846e5805521463fb413581770bd2377c96b84891bb220ec6ee47c381b603b491e828b051e372c0108fed1bc60a846e98dd106da098419242079bc635c40ee80ed19422db41518de11b96374c9d98353069a0d2419e83551b8a37541038dc903e6371c8fb8ff30eca1dac3b987c3257a06d48398ddb0ac650546f24b6d840608140fc8dc5040e3722237c0ed0516378c7498dd905120cf430781dd1bbe11bc5b681671b8a05743b687e5089632d62688ddc96db3a4c6ec80ed0516378c6ef846f05120cf430780db196a2db46f0820303f237146e4820718e23fb43b680570fca4e7c6eb4b6d9d263764076828909ba2db40b98dc4996b080489841619ae2077411f8dcb00822f040b08dd503ee08040fe8dc91b8a47dc07f909c82c3091c124839102c237240f9838e82c3091c6e782e7072235c411f8bc10136372c020806503ba03fc7fc81611bc2378c10182071b89058626e81611bb12f066e582a31bc52db60ee80ed05160a24749860f067a37646f1815d08de2b1e3b687e50895299e6ef890f1ae2193c6e481811b8a07ec0e9490f861a37240fa9216861b062c6ef42d38cd20cf406d80ed05124874147823f1b9e372c04d82e9061a243c1698d70861b0cf4076828904960a3c33480ef061a013c9c1475183ba0bbc26f8be5200a026c0088dcf089a0ff6307924c861b378c103cd7101fe03b41038de5061a0ff41518dcb27664914563833d0c1e376423987511bc207fc6e390610eda3da43f2873b00f600244228ddc87fb0c341038de51ae203fc6ea81dd01de03b40328ca114ce0cf47e18dcb008245cc144921d00f2183c314862b1b9e406c7db8dd9198645fc26e8ddb07fa3782533cd7101fe07745338dcb008233b403c4a67840e37946b880ff158e376423987510102378439a81ff0ec622a68308dc6861b35c407f8dd503ba03b46e882e1078a0a94186833d21f6402a186cd711baa0f1417080ff2766372c18682bb057a373c12382b8840f35c407f8dd503ba03b453382071b8e07fc6f086f7115237441528bc110be0cf43d493b320364c6c6e548a99ae203fc1038dc703fe37842708a6703ba03b407380e100ca328445482a31b96374c11f93b30ea2491419e83550692376431286af026633046eb906524922db439a48a99bc21384454833d1f86372c6da8cb3a43a026c6e748a99baa378437b84e10cd203fc0ee900b103a36cc307918d248a22a46da8dca978303fc1e282a521720e72563c0ed0c5648f23a8c0ff09ba05646ee420794ce07746b88099040e376430984df08e61ca43a882a3047e372a103c20902a606bc1038ca1138a299c6b88ba50ea3047c04c81dd01da1d42533c0ef01b603b40738d71018e0ba417782e31b9e37546e88247253a08040fe8dc91b8a371c0bf8a671b96010415190b5067a0a22533c3b51f852376039802501e647f417f82f51b9e37346e8809b047a299c08092db11ba19ce2428ddc8b330bb414e84cd09d2138c3398de11bba376c242810315b2166427c4029994218ac3168de505a6378c7db8d71005214d46e24029847e372c02082a3048e373c174809b05fe00bc014890f01e613342748de11bba07bc24289cb82063eba487c1f7040a37245638de085a7091c11f82ff0be200bc010864f1fda023c4e58dd908aa12246f1914b0c16243c0d3826122920b4a4e5c5f108864e0a1d9c2e91bca0b746e88ceb19c901d619e807500d6134408189cb0e6a406c3ed8fef17820ecc6e2827f1b9a0d349268dd510fe373a13fc473053a185c13f43b380ea272c39a87db178211cc22183531b9a124414e83b2939711b40818177266a020497f8dd1053a372c6e6823f1f860d4c4e58dc4978313446b8860f20f1288690e8dce9397040c179846b004a01c40bb84d1067a0d341aa83490516375430781ed22e2375c4e58dcb25fe1cd43ed8763108a00540ab49cb83da3284660806304ce0464164819d1b9d21fe0f68cc282773714179828b0276044c0478fed02ee) (ReplayFast.packedGroup 6 0x13345b68dd50572111c6e9834f00ed111e2238ca789ca0912223c12b1b8e026415c84cd1392373403490a11fea329c6f287df202a04646ed92bd1bc213a46ec861907da17642234ca7823213b42738ca71bc1332e0da84d70ac612b46ed4cb980520a6c14e8dd1199235c2653d2bd1bb5311625684a70b0615e25f2c5391bb12f160b68ddc96db04ac1c8812d0711299e096812b09c2137c6f08f771bb1272665489c890ab189431686ae8e5332842d88de509be183c04c8de308e6215439449c980660a2215cc2b905b600cc14482b9139237941778cf282bf057c7b58f16909b21346e249c9805a0b6c01382b9006a007c0198ca127da143414585b18c4616c215cc2db004e00b401980291b9a0b7c1728dd11b9e272484882b8939337341768de509ce376c2758dd907da13b46f08ddd05ca373c1758dd501a604641c18dc7257a1dd480a8cad194d24de06781f100ee0d3c6ea491f8ff232ba48bcd71090616fc48b8dd11bc605b448f92ff0102372c14e92451b99247e269816d227d245e6b884830b7e134c0b68de3266a243e8368cae90bb079466945998c2a0bb414e827d0f2a1fe43e28598827707b480d806702da330c6e787350fb6054c00680150fce0bac1708dcd1ba204ec6b8924d0c1e18ac4228dd88277091c09d921c8f8707b40bf876919da1dae0b6804f00f51da60f6806702da000c00480050082055c6e5876d200e49143f2860f108a37643158de50b6b135417787de89f70a6449b43f9888e40541e9c7f310c10e7627984af055e151a19cc45f0b8a05b427d84af268d0cd6275802905ee311466442af8ac6166a141c0ff031601ea0fdc60f089507ce17482ae82c32f9422240839bc6020c1fb8ddb07de375c1f28ddd098a08442678ddd08ee05b43278dc91bbe17145e384f30fe61f549c58dcb1ea6430a041c4e90c9e37247ca85391bbe37140418dcd0c5637946f1802503e6377426a816083e700a416d82e303f505860f0806702da17142408b7509f1020e6f180831bba13a43278dc9005200940b081f305b60b7c0fdccc91ba107ce7ca860f0a7237140f081dd1baa05b4649831d122d020e6ee864f1b9214e46e281e10a623e54307806d1942034c26a84cf1bca376c31380a51bc605840ee8dd5224e332c19e90e11ba60f4c9f6883f01060de20eec33f0ed24d720b0c2970536372c7a98dd0805305846b8802908be377406d8ddf111211d46eb41618052032e6ee804f890a378a014cddf005237346ee804f09a637841028dd5040637140fc8dc903fe47dc0b08dd9099e376c0b685c5030245943b687f909f612bc19c404f9bba07740f98dc9009e375410081fd040a37148fb8de1197240643b687f910c1013e6ee816d009e032c0f98dc90052373403481dd05d607ec6e2820319a637820fdc0291b9a37740b682eb0505032e6ee816d0052373404c80cb1b8e07ec0fe8dc5050637520f9cddd02da013c0148dcd03ba0cd40f981f71ae2371c6ea809905d6424c13ac29d1bc505b6081810702d9013e30781611bb237740148dcd01de03b40278d710c9e372413a84891bc6375c6ef86150b8a37943b581611bb237740148dcd00d207741ce83f921421f9c40c87ef09e612bc2a385630b6a166c6f043f982c237641fb80291b9a0bac6ea81fd040a48da1cecddd0052373403481dd01da376c10883e909e61fcc3f787d50fce3e1c17282df1b96373c6e8827984820b2415c42758c9e37240b08dd91bba00a46e680ef01b61174491802307de0fe46ed84c5011a027490d817702d237146d18dd503fa08146e3857d1bc215945e2404f873a00a46e682eb04f209d46ea891f16da013a1cec0291b9a377c4878de3053a0e7400187c28ed702646e381fd139105863b581609037118489041619bba05846e281f51b92080c6f085c31bbe174c533846902d2269a3b5cddd02c237140fd8dc7013207740148dcd00d207d46e481070402375417582031bc2117c66941619bbe377426880291b9a05846e4833503e607dc6b88dc71baa040c42e41619bba041c40d81810052373463881610ed52db67ea8080923f07dc1008dc902fe37121cec0291b9a0a741ce8de1090e020439a901b0ec648c40b08dd48f87243c0148dcd00d207747fc80991b8e07ec0fe87c291530a74176891e873b00a46e681dd040608140fc8dc5073a37523e1ca851ba91dae19f8dd48ea344bc256439da74a3722103c105020205b66e4864f1ae105860ee820103fa2db46e2404f83ee08040fe8dc911523712014c04f005235c465482068053243c0b0804f03ea372407f8065040637841008dd50052077403c901b02da48746e78cc305a7134c6ee416d9952013a0b0c04f01da039c0708ca10082010c6e58dd7047e0a2c14486d506b205b4660404f805237140b08de5009e35c4672890f05a61daa027c04f1bb233ac3a8404f840e058401480ef01da013c145813b0daa18946e88dd31bca0b8c3278dc9067a00a40ee8ca1069a0d246ea86af078a217c3d287bf073a1bdc2988de08ea3081c19e864f1b9205846f28dc50f8604ec6e881050ea233ce64d8dd48f87036c01087c299cb371401481dd1ae2243c3b580ff1bbe48bc7b4873b010211be2438de282c337140768161051211bc19e8ceb1ae205fc6e48dd303e607e40fb91f71bc237546728eb699d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaec19e8cd51f1a27d422e837f294d05860418de30672379419a8dd1130a377406e82070c9e372402a923d1b9a01a416f829b08ee1fdc3d5885f02c237546e281e119a2248c0488ddb02ee133c5ba44778106378c19c8de5066a37444c28ddd040e13ac3278dc908ee117422f895f10c230ca041cde30672379419a8dd11bba081c012806d00ee183c3158dcd05be0a6c04187a90f5a1e3c3fc827d046a08dc6e58055007211de1f783f71bae376c23b8c9481070ce46f283351ba2378c3158dcd053637743278dc902c237146ef85c50105261619c8de509d6378c012806d005226140794c818f1e1ea442f49858c9e372419c8de5060637540f182fd1b9e026c19a8dd11bc60c046e6829b00d20b6c1038ddd10be1ea43d2878f0fce3f2c269833f18650ce632786690d0a1bbc0ed41618c9e372403b885f1baa374c0cc9020819b0b7c268846b0c2e32bc3f990150f1e446a041c0cd0c9e37240f082df00d2378c103802500da12046698de10106257c0b084d5099e37946ed91270672375497a87f682c30b7c0348f50819b193c6e481e105be01a41038de3019a377c240818116ea32ba008c4d103c206042348161002226120b0c18108d205825f2c4e705ee33225dcc64f1b9217146ef416183c205825b6c4d108c243ca3a8c64f1b9213442768de1195a170c65740079bb2373416f806b02da13346458de509ce13b46ed8de1013a0fb46568feb00ee00a40f281ef1b9237143278d711e2e1f8c3f28fcd0e7e020400381770ea11e1e1828de509ce376c2768de1195a0fb404e806b02da133411f82471b96373c16e8feb14ce1e1a542cdd1040e13ac2718de51bb60a2c11f82471b96373c1508f2e94cf07bc0f88cee938b0ae46f084d302da49146e580411bc61214151807d0e7e1fe427c85bf1bbd0ae601484e905720bcc45492a08573377c2418ca11ba214e44e28dc5242e0ae439a8763051a0a2c19e82ff02ba07b46ea4a17805222a484649c982fe32fa454d3ad022a37246ee87c39ba60cf41a9834d1b8a1f0c6ea478d808203d4141807d1b920a7c08a8dd08eab0a6416f820700ee00a480d878f01020a040bb92170ea30cf40ba42f1840e13e20eecdc503da2a120cbcd71040e374417b82f305e237946e68dcf0c2a0a7439687950fca065c6ec84732471065e6b882071ba20bcc6e6829d05ee379430a82f11b9e1cb43c887c105ea375407f8dc903ba065c394c077005205d429c833d20e637820eecdc5242e081c6e882f31b9a0bd46ea829d05ee379430a80c503b915be179856e8b3f1f6c78b407780ee06f46e3444d9026462c8d9844c80ef00b40138077035e00d400f93ed280d15be64d82888337010c0b6819b09ea376c25792b689f70e0c6e7438f82fe3722041c64f010606046e440cb8196375a15cc207266a378a003c00700f90a0614c84fb000f001c13d426f822a37246f1817f19721e4a0d9c4e909c637842b28dda825f35c4065d1751bc501de15c8119006a04ac6e3809900ee09bc0658de505ee0c046e88dcd040e01a40978dd90a72378491b8ddb257a13647f4412f80ee032c6f283011b9a04bc17e8dcf047a0ae400f80dd05ee37440d9881304f906ce14c8a171ae104be03b80cb1bca0c046e680690256371c17b8dd1040e09bc07880990572046401a878d0f1e1dcc66587de819701dc0658dd102560bd4178812d071d032e097812d006632840658dcd0366376442a8171051906ce0658dcd040e06cc6b882811ba604ac6e3812d025e0ae401983530e520a32140c2a51bc506ce03b80dd003e285a065cc8d040e09bc03b812b1b8e026415c81b31bc213840658d71199a193c6e48069040e1d543d58c931b9e0bec42f8dd4819709bc06588a91bc506ce5338069040e09bc03b812b1b8e026415c87550f563f341408dd5036635c4327885f1b9106ce13780690256371c04c82b90fbe14e46ec81b319010a0617d8dcf047a4b545f2426f80ee03c406e812b1b8e0ae4013802d018a07ac0ef81e91bc237246ea91270c9e48a417f8de51ae237446e682990a7237640d9935880ef04ac6e3859f1bb201dc0f58bb880ef00b4013802900ee03cc2b78dc924220a046f287671ba2135467680f516da37544e48dcd0256371c04c8cf304dd15be1408de514ce04ac6e381df0ade376c0168027005201dc07980f51392373403480990572046401a90a11fea1d42679c2811bca27246668dcc8b3f0a046f28ced005a009c014807701e603d44e48dcd0256371c04c82b90c32137c2cf8dc903be462c976459f81ea193c9088cad26b235c22b7c2811bca136c0168027005201dc07980f513923734034812b1b8e026409682b9023215bc6ec8f7719e637822b7c2811bca27246e6861919ed0a062cf8ced005a009c014807701e603d45b68dd513923734097812d02560ae401a8ca123b6183c3138dd91bc633dc6ed8c45095a129c2b784af1d2e377419e84d108d613d4871828099ef33b40168027005201dc07980f5139237340958dc70572135c67b81df1b92193c9088cad0e4635c267bc5d9237d33ce0f590a11fea4af22cfc02d004e00a403b80f301ea2db46ea89c91b9a01a40958dc7013204bc15c80350dea1c0c6f081eb188a376c26c8565214220642cf4ced805a01dc4e48ceb9b9a339665c8de2888f0d3c6e94077978a) (ReplayFast.packedGroup 6 0x1cd439e809d001e3fbc40a87ab1bb609ec271833d23fa03cc6ea82fd067e37946e98dc51d1205d4862839519b906ce1588dcf0146377414d82911bb201cc03a815f1b9a0b7c0038d71040e019401483ef03661f7c04e8ddb09c647f40798dd505fa37942d0815f1b9a333425f41b38562373c0518ddd05223764039807500520cd40d9845d23fa03cc6ea82fd0b4106ce3c780071ae2019403a82070536057c6e682df052237642718ddb013a1d3c3b9829909d2378491a87a506260f0c07882b11b9e00a41fc8dd5071e1bd41e0833d070609ec6e38013036606d21c7c07502be373416f8207000e35c4032829b052237642718ddb013a1d5c40f8ddd09d20e3c6f043f980ea057c6e682df040e001c6b8806505360a446ec84e31bb602743ab881f09d237846ee84eb1bca1bdc1c7d22d1bbd0ac66ee829b0522376403a815f1b9a0b7c0038d710532081c032809b047a324c91f87df0c1e1e8480d83151bae0fbc19a89232596376c6f2865905610cd60038d7100ea057c6e6845f0ea90c560218479196d0c460f681f118650b4e03b802902ee05d41a58dd2857b23746f1429b9bba0b4c6f0807502be373416f8207000e35c414c829b03ba37541488dd900e613542678de51bb60294893429b8522376429c82d31bc1055619e8077005205dc0aa8cde8523377403a815f1b9a0b7c0038d710532081c23684d110261c8a0afc15f060251dc03a427f857616520afc15f1bb908461088dd282bf01c403a8305000e35c40148de3004a0a9424280f304fe2a146ec83111bca1e1c27684e7052237846ed833d14ce32fc0af8f17000a1f9439f816084ff378c03a830504fe3764315868884ff183c26680071ae2121403a82a5040e00a41888de509da139c6f08ddb20fe1f8c80a87e50f561fcc39f8caf10c24cd42de8dc902ee08cc1e192e5062a373c15d8f8880eb374403a8de2842324dc0f78dc4832f48747e182d682db1f0c6e4416188da32da074cce11b91033624185bf227e32da041d07b00f901d60038d71004a01d430780cd0106373450b9245178a372c02080e91bb2184c2398de500fa139c39a859f1bb503a6003838f1ae1020e03a80250052185430b8de51bb20bdc8744075800e35c404180711b9a0a7444f80071ae2020c03980711b9a0a74037891d01d21b541b3807500de37140038d71005232840b0887280eb1b540398071123a01bc1b38dd9000e35c403a8ddc81d3374c041816d00e601c431980e90052338c1e786cd078105b60038d7100e2373414e806f178a375417581dc810700940038d7100ee00a4650808302da0a7415180cd1b9a372c6e9908d1f8608fc1aa8ff7099a0d245e28cc11bae11fc0cb8dd922e205dc4e493a11b91065e6eb8dd51bca13a427184551bc21c34262821117a105b60418de5004a001c6b8802904fe05b46e68633053642540798dcf032e0bd43968dd50f223fbc3e08735057a001c3398d7082db09fc04180250052423422d8dd9292237740038d7108e6009403b8ca102da0cd46e58fc3047e1b546608dd716da010c3f2873f196d09fe01280071ae209fc6e68a17248a372c5e283351bb20e3e4e28ddc86733edc1454335800e35c42398041099a45ea13fc0831bca00940038d7100520bb414d909501e6373c0cb82f50e5a37543c88fef0f821cd419a8dd909be09fa19ac0071ae2323c0038d71057b02040bb8729242d0a6e17680071ae213345e2827f1bb213a42718ddd1bc2376c2428ad90b3207ac0f8823d1b8e13ec6ea427f88e61c8a041c025000e35c401482f71bba03cc0b684cd09d6139c2768dd91bb6378483f809d0fc640547e68083019a45fc0208dcb248a3734918872d1baa373c1c1837f1b7103360038d71053a0a8c6e692451b95020e01480251bba001c6b884e71bb613ac6ec907f0fca1cfc3f18fcd202a02742768de1099a12140b682f7194219fc0418dcd0c5203343bb807b1b8a05dc6e98161a7420e3a066c0071ae201dc6508005008601046eb8dcb1f8608fc660833d06b22132041c0071ae201dc014829d246209fc0408dd5067a33841e083d51b91001e014806d1bc6009419c8de5019a05840038dd105ee19dc07940079bba0584066860f0106376419c8de51bc60094036802909a211ac003830101e6139c3a88ddb0fe60fb44174161819a378c0898dd11bba020c6ec846b09a2183c5dc8c85195d03360418dd91bc600940b08dcd0536037406f8113197237446ee8bb901990a6e0418dd91bc605846e6861706723794012864f1b9201b401480071ba20bdc5f28ddd01e6376c268846b09da0fb41fc8de0800f37340418de3004a01b4014829b057a03cc0038ddc857b378c14d80831bb2185c19c8de50c9e372417e83031b9e3754640872c84c3015c7f64161867237946f180250c9e37240368029060245cc9268fa5247a33c46e780211b9605840798fed011e05dc22f82610c9e372419c8de51bba13b46f085c302da133404d80831bb201ac27c8cd30fea0b743c18dd1042e0f0c60f41618136020c6ec806b1bc603d40898dd11bba0b7415e82a109a23f22041c3391bca261404181611b960cd46e689ef1f490cd66f183391bca0cd46e889851bba05846e582a10c9e372423b87f70f56217c6ea87f30f1e020c10384eb19420b7c11b8cab06260c3c13d8dcf0786)) (q (ReplayFast.packedGroup 6 0x3394995412f801a03440af8dc500ea03d406f80dd01ae001c6b8833d025e3734137800d067a04bc6e680d102be371403a80f5000e35c46e88299242e1e4a097cddd00ef32d46ec80071ae2134c26a8de11bca18ac15c400f847e01d406e828b174a37746f284d10c563762006c00d001e373403b80e99936001c6b88fc5178101de0078dcd001a057c6e280071ae201dc0bb817f1ba637241a690f080ef01dc10387350f32057c6e281e71b8e00340078dcd16c604bc6e883831b9e333c11c82ac80ef00340078dcd16c6057c6e2807501ea001c6b880651ff200140208c6b1b960cf4074404f83c21e72007c0071ae201dc6e5823700ea03d4006800f009e1cd47f7827b02aa1e640b68dd1055a373c13e815f1b8a2d8c1c18de903ce371a0aac0771b9608dc007804f0e6a3fbc13d800d00ea03d40038d7100ca05545b187e6809f01dc6e580071ae20104007815f1b8a01d407a807900fa05fc6e4804f242101de0af80071ae2485c007807501ea05b46e8807707861ce4007807501ea001c6b88079040e000c0d9407782da3744007800d02be371403a80071ae22d8c0d981e703de07846e38de11b92484410387350e7e3fbc3fc80771bb231ec6f290e1067a3f2c27d407780ea057c6e281e11b9248440f78de103ce371c00780d901ae001c6b88077194214c413982750336375a13ac06307de00e429b8f6484e701d40af8dc503c237249088007009e35c2103c07502be37140f08dc9242203d40038d71009e02020d9c16d1ba2057c6e280071e4a35c20b6c00f001a2d8c097c15f1b8a01d408a8dc903c203d40038d7100ca3c6a007c07501be037406b8ce4801b057c6e2807501ea001c6b88dd503da003c6e881151b9205fc00682071b9900360078dd1001a3754014c0071ae23f0c6e5804100ea057c6e281151b9205fc6ee81ed01ea019490e8dcf1986406c3b5400f801a001c6b8800f053e0a640978dcb047e3732007c07501ea001c6b8806502be37146ea81ed001e1f7c3c790070052373419f816d00264aca014c00d000e35c401480411b9603a611f8075019703741444029801a057c6e28dd503da001c6b8806500ea03d400787e70e6a037403b80291ff233846e49211276609cc6e5400f801a37540af8dc500ea037406c807701360274001800f1b9e376c0658dcb04823fec6eb812f01d21cd47f7816d276637320b6c33f04f504be03a80dd000e35c414c82891b9903a603a80f5000e35c403b8029062a01e490880e8819700340af8dc51baa001c6b8829f0196373419f888a819732cc006cdd503663734065812f1bae377403b809b1b9e091c04e8ddb00ea03647fd8dcb001a000c19e815f1b8a05b46e882730e6a1d8c9594273800e35c414f807501ea013c03e412f81960034001833d02be37140f6807501ea001c6b8812f1ba204546ee8dc908f205fc923807a825f032c04e8ddb0136373c006833d02be371403a80071ae204bc9088dc9078a40fa097c07501ea001c6b88479025e1cf439f87ab0ff2378c15284f5061e12bc15d93bc825f001c09740cb82be37140f6807501ea001c6b880650fce1cd46ee816d04e6032c6e8427382be37140f680071ae201d407a80d901ae01dc650816d1ba2374c1a483550422372c020829f009e3eba108c23f198105b603a80071ae204540b6420784ea4caa0d9c15f04e236220afc075000e35c40af81151b920c341398dcd000e35c413a82731b9a08440b5833d040e3fbc3df807502be04546e48ddd01ea001c6b88065036621d480d84471baa078c9ae82eb0b6a0e7c3078de50dea367a140c5c30b3909ce654821182be01d40038d7104e6373445486d3042109ce03a815f022a37241408dd90a7237840f28ddd09a6377c2e280071ae2120c99b820701ea0194148829b08ae28d45a388ed04e50a6e5308b71097e09ce13987e6852337741408dd91bbe14e46f080070c1e245a140c2070fb637740038d7108da1344409844a8423081c3ed807502be377406e80071ae23284454860f258214d46ec8ce920f1081e6ef8075000e35c40af82071b9a22a43698735022a37246ee80f501b2035c03b8ca10906062c3c68ba31b96375c7e1823f06b23302103c735000e35c413a81b380ea057c08a8dc91bba03d40038d711bbe120c0c5808082bf377c0038d7108de06cc6ec85391bc2377c0038d711ba2057c6e6807501ea1d543f98ddd09a616fc27c41b39ba2057c6e682df000e35c414c81b30e6a1f6c7f785d9102609f400b84488367001c6b88dd102be373414c807501ea01dc01481b302ea05dc1e880808367001c6b88dd102be373414c807501ea036406b807719420cf436b81b31bc214cc6ef84710f1a01f40408dcb00860b4c7b28cc11bad06ce16f80071ae20a6403a84dd036607946e49211195a0584140800922be1e520d9c07501ea11320afc075000e01dc6e9883d022d01d603a82070522376414d81b302be13a41088de082bf0ac46ea81b305360a446ec8073000e35c403a815f1b9a0a6401482f11b8a079c0f78dc71bc2028489382bd1bc90bc66ee829b052237640af8dcd00ea001c6b885391bbe378424185bf0eaa1fcc17842b183660a441888dd88367377414d82911bb201cc03a815f1b9a0b7c0038d710532081c03b80290562373c05181b31bae010c23c83151f5e) (q (ReplayFast.packedGroup 6 0x2ce42f781210dca2bf419d8b290a9a156c58d898327222be49eb8b3682bf1b8c59c812106762ca4817929a82431b8c59c86e515fa0cec594820d1306193c09083fd02422cec3718b390bde0cec37b8b2882431c440af8b2f0dca2bf419d8b29041a260c10486630cca2c4c54491a501823d3c0a4812120ae0b620afc559101a1ff432786e515fa0cec594820d130608243718fa31636146c59a872310b61f3437387110d9e082c583815f164613fc9b992710806101c09b8b13234a2a2415485930e120e449908a088553159c24a82a884171b9c3678b2b0e22193c19d8b290dca2bf410689831f462c6c2ac87fd118e232c394820b0b7216cc59193730d1a413c2018cc90925082e3678b2b0e223e8c2a181690416424434646e78c9e146c59a8723109e3d1419d8b290dca2bf410689831f462c6c2ac87fd0dc62ce459d85ef0e5237ac57c93d714ba1b9a394c4fd0d52467228dc33b16521b9457e820d13063e8c58d85590ffa193c3718b39298e4a6436985ef014e100c22b851b09fa14fa2acc64f0dc62ce44288723166a531c2ac464f8dca2bf419d8b29041a260c371864f16711c8e3718b390d761b7a38dc28b248a3d52386c71f06461a3237bc5970dcf472c59146e586764f1233fc3a7202519ce04480b5022d17be2c985c796761ae42f789830dc62ce42e3833b1652193e2a693e88b8f193c2f7898307fb2bf419d8b291676231446491c51f1e3e2c42c82ef07224f5c41285c90b8e46a4195935128da1f141c383fd0cdd193e2f7898316761c7c375864f167117be2f7871f16760cec594871b1672156c327d46f1f1d17be2f78b2f0dc62bf419d8b29041a05dc59d8b3906fa156c4758f8b16360e449eb85010dae0cac9d8925f0c5349341c345ef941205dc19d8b290dc62ce41be86490ab63bfa2ecc4ff24e215a409b93288b5f1b4c22b94448b43115c36985010a7d167e9558afc8b3b1c74a4a4559a38a2cea19dc5590675166635a8bbe8ab31c74342855909da162438e88c7119616b42b7c68d21222a022acc71d118e232c4a341f18e3e07c22a5c6d30a8913ee822817489eb179c335861c89c707940f18862899b152c34644bf8a8a048c559433986ca0d9c17f833887eb3964719817f1b25064e28088c10a4e018421d803507ea0fbc29f85450406064c0ba9169253d11de26884f488df012420892df015511362ad91c4889304bc31844479f2215621fcc83f06ed0f464499360876736c4a2a8f4b11fd0e7e38184ed23b505662688158871f07841094347868e075c0e0893f27390d1e2c2858b27390d0e0c39108867f1aac197832d1f7d0cd61d783930cf50c4e212860c8623170494b8171243d08de2728236861b0c345218a41061a101c51b430f80c24472186d39714810bf62658583095a1312064c55f100a201c3ed8781088a0344064821285e311f4176cecd203a0a0a169c18722123f4488042bd89b2482a15cc05f20650ac685291db070d0ab638b8fb88537198c32f8c72852f28fc3248bf285231b3ca68409180aa024213ec66304f31974605427584ea3afc74d82951b8509d64698d9b05463a02139c27304ea230c13c85c30dc909e673e829d1b1509d645682a3052e365c2e18d9484e709cc72b8e990b863a42139c27304ea0a5472e85c31d7909d66c085c31b8109ce9758eb882cf059c1958ece84df17bc22c862e848f131c11bc3f10959081e05284e5244905ee0bd82071c1206246bc4207830605f46ba41fd936626d42a689bc83e30c7c1ef41dd9b7636fc37b8dac836701c4108419b85ca324a0b6ce3910d1057ea2780a682ab51dc1e3413ba16e1a32097c6ab0d460d8a074c4d303e21f9a03cc10f00b6030c2c891c1206d01de26087bc80eb07f45124029820e4532007c23f248a09a4a569298801b13147b985830995001e007833d01d237340af8dc5001a01d40038fc31b960ecc5104007800e01dc0b6400f82be37140038d7100ee37240bf800d00ea03d40148dd105ba0b840078dcf1baa37646f18473266a0e0c39a90dd1b8d00a60748dcd001a057c6e2807500f237540148dcf0766372c11f856e805301e46ea80e91b9a00a40af8dc5000e35c403b8dc902fe01d407a82470706371c85a803b0082372c164826680f301d46ee80e91b9a00a40af8dc5000e35c403b8dc902fe003406980cf01ea0bbc3b48de500f21cd409d932281d3374c0af8dc5000e35c403b8dc902fe01d407a80e91b9641a439f87f9001a0b946e782eb1baa0bb46f28ddd05be37440698ca10642378c7c6848510c213e46f085bd19c64e741a3926c81d3003416f8dd105ca373c03a80dd04f100a603a80df01ba035c67580771b92003406980071ae203a46ea82e11ba237743e1802880ef003403a81151ba20b846ea82dd1b9e0b8c6f282df1b9a034c0038d7100ee336439a407780ea04546e8800f1bb200341708dd505be37342d78cce801f00341708dd505ba373c1718de505be373464d8f4c801b057c03a80f5000e35c4006812f001e066c90884d309aa01dc6f08de51b9a07746e983431ba9003e0aa8dd1000e35c414c800f1b99066e003815502db045c03a400f82aa374400680071ae2003c3734155825e0034068815f1b8a01d407a80df01ba035c0038d71022a2e946ee8dc91bca134c03b817f1bc237346e98ce31baa) (ReplayFast.packedGroup 6 0x4934307815710921db480387e50f020be41a18f2885f3183c2ef41579c5a388c2688ac70f21049622f8489025207ec19e820902a6031c11f805502ae48f43078937024a42dc0bb826b034e106c2128ff70cee129c17c8e2d1076388a17cc10703c2046c17c4125824a408a17cc8491ed60bfa092c45f091204a40fd8157247a183c19e810703c208240a980c700aa01b417c8fed02ee069c7fb8947023621243b687e5024a0bfe2ef8ec51e163c8c267819c85f3042c16a415788be122409481fb067a041c0f0820902a6031c02a806d01ba0b6c18082ff05e63fb44c2894702ee04940ab811b1e663ca47658f1109ae06720fdc10703c2019c11f921d1f860a247e293a905b60c04307898502ae3ca47658f111e72134404d86710b69055e08381e100ce17140088ec51e163cb404d83c509aa3f8c99e412983c2031c244823f1c563c9c0bc811b025248747e182891d923b6c16d8301013604147ed84df1e6d04a622f84891e4e031c7158e870eda1f9478b8f310412054c02a806d067a049485b90c91c0a45e415d8f891115049611f8f7d065e097c13581a70c0a10941aa86af0a221ef2063c98313660be4063802d006a04a40ab812503f6067c77d41fb82520cbc11f80551fda03741af923c82af015412f823f00da05dc0c08fed1dfe03748c1923d06aa206a092c0c70232260c17c81e113660cf4244845f02ae401c3c0812522123ca2092c11903c20cf40ab876d0fca041c092823f09a207ec9268e4d0add031e036823f1ff60be44d9833d1306122422f8055118e3fb40bb895f0142038c91e860f018e3c9c79884d71391031e0638095014201547f6817721fe0be44d9833d1306122408389c51ddd031e071923d0c1e027c05080551fda05dc17c89b3067a260c244845f01a6272479380c70576408a4e4c44b0fc23da43c88ff31ca5031e0638e011e46394425a90db015d27160f084d1002231ac08f8e52930b261476b48c780aa08fc03689c485f3015411f806d05f2231c0458123138b035c4af48c79c6e44e471d435fa4be09aa17cc9b305f20d7c71e8ff71c750d7e02a825f00da0d7a17cc9b300aa097c03682f906bf022c091835906be035c10842f993060f1417081e3020a26cc244805504be08fc0368e431c7e13440358e3b05f2460c87f923d06aa0d242f480d7024e084217cc05501ba0be47f6808b1c6a05dc463809b1fc126ce244823f00da4ea43b58f43202d261676d80111db9260e8428983033e39a24c1c489210a39b473884d100aa097c11f806d216e48647f690c91cc20cf406b80dd01ea37b491e809712be04641978123024a04a47188e490b62079c73a82e32001257e948826a926f24dc49f49479c3e38b47158e231c320b84008493f80aa42aa49bcf9909124a62491c19906a6486240dd32f0bd2206a117c05b04d5045e1178116922f060c845490380e200e414582890a22497a476c4e71f4a4b1428885b091bb144409a48d99eb22ae2469c0a32775232e04c90cc91933cfc7a39434918f39142e28e42905f20bc7ac48c58aa2153455240cb8196023a461c9f9141a096412d8a8c915b015c21f48a98a12150a44fcf051f2e3ac2445cec91c0a0afc76d4875a7da1e8a439c707164a1c22434cf6b21d9218e04d82dd0fbd204e40984a3252118c635386ab0c6116de36783ef0b6e117242fc50111824f2c0a283ef0a4d20064008b050c9a281a426d2c31f4a51b241fc6bb0c861b7241ec377034d200632188008c3f16b430f48139026181a218c4310c9219345c544318862289a417cf952659206e09385c6902746f4132860c900b128c7df47c38f861e023f1c6d906ed1f2e039849111b11dee0718adf0ef51f1604c856509b203523e1d00721d91dee36b8ff10ef5136e26d90008f830f243e487cb0e5e214c8dd47bf8d560ce23d6c6ab065e3efa3d5c55529111ea661487a58cba30b23d0d3fb17591e762c98f8a85d70bac1738e9c8f330df419c479381d64c1a35fc0eb260116de2db9212828b05140a680388b3f077c2cf44f58d7e13d2178c04305e1004608380108f2306046384219820e086214fc29f1b31040608093348f1b1354a6946f780661bda198c5f506610a6614c92328933135c24c44c3890a130a3c3c4d1103509be369826e8ef3044c651477781ee4c0a3b5c19120111da601e93528eaf1b4c83a475582fa3d723a8c50127191cf638f94c28e73162c6de472d89ca51f2394c4ed173d1c8e05291e68def007c83b46e783d21de22fed44f0bf91b9638894848db70cb47ce46a58b0a46c2327c647276917be9a793688b8f017c7d5459f81f2084a2b7c28d05160cf416d8c6a8ab30b3c03c451b857e407a136c05f0072482413684212071130e02082a3196d0ff62b98f628677060481e42c78d4a4e8a154c67708aa51c2105c14f028e467a0afc425098504860af81210dc62ce4a6382c682bf0cec5948b3b02be165c591858506762ca43718b390bde2cec0af8597236e2c8a0afc6e30b8e2ce2090c6e316720cec594820b163615340af839102421b942cf420b82be0e443718b3906762ca43728afd1f464ab44c1415f82be2cec3678b2b0e2204843718b3906762ca41c98fbd0e122cd42c986bb12062c1c36d854d1636449446388cb0add057e3718b3906762ca437a85ef04161bdc0af420b8dc6)))) (q (q (ReplayFast.packedGroup 6 0x47941c8879d11fd00ae01588e5291636c406c807300de3cfc075844b064e152427e850911ce199ca5088fe8897036401582231e7e214440687fd0d7a36c42c98f850d7e234447384ff26e617642b385910962238a1d9c793075a161c06c87210462176a1d6c50f10f10dc606c807100de0cac1d0836a864f01cc037934882f70eb41b540d981b205ec371837c853f1344222417b8a1e03640bd83711b62515444688bd064e36c412d88ef04a6112c038806f00da0a7c304932f0d561a8c479836b0c861aec3d9432781b205ec45e837128aa36c4446857111e6190c41f86bb10a2215c397882d066e1a541938e7b11fe16d430d83b30c3916d633588f8876736c473d88f300e218641d9839128d915c66d886d525d223bc32e945082f736c4287817b0dc623ea2b7c0c500f505ee3f180d98a1e0362073c15102f5036606c806f00e6039c0b6c6d72609039e073887900de01b40bd92fb01cf112c37480d901ce0824037807106c20e44a2a806d02da06a409b88bd044a522c3e0416d81b201cc9e540e780de01b407340d980de01b406c80e7835605b443c40d99b62233c22580e701b201bc03682090ade21e4119817b026e15c445e92790e5e1f241e48b8f072a23fa2b8c06f00da21e497d817a8adf36c4467820900de01b40d481370dd2515435e844b00e201b445e83290f62500c5678fb28a1f01cc0368490894b161c2e8444b80da1f2a1dfc58723b90d7e030949e86ab0e14357422d845a0f8a1a8c35106aa31b43258bf686ab191431f8bf086a328f4535863d14e10d1635586a70d5a18d4a579490868749349d843358d663154a0443018bda08fc30442ff877e0e4a12fc335075e0a420b3c4b51085032e065816683b7014c04741678c5a18ac344877900da044c22d82f3011e00740b380f2834318e41a2419f81424f8a065c62b01960466377868481974abc0d0819f03b5031e627859718bd02a60368055047e097c054808f0196035c06e923d0232189406383ef12a104660368055047e097c05480cb011e035c06e923d0232188c13580c705fe1b54180832b22b50c060368055047e097c05480cb011e035c06e923d0232188c13580c7083e254217fc42106a1046602a80a9011e037491e823f0232032a04cc09920190be62b884e512e5084636b8545265a1ab40be41fb899e12d4279903b0159067624b889882fb528c4a840a9815208fc2458e930d12031c9224163828a14aa0adc6af026714440994157a02e142c76941338a1e00e2063c05504d617a496b40a9818e01547f680dd247a08fc0ab8055018e3fb406e923d015201b411f8025243204cc36a825f177608420abc5e904d504ce197895e818f08fc063937f02533e9434440c780aa08fc03680a9004a031c2448119127e4a44311825f1775046611f8f9904d5031e2448119047e01b4063411981520094244823f00aa01b408c828927520c040ab90aa823309ac0b19290818f3d0c2a540a9823202a472189231df502a602a823f04d6056c18093b3047e3e94311805504be01b405480a318a502a611f815b1f4a183c054813308be12240638119025213440be809f033a382c7208e371c6a379c3638109008a0afc84087dc833b015406b8fed060205ac9d9417d82b60c049d9823f00aa097c03692911f4a188c5dd415b80aa097c11f806d02b624dc14580e304d61814629415b847e4ea4244805504d6055e3029382826708fc02a813302b60a24078826b07e2055a0adc3f1047e015449b828b01e209ac0abc425094d04ce1f8805500da08fc7be80a504be0c049d98adf11da109449f40a9847e015403692451f860bcc1358937083610940fd8055023204cc063800f05760b3c22f8157204e382c6f380a91c81055e22f8e111bda39bc054c045015104ce7e180c700aa08fc85b826b084a106c00782bb248a24dc30782cf0912046409484d10cee129c099821902d63912099c45f0fe61fc480a87430d8e38a47078e02825338fc4918eee824b135427c4119818e122422f823f024a046490e8fc3051248647e293a9060205dc0948e6d213e3bba094c60f00ce04a42688157089640540ad8e171c3204cc70f415ba2a639ac84f8ee2825338ac7878f3722a6137c5634119818e122422f805504be08fc036833d023238ac79a8f2702fa1a2c135876d083610943f28f171e6202947be87ad11da3e649e1828a82330cf4244845f047e0154036812926fe493414592a31f4a038c06e80f11fda05dc135841b084a4a44253811902b63cb476b8ec51e16135408481ed0339056e0ad84d100ce1db480387e51e2e3b1c76c8f0d0267042443f412988be183c094813302af1db43f285de826724dc311833d024a031c02a825f047e01b4807815721ea05dc135868b026638320abce111ce6046c0be815a825324dc31182870c1e0cf409280c70912117c02a825f047e01b47368f291c46044484f817d04d6106c2128157026639440fd81e71fe61db43fc87e51e46133c09441fb814a139c25287ad120504a608d8f2902fa01b479181291e5613b40fd81f9230e0bfc07e8e0083f7398c4198e00825305f409441338836028494881332515055e212841b02fa1b540a980a319621eb4948928b1e460d9409984cf224e39447238f2b025315942df85ee824b031c244845f03c204a40fd833d024a) (ReplayFast.packedGroup 6 0x18ac94b869f0a12505401282850c4605f433c86770d9a0514218860f02d605cc1ad8353061a087c0798efd1dda3b8477a80b314ea0e641cb809d07da37f43a98ef880eb01bc33c86770cd21b340ee81450daa1b64012830f06ce0dac1be83911e9223bc47988ed27b604dc34a81a5255e074c03a820f0706332416a430f82d623fc1be8d4511f5068e34a814903450bee02c8fde838f0ed42da820e82ab191c536406f80de05541ac905882ab01bc012815502d64fd42a080cb038e0d3489b82338bae1a220e3c1551bd61a7c012806f02d6150406593f5050e1b340ee81450daa08cc18781c684671a540d241c7826e4f3c0e388ef11e64f6c47641558d9a051421886d906fa087c8e291cd10b61f340aa421f91e6239ca5488ec80df09bc0ee81450daa1b64012863311b22ae4318845b02d605c40b985f106fa0c3401c8f011dfa0d8c270806f01e602cc122897b0d0901be756860f01ba112417d809304662e4c7688ec11cce041403741dd92521fec33b8145061a0774494871d004a16b434685b52969077633c86770e3a00944a3821e838f3c1c0ee924b038d0c3621b86d906fa3ba418681938c9219344d483d117a905364ff86491605051636c802503260b1c35a85010c3e046433a87c10eae0d849e58621029a409439481f9065a19140b1814500ae2e520a6c6b50fda053433843618d6a14043e0837d06c11f0631586230a9605cc1ac926d20490d860128361273a1fb41058aca82330094137811902d64f2c22d893f050e0a1406587c1028a06942f78912927f05ac28086d5004a24fc55c82050be21f042c094c7296504661378501004a0df43a8843d0a96189408c89518d6a3a8439e443d850a09bc280802502e210f401c47518c6618c49cc461f83260b1c28086b50daa150c29f81710c3e176c3108aca8c3f1b541ac86250d5d176e280802515721e9c21ec1191d410b1e36c8937135e192421e41938daa009438e89290c3e161c3a8894d032610ec3ab826f08b20a1c16393051b5e176a30fc9290e3a009430f85a90b5a1fec33c80f30d1a0c84a5a461f8c3e05ac38e802527ea1fec4a38679043d187e494871d0db200941be87fb0cee19e455f82c70b5a03cc346832115690d8636a836306c214e448e42c78cf219dc012894701e605cc30f85410c560b1a4a3c71d266e1a3249fc63128d9087e079858b043d24de32686470aa22932494c71d004a1672491c5550aa225da2cec59d099a1622490c6b90b2e3e12489c6ef0d0d240e2c98539125123fe3548535085d23ee31392968a5b171c29648f98cee115431948f39616191c59948ef98c2191c5f548ed97ba191c61c48e793ba191c4d848e5883200e228fc6df28c649fc42885ff0d2e147a471d1a125ed237693184ed275d234e0b8821091a305ac012901708ae1aa4435842f0b5a16a414380f30112464a224c6d505ea0bdc22448cf850a10ba463c1bf11b91de62768778917b051c01c4899875603ca449c64502f9223622b93ca9117110472f93c900c627f243fc50b0f3921e60bc91e88b131c742c485da90eb03042c881d690e722045f1407180e24d0242fc32b03fe0e22424c7111f3d20fe3218bec86e30c9c1b88aa690772fc4a2f8be2906720cc41d84b5096237d241dcee5097a37e2419cdfb1de612e47734805900a27fa40dc2530fc5204ea3a927904a604dc3f144bf8b1e14044608527029e436425f480584ba27aa3f1d1a515ae110231ed3d32429168e1d3941f0c7a086c80985a28f970e9ca0f8715257e097e372825e8037006c469419f8036067a108c01b0421056e00d815a82fb006c0be41638036058a0abc01b02ad0cd600d83348f83006c42f45c78036171a3dec01b10e5051600d81448f67006c409477b80361dea3d8c01b10e91eb600d88048417006c10544cd80361332136c01b04d90cfe00d833e840f006c10347a78036467a3cec01b24810c4600d8310888f006c223425f8036097a3c9c01b19811e4600d8ffa8f17006c3d347798036279239ec01b25151ce600d91bc8e47006ca0447218036244a387c01b20711bae00d944a862f006c18b43af80360eba33dc01b0cf51b1e00d8b248caf006c32b46bf803628aa32ac01b0ca91a5600d8bb28d17006c7be46718036508a325c01b1659191600d8ade8c7f006c391463d80361cf231cc01b27d918b600d94268c3b006c8ec461b80364a4230cc01b2539180600d90948bdf006c91345df803647f22ebc01b245116d600d90908ae3006c8c3456780361ce2287c01b224d141e00d8f9081e7006c0794039803600e2225c01b0a0d0f9e00d8f42848f0f5c05bc01b0d9e0ee437287111e9e513c2c886a11e32103c07980b7048e29da1ebc3b31792197c5f743d190ce2c0a1d9c6630cba2f321d6c6010bf6505a1b8c66117dd0c9e332865d15510766324863b1471066e37589a882672f6c1eb8bf081d702dc94040e780364efc8e482b5026503661ea8cbc80e7006c060844106320c842c891a503b2067c6538e5e8037006c1e8870e80df07940cd406d87ce1042015c329026e1ec2013c7210f15006e287945500560364039817700de01b4013801b06f2039a06ccf7b01b101ce36b837080e3164c624402b81b200ac39088930bad00ae1d683b30a1e0364039807100de36c4a45802b119e0db44908aed058e)) (q (ReplayFast.packedGroup 6 0x50c46341b38aaa15745184087806e00d401182a8801f17a421a81dc801b01bc0068287004a003c3d980870e3a14340b885c10b522c62007c06f001a0a1c3fd871d209e430c00783250602367a007c06f001a0a1c00784df0e3a413c07781b306da084226fc71d1631003e86186d5265e003c94443ab803e10d41d58448898b28bc3218bca87571e6c35980250c0e1aa4351852c8553009410dc61b0e72181a006c6d900de0a1c043800d004a0cfc36b821b06fa0a940b887b3041d086e1438087001a06cc38f8b18801b01bc143800d004a0cfc36b816b041e1ecc01a86f70a1a050c48c41b381be114c557415585163e94282412f8bda0a2c0974087810e01bc1439299265e009419f86d903664a6421682a9265e1c340aa83ab0436404c82891d086034a64216932f0daa099c1809288810f021c14344b38cbe0482065c4c505fa307c2e5400d81961094249848b21920032065d0e50d461aa42128313283a009419f86b30926122c05480cb17060034167868909d6476a252c6d7142911562808deb1f2a0f32226d4990489112e322929e82c71e6c01286070d5217b40b144378d5610da224c0250c1a182421a8738888f0244233860c887b10f4321864d135510f64ad864112c510de35182a4885f107c3034423804a0d96306841f0c390a961b382a506c90ed636c80a6872f17ac417430f85e64cc2152c30125450a1e36c80a700dd06ce2f486d50d66009492f8bbb036623fc4b8423191c64ce2106c9cd0a9a27020a2c4190c9501be0a288b300de08c40a2820d26c108be195830e841b2f4c08c8059170d05160a283b70e224f64a6684ed10be083c0c6c02507a105160378145072e08c4195822d050e0c3410f834d089a083442c885b0ede20943e68881045e190c625933912620e4409b83cb054a0632117c06f050e087c0a28397061a08c41a6820d045a113442c8825110208bc52b428780de08b40a28397046218ec32494c912c628a4106844d10b220944408a59045f4ce41c894931f15051603781d9004a08bc1db87110da24f64a6683b909da217c0a2422f80de0a1c1178643043e08b419586d90dae05ac7d183b523da3e2c1c8830f8c5251b2117c06f050e0c3c1178a05043e08b435c86d702d63e8c1da8a4d11d60d842a68691041212cc09b92f72842295a187c06f050e281410f81d9045a108c526854d0d2204dc03781d9084629342a691c510a220343fe85910dae05ac18783b504124bdc2ec8a56861f1ae403781d90dae05ac89283b511d62932143c06f061e01bc116863b0c921ae40ec8423140e293c1ac851f238a04dc14385fb10a223d43fe85f687a316d434643b58b26165c4548a570733190c6254397872e18ec32494c90ab6258a1cbc30d0ab6087a1b0c36129920d647c243618db2087c7c2826f8a9a09bc8f64297852e0d6631d864929921534527434d9762190c513430f8c7619243318a4484630e84a358025278a1fec62481b9045613b42234211846208442e984ed0ff509be3218a4c845b08b4137421f843e297a186c9610c86275a168c507257d0a5e31d8649299208b44908a58850f18ec324866513e509be536864318dd08be60a8643148508b631d864914e5087e3218c5a837714240dd41d98c9e0764327883f146d084638f80250a0e08b4079406f80de178c9e2806e82ab1c7c01285070d8603ca05ec71d094901be05e806f0db205520d1c42b0346124a0eec6b508961cf20e3c42b0926014c29741a380a614aa0aac02508ae2234280837d0a9651e40b981550cee19e40799193022219d41df836082ab1404a3c84570a9610f43a84145841e1a5407985b50ce502f603780870179032e1b1819906d5021e36a802508ae05ac468886b202e4cb428481a511e210bc812828503f2055c0438149172902f603786d5017a19dc22a88f902aa18ba05ec32b00de115c0ee80cb017a1b540d1862f04221b5436c802506fa0d949ce8509038e0512108c287004a05cc29980f3028a044c8c941a3804a0774311868900de068c05e86d50db20df40e3836483bb1b5403786d908ae10bc48e89710347115c0128171262e1e9a0aac6250c46124498b8f750d11032e065806e828b16c408cc6ed0d19032e1958457004a51e42a088350d3e23fc142931702f902f6037802508ae1244245894b262e24a445690b3006e1d5c285821106b21e72059c2d1045e0b52037c06f0a021ad40a286d5016619a433a80751f1e164c05e862b0a920d642d840bd80de02cc33481450cea01d47c785930db24e441be8f49072214040128757025e163c4a840b380de1b643fd80b302324e42059c06f0ff61b641be80b3017a0d6408c9058817b1b641be806f0ff6046403780b30a021ad436a88550a7d02ce36a863106ce05c42ed406f80de164c0a280b30cd219d47c78074816702f40b580b3050e09bc0128155292219141a4845b0196068a0aac06f0daa069405e816b02aa02ca0d2c6a90a6218ba0aac54b0c4a2f4c35740bd81660a14137806f0b26051421886d50db20df41868f01298e01d47c5839107320e5c05e832b06c902f601281710a7200e477684df00d612bc05e8dfd1df2025c07e846b0e9902ce03781450daa18cc3188903298e01d2037c32b00dd01d60aa829680df01bc03a862b016615020aac64d02a902ce36a806f00ea) (q (ReplayFast.packedGroup 6 0x1bbc33484e7119203ac8b5819c861b519462e43018cc6300a168c5b5059223da163c025058e18c41c442c7a43a40c401086ea836f39fc3d1416f866614340b781b684030804148c6a1068908063698e7f11ee0ad41f3854904024f4c1c4416988ae0a8435681691cfe15020a6c7111d0a19ec14840838106083c0128446817b0eec1c94083a5de020c012820f0e3a02f426683be81070534041822c850f13fc939408385a20534006820f0e3a162c2f282a501060b1c2e8830d0b2615540758ac30bba2932041c331050e020a168ca5b041d0b1e31d8649149e15544b142a5869a18ec3248a2884df30fc2a68c64841b280c106422986b21b64137821fa992087a0a6c20f0b16296c8ee8229029a003a150c6d308ae429a143cf3f10b61f344649487110508461088a950cba2a5a108c6610cca2dda105c05f007106ce0068a1116ad0676006819d0c922dec5b38b6f263e50342b29254833b287c5d7931e83271b4c944414d88ae2aba097c457091d03ae0068a1316bd01be0068b770c92286a007c06f001e1b642c7812e80df053400780eb100201bc5eb40eb801e03aa097c07503b101be00786d9025e01d42c8858503262d14321800f00de28ec1f58a3283272fd432f8bca82f70c7c3e5414d801e1b6409786b3014e1c447a786410c9a29bc32f8a44825f003c0ec40eb8b161c748cc81d880eb4644053406f801a283c3218b4a801f01bc35a936100ea01bc2c7817b0d6a03ac379800d029a003c129812f0da63e8c25f40eb8b1e009425183ab0f36192a007c00f01d6209a097c02500e6082c09740eb9f4603aa097c44101821a0c0cb8ab8801f003400740eb8db220ec3248a350ab6256a007cb490c92003a03ac06f0b3201d2065c6eb05aa0c641e04075825e064ca63860f0c8e1934065843114be01d42ab80ea832731640bdc20f0b3201ba0b1c7af0f723e02037c06f025f1b64a6380a680df531c0374091827a0672037c09100de23b447988e7025e003403c8b7a825f00343238b5100f31af4194813d0aaa49fa037c09100de01e2048c07500f2296c163407980f2183c0488c5908624714428885b0e5e1f34065839501d61934581947505420f1a075d1c5109e3d149e388c909c20e5442d87cd0f7221443978a05113651d45d484c928a60f1c0f0856c8197003450c864d1691024600686470c9227fc5078a31147647142f0884f23863d1427f8a332396164c62c93c70861020e54a866116ed01e603a8079058e24a4a5a4079801a01e48e288510e5e020c3248b0316922b14553408393fe003c51b947f13d501e6326864714d219844f8406f926e064c0d9895a801f0034507864714310036037800d0da201e428086b30db200943cd80911eca003c35984350c0a224a007c6d900de003403c80910e22003c346849302c642da007c06f0c0e1aac359800d0db201e4048879b0a021b447b2800f004a08440bd81710105024600785010d661834304844908521aac2f68171042205ea007c5010d66009436d800e80f3024403c800d00de009438882ff0dca0aa4079868d031a1c3408780cb1501024600686d100de1acc01282ff0dca0aa40798091025e0a941ab82870c0a018c936915b282603aa143c06f001a024414386e50c0e1aa42f5845d0e220c0494b42a5825e003414386e505fe009415480f30e2201bc36886b3054a181403182d124da456ca09868d021e4a02168c06f0c0a1acc5dd832d08450a961cb8606825f024400682870e2201bc03c860d0c1217b40aa812f02d60d3c2338907100504be38886090c1a16dc9964091801a0a1c38886d100de1acc8a38709168a04bc04886051776108c196823f1eca14cc1b54091801a1c44372806f00f2181c35585eb0bda213422e809108ca45744ff412f801a0a1c38882a90dca0bfc03786d90c121aac2f6812f109a0df400682a9004a03cc38882d0850b163c500417b8da21e640bd8fa5275d01e61428079001a1b4403786d9004a1c4417f86e505520cfc079870d0d1a044c249842d08660a941de837c88671acc01281710e72516420fc53509210ef6142800d0552009403c871100de1a3438d833f076e51b2065d0e5084a17ac065428580f20034368806f0d6600942f4845717764b9c14282a38c364a6203cc287001a01bc35986d9004a1c4403c850104221e6c15184350c8a4a7c2f6873902aa05c40bd42a380de0a1c03c82110a02003438886d10d661b6430686071eca1aac0aa817b02e20a8a0bdc6d102f61e62151c00d00de1acc03c85010da218343cd80250107171c2954079801a00942238287001a1c4403c85b717ae1b9417f8025055203cc07a806f168a107ca3491d71e3a3dfc94b84230c121be4355803b00c2015c1de843d027a389c6bb8e211c260a8c239808288470034368806f0d6600941958792883f0a1c5a2800d00f2100c5eb802500de1b443598433083e191421182530c0a1abc27e94428847182421186a9094901e6006802500f2111e85885ab0acd01e60378287001a1b94359871105fe0aa430686070bd601e478e845d0bda1aac3548bd70da200945a292970b660ef4223843d094a119409e85c7098a4f6c7138bdf092e2f9a1dec71102aa51b4180c7030d0901e60c6868d00f20bf2154c3bd0cfa5332007d2990842003a143d4c7001908463cd845483bb) (ReplayFast.packedGroup 6 0x3e8c5cd8bad0377153474740838db2020c1ac81ba870b0914284857685034abc6c941bb8056020c1c280830376003c01586bd0dba216c3e688510e5e204c32e82251f460efc58b8b2705022c821dfc509153e18fc2fe43b98db20d620ddc1bb010600ac1c2c225041d06ee36c81bb01060d662c8835900e906ee041802b001e3e8c11281bb0cba2eac5d08b99050313fc1a241bba4fa1af40dd92b10b6a110412986dd10a21cbc32e947515f5020e041816f94b600aa041c20f00563e8c0e986bd001e1b74428884f0e5e0e140b783b90aa2197c5e38b0f010649e4608851505010ee632f8bfe82df003c01581d31f460e1435e86dd10a21cbc2ab854d0cbe2c344808bc324f204dc3d980b5066605bc0de87a2870b51942a689e883a7003c36c8e8e816b1b9405e86cf07720ef413282630d6616d434a80f30caa02d42f594a703a60e1416a43bda4ce16d483e80f28777087c2c2879f07571ecc03a43999f4600aa112c2250b110e4e081807a86b3439418985ed27c20d641334345818235a2097c50316d22b8a015c345025e00ac4c6855d0aaa156c5a68b6116e644942c38b591402198c5bb402b825e0d1400786bd0726267436e884f10b63d143e6802b138615344e8839913c64a3c9e382090b26174a1ccc00f0b56451c1c88b370412174a1cbca9302410e4e1a2855b0aaa04bc007802b173630b42d3858b18860e5459b820923b900ae09786bd001e14042c7852900560482097c12f072619744c586d90cc2197c4b6835913110e4e1a28555025e1b641c983970cc2197c548835916a50e5e097865d16bd0e4e1a2812f0aba163c1c98a01176e197c5a04393868a1ad4097855b26c219745b7412f825e083c32d812f07171274a5a41fd8cba0e5a097c6bd068a003c09786dd109e3d141c5839303fa162c1cc8979254a248c4c393c7286a164c334866b0b5e26021ccc00f068a04bc1c583930d7a1b74428872f10b61f34409865d072e1acc9b081fc872f197c4db41fd83fa25e42a6897c83fb1af436e885b0f9a214439786d91026197c0fe4393801e163c2cc839312fa155c28089770a4e10a432e897e87271af436e88510e5e24521c5c3930d660d1409786bd001e1b74428872f10b61f341c593610ab6155458a88130cbe1eaa1c9c00f068a04bc1c5855510da155435e86dd10b61f34428872f102627a21c5c3450d7a003c36e88510e5e0e2c35a858f11be156c2ae8a01122a2c021c5c00f068a163c8d7855b0d7a1b74428872f118204dc93c9436825f0e2c4ba83290d7a0d140078393132604bc2a689970bf2169c4ca89a109fe40b49ba88511336211c2f0808313310e4e1c583450d6a163c46f858f132e155c4c88a010cba26621c5c3450ab615541c58b970cba196c5cc438b868a156c2ae86b50b1e0e2c9b08a0117110e2e35a93610f410c061808c3486c3096ca3a43598b22512403a43519ec609121a6c1230c790d1636c800f06f63bfa198d3c90d16397a163c6c91142096453e42a595a2313214bc24717b90a062f3872a849317a41cb41a58da606920ecc1d906a104960848124845b03dc28d41b789a606da0d9c107036506b608381ac82b303fc0ac421f806a1bda10ac24717e508062f5842e83ef133c58e41c7806a37ca066c103019906e6179871a820b0414663402983ca00a20dbc1e5050106ce2689122835b079410a419d83121d6a0b4c16915910636a0f86ea82d32a8c4628557158104be09785550aa22642097c9930aba2e1205fc0bf00c2132a073c5510aba271a05dc58525ee21c410480bb0b92164c07340cb83264884a33408388ae128c2f49419032501be0d681230355003e0378849001e01bc0418c590b1e003401291571182071c20c864b0c720ad447b838d0392032a059c4290c1901be007808300de05a49e48427082e512472f8c59001a009409780b300b24c620b4c06f001e020c9e48427082e397c62c800d004a531c097c639048a0ff40db40eb837a00e2037c083001e00340128c5900de1ecc251801f006a03ac07880ef0dca0f0435f40eb801e020c012806f0f661acc097800d006a007c9b081bd066618b41c68fdd01d61c44207818c81d73164012868116321e8c4fa86890dde07dc3c581d680df04bc36c800d010631641bb82a501660c1402c831901d603bc37283c116fe08b49b08229043e1b7c42d87cd02d20e54037865f036505a60b48ede81d704bc0598025010616d405e812f010602cc02c9361043e08a401285b5037200341828c59054a2dfc1168b19052e1b7c377885b0f9a03ac1c5839102d30f2c2e18f8a81d70c14165947b03ad02ce04190c30d1a1a24114871101d602ca097c00d0106003c09784a302d240c40c94169801e020c251800d0d1219e4198412f810604bc006800f033a19dc01281690b6904be0ce86790cee020c0078201004a03cc05a82d920ae0214031812e833b020c006800f0d120c640ce80830d0a1bbc344800f001a00942da82490c6218cc228802511ee06e416582c70bae075a124c689004a020c2da8319001a4874144824911ed0a5e10f800d16fe08b41b0859703760a5c1cc8344816742948ed916701650d1614b8a56840300340b4c45702d20802198c2890325067647c82890be21d02075cc59001a1b945bf822d0dbe213c7a28851101a0a94861868d0d12))))) (q (q (q (ReplayFast.packedGroup 6 0x20c658868881071acc543812f010613f42759389284a02945698279183e129a13cc26504c600e2097c609254e5094a3985ed010615d427e84eb2712029c306842d168503c635186ab04f21b2a041c083284a1aa4a4c840b077d020e0418683025d020ea128607014a1a1425386ef0e3e03c406f84e5010615e445785110f5a0c9227ec71d0d0a4a9c2738abd0c0d04c63578f6502621e42040c0ff010113ae8d385b32949123e9a3848e89c301ac04e84d70fbd137e09190cf0b8d0b1e16388a115f6095c54e44dd9586523c58b402ba6ae051c0a783a50d6a475429288bf0055096612c8804886b4b2c34244218d420e3219ac501084210d419a44c98a6614ec7b24477899e12c4432446188c211da262c7630fb6137449d9342897f010c03d8d2901fe396a25dc06500d6369225bc00d1e9512ce01280a501464e6c4aa44a5856a4eda197c42d08360cbc30d446da49a4a8c1c34365894600e4132836486731b5c322833900710cbe0b8826d0ef60a2a136c6d7065d02ce35980b30a02471c8c28f6504d905f6303860900c605f2207c2150b2e2f821a1c8b50685096e9e48e5f08061254a4d425984b6096453f43d987b2255c12d896a865f0cbc4b44407834605121afc58f029e0d7c29543d984ba2562015c32b00550b1e2fa82c680db4a0c03643d18e220f421ddc0ed01de1a020a2c1450e1d0e960bd801884570eeca05417b801e05ea103c207080d07c638a83a7081e0e948dc87790e0d05ee0bd8591045611b40f883d907aa4a4c2208f4f0706090415c917683e311b4111822b0db20de40f8446d82f608ac060859103ae0c7c8098383252508ae107822b0b1205ea1b0c03727f10a6e9e9817506660e220bdc5f5053605ec233429b8bea0a6c81688510e5e19741b0812088cf09a403840bba4ea02ea041c581010511960f587c488a3041c42e41f787d207da04cc1e7013111262c6855884f30c3c1b5407180e209e41f1c8dd275e168c931427980e21c5436c8279063e412451183df076219ec9424279841e21bc038c00f00e20ed413c829b85361974610427980e20ed40fec29b183501c60fe844908ca01c418f871f205a213c7a286b908a23dec1f184670cc611b413c44678f4a198c4da9441180d07f6224846500e21c7c816884f1e8a0ed42288f7b03f90f8e38f831f0446119c80941fd861a0f8c25289e910ce07f2252c9d910ce30d21f1c31f0e3e088c1f19013094a2d5c1c88a5d18110d8632e866306c2291a252c31f0e3e197c2368c4c86c30d845ac447386da0e840f8446588b21192236d0292781119e1c890291e9511961da84b3162101c61159013072201c222cc65d02411156414844487bf0f8493483de88a3070435292f10b261a84411934088974fdc4304449876a52d221ecd1d1a560a5464f41178112045a1dad32f076a4bbc9f7843d0db2182435586a924ce1ecc35981bd21521a8c22443b5887a0ed49f786d908960df41a1433982e20ce20fdc0fd03f511260b8837d08910d0e36883b706862cfa225c3b7045d0f8e1b6822307c5112635487be819b10d421080cc886f10dc304444784460db489b443da5de316400c44338b66199a218c50d0d9e2b74a2c442f8da61c8a1ddc54d0775109e15885b50d11108e926894881cf039c5ee85551361105e99f83cf070d092e125873901c60a2a0adc73902b5102e37783fe8813421424843cb805e00c42f942939d763a54a58829322723b72099c3cb0265101e273870482c301040b042e785ce0b9475a4405870e23dc1e043fb81e2516a1f5c023006e02940ad84a887cf26bc4a78ab687970f2c61b8407081630621e5c409081630121dfc57d292e31121ddc55513a90ee61fd8544875b14d41b3429188b20a420e9cf3303a63b2a1cccdb710fe00e21cbc1a7259d08ee2f6860a827f04fc11d4217842e364a0c1cead030638ca1a2c9cb1f5e03dc6fd4337866e185430b8ef0866f3a9c3098eb286033bec77584bd1bfd08ee77693251b51085e753846d1d55084607c8fe083a7196479c41bb85922a3a0b7c0ff042d04fe9938da708d2369209ccef11d66185c782412f8b0a4662066c739089502ee38e859c8107140c09783f10af500ae8f787a70e7900660b7802b1f4600640418b7316c215340e9408382de020a05ac4d30199020e04183b90169020e1cc80190176197404140bb873202d400c800f0dc2214442d872f0f9a19741088b3d16de2bdc5af83450d221a5c09b881b066d02d600c839903a6197c5a9854d16a9020ea4e8b5e8033020c32d80190715020e107801981061af400783bf0dba214442d872f0f9a00644098120803300ac52d80190056020c1df86bd001e1b74428872f072e213c3dc812101760ca4127893304a64cbc6318a63016a2b9463440bb803200ac04183bf0d7a003c36e88510e5e0e5c4278f450db206ec7d1891b016a0eec6218af5184d00660158fa301061af400786dd10a21cbc1cb801918060484609854d1212305c35e800f0dba21644128329075a1cc41e54019810600643318c5c803300ac04186bd001e1b74428872f072e3e8c18081210cc624f44a0854d12861af400786dd10b22094428880d0e5e093c93c8139027e02ec15284ff0e62470c20284bb096e08ec00c85cd231e3fd486543cb81760a921dfc02b14b6020c36c800f0056) (ReplayFast.packedGroup 6 0x12bc10541b78586364c01e8ead017216ac75585c50506062c39b873b0e861e0c2cf8e4b07d63a9418384af096a06da1f5c2c31b263ab401e85ab05061cdc3a1835da2223aaa161c10b1bde3aac1ae8ea5097a0b0c7538ead022239642e280b90b5603d488887470e961e0c3fc84f301a244240c0839d8a7238ca1aec2c31d4e044c05c8d2107de12247ca85310c4e1a22161c10b1bde3ab405c8eab05863a941ae84af096a46ac754435d9d5613440888e591d5a16ac0d987f30fe240543a19103062b042c6f7830781ea02aa161c1111cb2042c6f78eab097a118c0d942b19d5603d423087f3202a1e1a0b0ce9f1cf205848218e1a855f406c29a420b896a3aa425e91ab1d4907ee72581b7a0ce3aa2093c10b1b263a9c2d580f5008601ec39a8eab0fb61e1a05cceab01be036c06e8eaf09a602e42e18e59022215c408a8d931bde3a7c09385ab1d5603d49018534824f02e40938ea701b6037406f8eab1d5e170c72c85711bde12bc25a93471d51049e06d80dd01be3aac75785c31cb215c46f781271d5206dc06d80dd01be3aac2e18e590ae237bc08a8e9f01aa036c06e80df1d56170c72c85711bde04446c984d30b5603d44a28842824f3aac2e18e59022a3a7c06d80dd01be15c46f781111b2616ac093896702cd049e06e80d585760b0c15f8e79232a3a7205cceab1d5e134c2d580d51d4e02e46f781271cb2044408a8d931d3e00f40748ea9096a0ce40fd830725a103a60888d93007a045474f80e91d56134c2d580f5036e13cc96887f114aa1d0c42182bb057e16020dbceab01be12bc25e8abd1d49049e04b806b1d5616ac22880e91d56134c2d581271b26044c74f82dd1d3a02143f987f1202a1d0c0db8f171d5106de75580f501ba06dc70d8e79232a0aec05741b7895e12f465883f11d49049e0f28eab09a616ac07a80df024e1fcc40b84f3095e12d425e8ea91d4a0abc9624127807a16ac80d84c281d33acc0748e9f022a396403585ab1d56049c43087f30fde082c40a866d036d082e2d590151949049e72c80971d5616ac22840e9812e01ac75584d30b5603d406f80db1a420c14171812508a21fcc3f887ef1cb2406c3a187e701d2232c088816103de3a8c7258d93067238cc01e87771d5204ac0558177095e12f40ba8ea506ba36847b28790817303547538eaf01723abc75483ed021a39640f2810f1d3e01ac75584d30b5603d40938e9d26f2218a093cea9021e042c75580dd024e0584166919482c3364c52a81611cf1049e1f68eab09a616ac98740b9821e3a7c75584d30b5603d405c87350e7e1f6c3fc812709e604941f284af19623aca05cceab09a616ac07a80b909f1049e2d58eab09a6111205cc10d1cb201ac75584d30b561fcc3f79015017245f401440b9821e3a7c0858d931d56037c69082e105c63a8c75980b9094e4a9c1f283eb108a1c0430782b08173043c74f82dd1d3a0b8c759810b1b2602e475540d59d563abc26980d5024e3aa41fb820b1bde042c0878d931d3e0b8c16e80851d663a743f98cb1203602e605c84c1232e3a9452a831484173abc75584d304161d2c3fc808484173abc06a81271d520fdc06b839d1b26044c0888e9f1cb20b8c16e8eb31d3a32c42578f731c364d6c2c18e791c2a4db4120820a873b049c7548eab09a6113c74f81150739113e1fb85ab05c6021475987f31962406c2578769060e210a1cec1271d52033c75584d30b5603d422787350e7e20543fc839c889f396401e85ab0985049e75584d30b56113c3f987f120361d0c0938e9f021e04540898def1cb2364c01e84c385063ab2093c5ab1d56348417082e305ba3a8c7598e9d098637bc25a8e1b1cf209048888ea500c614d46c98111024e15dc72c412781be035c1f78489007211747b88621024d14d614c876889873a74755810b1b263ac42618e79059a3de2227c5ab1d5603d427984b51bde043c6578e9e81ab3aac75784d300fa37bc085810d010a364c72c8eab0b5603d42be80650fe61fbc80d8029000601ea042c5ab1d5603d427c407d9d563abc26985ab01ea025c03e8e3300ce07bc06a407d9d563abc26985ab01ea037c06e80d7010a396408887671b263a7c01e844f121e01f2227c5791b250ce66c9803d00ca3a7c04b8eab09a616ac07a84b503f613cc15f87ef1d3a232c0748e4b07063a8a042ceaf03ca025c75584d30b5603d404280d58fce03543f7856309e612bc25a85a2810b08242d580d71a4201946c981130b5a022424480851d5a174c43e8897030e4d34162844f0a7a14d470a8f6506721daa2d6c5d311d116ae7558ead0b53120475845a38a8e3aa22ceceab1d4e16362358eb088ff11fc7584487890e3ac22c4c5391d4d161e64e8e1b05760afc73c8581a32e3a722bec18b1d5915ee1c18e9c8af30a6474f4577a6b638522bace591b260fd40c290ef1c2915b63f793948acf335c379455988063992297c2bb041d14b615480f28a4b00349a0415b84c609940ad43b187623a1228fc6452089146e2c8892f06b1144663b851118ee0d6432e8c6c8a2b016408c45118cbe3072282c7b3014d0ace15982d48a0700fc2a944fd8ae6417a255c2691a3a102e4fb840b26963c24545440b94d64d2c573429180620a441cc43418d820d043dd8fa8877f0ca41ca8fa6825f1b7481686bb17f1020ea1284ab284a)) (q (ReplayFast.packedGroup 6 0x60c24181891c2a3f6475888e10dd200340428a3c812f071c1f78ea923023a9a049c0a51d4e348429f85c702c212bc8d540859b263ab424880b501a23aba03ec0fd128a02aa029c1770002014c22f84790126364a029cdef000639640bb8d2100a601f406c941e80fb000c72c8081097a03f44a2911080a7014c6c98e9f1bde0abc25e87450fe6210c70d878d05760afc73c85811d65014e6f7807d00aa014c73c8e151d6217fc25e8049010a1f5420a85191d5902163a2911080fb05dc03e408189aa134c75986c71d5d000e0bb80010afa364c0018e3302f2420c70a407d80023fb2014c4bd08dd000e2be8d9300023ab40c3808b1c2900060008def021e3a7c0018eaf015a396475585c309a616ac014891f0f0900a60008def0102043c74f810b00063abc0568e5903ca3aac2e1808501ea036c0d68213078a05dc75183570ae900060018eaf015a39640f28eab0b86134c2d580f5012e01f427987f10fde1fd43a18783035a084c05581770002011c01e80291cf2364c85b8e9f061202ba03eceab097a3a9403e8eab01be12bc25a92c51d5102b60018eaf01be036c06e8571022a37bc74f80d31c2a04143ba80ad0172392c0f59070815b04143a280db01ba037c2b88def0222364c01e807d1d5603d48688167015a3a9475484af258904160698e1501b6037406f85711bde04446c985ab20361ddc074c1891d59034e088811500063abc0e18e4b03d6238404280db01ba037c2b88def012e04446c9803d022a3a7c75580031d5e134c2d5834505c20b7408b8ea280fb158c75580031d5e01f4067c5bf1d5901f60698e59022a04440828def00063abc08680cf00fa0ce475380e91d51043607a8eab0b56000c75784d30b3620643fa84f881a73aac0018eaf09a6021407a80db0b8607940868ea301a638cc2cd881f0f0a084c0c08eac824f12f45759110821b000c7578eab021a06b41e28e9f0226364c7668eac821b000c7578eab0b56112a082ceab00063abc269808501ea036c087810d1d3e39642e181e50102034c75183c5035a1df440a859a81a704b40f2835702ea166c0bb881f0f0a084a040ceab00063abc0868e590b86042c07a8e3307ea0e3c3c0901b010102e604286ab0d4e1ab469082bf024d000e75580b91d4a000c0698d931a521cd439d87db0ec61e0c3c38ea70a723ab4719813121da3a8c725915303da385408281c31cb104162e2909681a7000c05c8ea51d5603d4085811101a637bc72c8ea70a723ab471985c506ba1d1c3c1838e8007000c0888e5901a63a9c29c8ead030238ca069c0b91d4a042c6f780491d5612f43c387dd0e860c52001c17701723a940428eab1b26034475384d101a604b489d8ead06ae4dec75180031bdd034e05c8ea51d56364c0688ea701be036c06e83f50ae237bc25e82b081a314e40c140b99d56041406980d109a23a9c29c8ead1c6605bc6c98183017105be1f7808501ae015c31c40b9810a1aac35386ad0b5603d406f80db01ba035c6908d93017239642b885ef1bde3a7c470803d122e44cc08f82bf1c96049e1aa8e9c8173364c75585c5017202066c985ab0eee02046f7810f11c104160828eac822f0dfc74e4105820a02140938d93022e062c0c181891cb20d5c7ec8e14824f021435386ad01ae015c093854507de18e2093c10b1bde015c04286a70d5a16ac75580d706ae04b429c8ab31d4e064470a804523023aa41f88638822f04140428eab1b26045c72c816f1c6614e47538e8d0f0644240ef812682df3aac08b8e5902621db43fc9394826304c40424117810a16ac06f80db01ba15c46f787770e6a1d8c08b8e33026343b4093c3811c95045e0428357025a088489d4105810a1aac35386ad0b563aac06f80dd01ae348475180031bde041472c81110bde364c74f82e11d5a045c0f481ed1c9638cc29c8ea7024e1ddc39a87db053e3c5c1f28ea909fa04c42578160824f06240e18e14822f364c01e8e9f012e16ac07a82991f5d04167518209020a364c089805707ba3ab40828d9302263a7c1e282e103c6000c6f78097010a16ac75580db01ae171408b8177030e060470a8e330a7243bc753864500d60f9422a4117812e084446d88d7022e21da082c1e3000637bc2d58eab007a3ab42e280d5850602e639d8783212d000e2d58eab01ea042c087810d1b263a7c72c83c503c63ab405c8003020902e62e2818b21120a0a042ceab017203546f780851d4a049c69084d509a2133c7598ea71d5214c429b84c12551049e06a8def1d5a0b0c6c9810d1cb2062c75585c50aa6021475280d51bde043472c82c31b2602e475580d71a42001401f80411c2a39e40938ea702b238cc29d853309bd049e06a8def021a396408782c31b263ab405c85ab01ea14e471988e103c2245a082c065020a15b2042cead0586364c06a8def021a39640c58eab0b8a043c74f80b90b56049c25f873b0e7e1e0c3fc81251d660214068816f07860f147518703273227d206ac2c31b263ab405c8eab060e3a9406a818326f6162206ac20b01ae037c05c80dd036e39642f78e9f0586364c2d580d4860f082c06b80df017203740db8e590bde3a7c1618d930b560c1c06ac0d519390c1e10580d701be02e406e81b71cb217bc1618d931d5a3aac690818303123854091853b0a7214cc86785c702c23a9a105c0b91d56) (q (ReplayFast.packedGroup 6 0x37626880051c2a0114234807d096a3aa425780fd0006171410c87f50f06084c2cf81e51c9613f47574077800a4d5c000805d09820fc421f80a52486037403b8ad304f21ce430440dd898246aa069c1c51bdd012622f800111120122029c0051c2a047439a87370ee21d0c0da800103d607a47578ea309ca18642eb805281a3065413040b9800a38543ba90ca816b3cf47e79100815f12bc25a843900ba37ba04bc003040607e4719838f1cb1024e694906d08ed010e0218282800b34849b080048117325c6c9406d81ee000c3bb80970e762c7c75740539d3a08b474f40499d56364c2418eac802307841c7806d0ef900263bb80f7228500160088eab1d5a0124752806100a6171472c8093015e38cc756800500123aac02985c508123962002c0091d56012475280531d5a171472c800508be000c26a84d109de02047598ea71d3e12247588d9302021cdc3a185870171014e0248ea51d5600240088053016a38cc04584d1099e3a9c7548489014a3ac404088e10dd2003c53240b580c2024e09180928117014c0028ea70116079c0744005800a3abc0fc80491d4a3aac0048003000212242748eb11b26009408180f305b60412045cead1d56002422f80031eda01b439a808b0726364a045d08500a701247528ead1d56002422f800300023964029848901163a9c71984d103c201b43f7821880db1f6c3b18445002a4062029cd931d5639640028eaf00923a94756800908be000c04b8def0392392c0ef91090f02401c029806c812f041c001803d0eee1cdc39d87430f0602ac906859f095e07ea029cd93000a3abc7568eab0006072472581df22121e0c29c8e8d1d4d00167568eab001200040028e330116364c04b80531cb1025e00880051c66048c0248ea500c2024e0c7815080a7117c2258ecc800b3aac756800908be000c0f780531b26024c3b180972032396400282ec80a7054c2c980491d4a014c004409388be024a04bc00301a1024e08184d30b7e423a029c4890a8101267568eab0012117c00080491d5e014c72c80931c66022c1788d928127041c26985bf0126392c08f833a812707240938dee80a703a40248eaf1d5a3aac0298e3309a616fc00181eb21da024c3b68ea7103e166c2b185651ee63aa2029c0010116014c6c94049812e396484280010012100c04b8e59016a38cc75580031b26012469440d18ec6043204bc4030012000404b8e33016b022c246409783c23aac756800322121dfc3a191111bde07243e18e4a812721a43c34053800607348a28dee80133ab400886e900123a940498d9308fa014c1238b6b026e025c5ce80b503962bfc194816324f102d600886e91d5a52ec492409780123a94756809300a6004437483e7124a111c690817b0df604ca029c01100121ba40498ea51d5a364c23e805302d2198441c8bfa80a700247528ead0126364c23e80110dd2249415d8d93000601d442581d11bdd01260e18735221e392a004c0491d4e000c75680971b2611c402984af1d56134405a81031cb200243f280d2801312bc0248ea70022000c78b84451d520024482807b228637ba05ac4d108e206cc3f9901520361114004828280a7012475384710022000c5b283f11d52014c78b8def0fc207340e487831cb2392c0ef80ada2123aaa04bc0610002023a024c01100c2435c1f7851b087100460018eab1d5a02d402480110296269a008ceab012e364c75680b5002238cc02480030b8a39640e18e4b21da3da439d80d0812f02d4049c00103b50126000847509063a946c98061011d00467568eab0b523ab475580111d4e02d428980030a723abc2df89a70abe063c40383d31cb1004605a8ead1d56144c0018d21088611a42808011024603742e285bf1cb23abc7b781cd031e3f6429d8d931bde21ec024803d00a63a9404b8ea9015a024a008c5011d5a3aac2348443016a38cc2a085450b261b5c36781111b263dbc72c85c500222c045f58b4707360ca41a0411180063a340ac8f691cb2043687680e8820b0c74074c1c31c9503767568eab08d202d42898003134e157c0c888091d1a364a036d0ed1c6501263c38049097a01b205ac14b0dd244948ea84291d623ab47558003016a12448c980dd268e3aa425a8def039a39642e289cd139e18ec4e940b5816a475206ec9b7137a18ec4dc40d38e7e03463bb80b9839a37ba042c31d1c65014e23883ed09ae4c3c3bb40039d56014c0bb90c900a6000c72c8085039a3852042c0e91b25014e04280530306364a029c0531d4a05dc05ac00104c102be0128eb0810b000c72c81f500a63a940bb8001015e05d4877801f1c2a021475681891b26122404640859bde000c72c81f502ee02bc8778e15008a02140ba801f00023a9c05a8ea92302117c0468216816b000c72c81f502ee000414d81f502ea00b417a83d50bae3c841fd86cf0e26081a057c085000639640bb8d2101b23ac40128def00a63a9404280af1c2a011413680031cb207d40bb84fb065a02d41f7851f1d5a015c0c48d92816b3ac401280011d4e11ac8c08ea90d161e4402b89071b26483c19b82f709ce42ba057c0531d4a018413680851bde000c72c81771a423ac4012800d015a00dc1f883ef1d523a9c5d384b508d61ba40a2841d179d02b603080d90a3d02160298ea51bde000c72c8177000209846c9803d1d5a) (ReplayFast.packedGroup 6 0x194c759401380523aa47538e330022014478b845f07da135c00980051c2a046c035809d000600049a190ed22a63abc7258ea3214639e4025804309361fac39382390af5010e00080a10a1e00a40214051800a385408d80291d520fb426b800300021f743f087e91ed2126c9a190ed22a63abc7258ea30142143c021c3832519004e7198ea700523aa40028e150006364c01f82171e2e1f843f28f690e7e15bc9b440119c663aac25780051c2a046c0148ea91d4e0fb4035800b1cb202740018001096a12c46f78ea52486071472581e70022042474f82cb059e3ab474e8e791eda08e4883401183ce001470a811b1d4e002c72c80291d5200443b290070ee613840da82db0aca3abc0fc857109da3acc17182e91d3e0b2c74e401183ce001470a800326d1002e001800b03ca3aac08385c304261e04021800b1d56170c08380151bde004c752800100a212bc02e80c30022027c10480291d52001470a83ef015e10ec289858f03aa01947198879007e0a02032c12b0c72192c13c84a480a3002c75585c3020e00a475484d903ca000c27b93f70425010e7558ea70b1a00a475483ed202a0a7c7554013802200546f7800b1d56170c0148ea90006024c140401180163aac2e1810700523aa426c80051c2a117c0088ea5009a0fa425884f30fe61f545788eac8023004c753845f00163aac2e181e5000a38542448ead0022364a009c45f00163aac0f280291d52000c1f68ead053e1f843c19108802300fc06a400b80523aa400584cf1d55002e7568eaf0412002c2438d931d56005403b8dee8017002c759806d1d46078c7568eaf00523aa404e80051c2a00040088d93007e03fc14180430e760bac3c1801b012e17147554011800a3854757800b1d6600040368ea300a2019c03282eb003607fc725811d040638cc0f18ead0412000c75580150b8a0b4c6f780111d4a004c75340679d5e01ac7538067073901960368ea31d5a078c0148ea9013a1f9c3be80030159002e00580151bdd010e032804280173ab475782090016121c6c980771d55002e0368ea305de078c75680291d5202740028e150016364c032803f01fe010e7e382828017002c752806d1d460bbc7568eaf041200140098ea700d63aac0f180291d5202740018fe48027122429c8396801701b475182ef03c63ab40148ea9013a001470a80030a32010c6c98013001602046f7807d011602d62588eaa811700a475483e9000a3854026800308221f5c3af8140810312e488a401380523aa404e8ead00da3a8c0f182ef0086364c0028e15002601f46f780f9097235943a7407d88be4aba009cead00da3a8c0098051820e3aaa009c0291d5202740f182ef0086364c1f480051c2a146402680030fbe1d3c8c4875d0faa3ff43be8411095e12e46f780510f6e0aec84d91011d3e004c91581f31d39010e032847d01fe3f1c021406d9d5a001470a80031d56171403685031b2501b67568eab00023abc00a8def013e143c759820900ee041c2e2806d1d4e00a475483ed1d6247ac80a87f3043101b6000809f0a1e3acc10280291d5213a403680f30bbe0b6c17a8e9d1d3e04943fb81f7103a3a9433783ef0912447a03bcead000a117c23492cf01163a9a036c0290002398c10285df251901260768eab1b26040c032800100923a8c0f68841010218046618e9c80930c0c1194029800a00546f7807d00a201dc0248ea509821224014404980fa0124725806d1d5e07ac0028e15023a00546f78ead000644043ac87630eaa38cc75582d3017101de0368eaf1d5a3a9c0028e150092392c08e80151bde000c05a80771d4901f603680531d5d01b600a8def00da030403e40b9a18e396203ec0051c2a3ab400a8def00da13047528519009a3aac23a84af0092392c08e800322021d843ec84150bea09a400280151bde01b42608ea51c2a0124725811d095e3aac0018ead2202013423a85190ec21f6420a8e790bfe3ac2036c06d1d4a0be427280051c2a0124725811d002a37bc75680031a4244043ac877100fa39640e784a9043e0ffc2b181b5018a079c0f4819d1c663a8c6c99119217d01f60028e151d5a0124725811d000644043ae80b880db005403b8dee809300546f780491d5e071472c857309ca4b1c7528eab1d5a01b425783fd08ea001470a8519009a0f941fb84111d4e1f543f981b280db00546f78ead1d56012475781c51cb217142b984e5258e3a9423a80051c2a1464001905f256e0f940648ea680933aac00a8def1d5a000c2df81c51cb2079408382130f0a1fe40368ea500922182036c1070b7e000c0f282130f0a1fe423a886080af000464b40539b263ab475580051c2a000c3c4402987e24d942a340159d5603f40028e15008a000c75680531d4a11d428c911100521d1400a91f880a73ab475580051c2a01140298ea9096a133c2d4807c80a703441f78ead1d56001470a8045000601240298eaf0b7e134c03e8553095e364c2a3805709124d92029c0d100923ab475580050002014c72c85c500da364c02b8489011a022e29c81a680a7034402483ef0002022c05280051c2a01140018777001212bc2a384fd0ac6014c72540d19d5a3aac07e80051c2a0114753846909a201f425784b51d520fc406e8e5929323aac75384d11d5a11a400180011d5e16fc2a984f91b261fbc26280d11c65)))) (q (q (ReplayFast.packedGroup 6 0x2601e801300020cf4001845f1b56002400b8dff00523b0a01ec00300260014005826d0dae1acc02d87390f5a3f0413386451eca107c1b340178012000c6d58013032600140058001067a17d422f824120a60cbc6ff8eeb007a1da40dd93110e6a1cdc76a8ef71fde1f4c16f827b002e104c257848e8013004c002800311c206ec01f817302d6004c00188e11b56064c002800b000201a413686d70d66117c761809b05ca0cfc3d984fb01660bd406c9209089239a470e8efb1bfe488c0c2845100123c0c18084c9065d00fe009800b0dae0cfc1b3400b8026000419e80030142028c04a809f014a00946ff8dab1d863bdc72780f705ca002c01f8e3b1e0a079c08f84da805343e43b4400b82d6117c0018013032600a400080a3004a3b0c1728dab013e37fc07b80a11c9e029477b80690dc600fc00584b3273614e44428eff1e06156c232403f81ca038c0098193106e1a02014c0a5004a3bdc04f8dff114612d477d4013800a000c22f823f0026183c22b80cb067a12ec01480a10146027c05280251bfe36ac7618ef71dde393c07b930909ae1f8480a8f69201e38ec1ad8ee303d2330a014c6b3002617a4002823f01962eec1514013800a4ea491e80e3047e0cbc3038005047e1aac236400580061834304932f085a00140218013120e10dc0b8824a8027001430485ed265e000c00981291121004e01f8029000a1b8c1da932f0a22182435480030d660c3c00980e301ca2554340866b04e9004e99786090d521acc18780430dc60c4c1da8511007e000c306842d0052004c00286a30d561ce40b8836b008a476c2eb82750cd6319c024820504e501262da8aba808b182435480430d4605c43994043800a18242f686ab265e000c14689071122010c18f84168087000c00286090bda4cbc14689070dc60dda01fc313076a1b8c6118029800a18242f686a30d561aa4306842d265e000c37186e50e2205544838891209e1a1401482ff106e1ce4079850702e20df41b592c91bd500a60028003265e18242f6871102aa241c35583f90e1a005678c825e80271c743fd8611163100163718313076a0fca001c0050c1a1824244842d265a409c001873902ca048c095916280070014306860909124cb41da86e3014600b404f802505ae000c45c819925f9001637180a900aa064c00a80050142028c04f80a501ae038c072802513da3fb4340817724ca49648248029067a05ac009909f21a9004e0098efb1dee37fc7618e4f1c76133c07e82e5013100a601280a506ee006477b892712aa125c4854005800a015435987390f5a165200ac00500aa005439c87ad043600dc12086890d0a044c38f92050319005602a80d71fda49948248015091200a200ac7fb002a1a12014c6070d563c6200ac0e501c6038405280a10dde1c4485d854110d64e04a0f4011805a00cc469400b9f2e04e2002c00518b24612002c6b3000a12243028431084a01540058fed216e04ec06d80df21861bbc5dd89f5010600441a68540802316ec0df90ba80171acc00284890c0a10c428680a903261b8c0b283cd0a8240d43538165003214441bb80a900263e5c09c84ed07762c6438e81dd204900162868055000a002c0b286070d561a8c9968f590e6600440a181a68023143401a802d006642140fc84cd026a1bbc2e78711187a057c32b85ba801702a4002826d006a064c02a86e321923fb487a80df230a0bf4253924f2192006428880131066292413b8b5a800b143401a802d006602a40c980550dc6122c22980050dae05c4322831106d608141cf800b01124b34079400b87420df2002c6e3000a05941bc40058916114c84f850d005a1b8c0028543001616e41bb8379230a1c5418b8089075e0f82005c48b08a6427c05481930dc62c6438f837b287a20f2002c0330d464b5a001c60d0c1210b413080d70e71000600180011d5d000e00980528003002c72c800500223aac0148ea9096a37bc00180131b26040c0e28e4b1d620094267800103f213a4079853905b60212002c0030026364c00a845f000a385401f8eab020601ec39f87f90052430475440158026364c00a8ea508fe005475280291d5202d40018005002a38547528ead0a32004c0148ea900863abc1f48d93007e002c72c84110fa21f643e7873f057a1ddc0698e4a8087005475280131b2600440028e15000614e429881a91d5a14ac28c847d134900567558eb1000a38540098d93007e00440148ea90006133c081848500f61cfc3fc80151c6614e427c80cf1d5d005600180131b263ac424280051c2a00fc081807b0e6a1d8c80d802500220fbc0058e5900024da487681ef1c963abc2748f950092067a009c01100ae3ab475580291d52001470a80031d4a01341f484750962146420887d710123ac40078560802316740058e59002a37bc75580110086040c009404380523aa47538f170fca1cfc0058e59002a37bc00880051c2a000c8d18013a18e364a008c011000a3854719811b00523aa475383ed09ae01ac0058e59013a004c3b287e90e86126424d80431d5e159472581c51bde011405580fb01621c9474f82bb046a0aac99f8e9c808738cc00880130eca1d0c02180510096392a028c00b1cb2001470a80a1038a1b1c6f78e9f008a03ec055404b8006434a021cea700523aa41f684d70022004c3b287e90936) (ReplayFast.packedGroup 6 0x24c32e89da8127024c28d89bc8127197c4f0408d8cb6011203fc21f075501d61d4889880970fbc5504039a6ae14048e9804b0b1e3e8c01c835f011a051c09b94bf1092019c03a8f7b0b3249f41bd8019012601fc1f7813e812701b45c68bfd17d22d3c1df8b08811b3dbc046810b03ad00e69ab81c9029e3e8c2c788490096019c7bd803906420c640cb8b7d06ea0ab403a859900320dd409b8093120e0b2413582430809024e0358a2d14f2299450583bf143900e69ab81c905b2053c0a380a1009a00e47cf87170096163c03a836080973dec025404da0aa0b62025d1d5085249f4033842b0832140412a804d028e212431c82b500fe10140e4804a8027229c00988d481130ddc28888331492004c5ad407f807218e49b840678b1e1ad436b80670a023d9403f83a304d5019e7d1807f06561b5c28086b50112019c1e586ae80cf019c8ea8501034610649ab814700720cac36b86b5049a0e340e482d68113019c28086b50db6013403f927c80cf163c2808529029e499c36b85010d6a019c0448fb711790226033832b253e022403f94bf0a021ad44558093012a17cc313928506f90256044832b253e019c2f8882e812702240b640678656022436b86b500cd0226933807f06561b5c28086b502e2475403090cf087600e41268fd680ff0a142c794bf00e90116044807f106e0bfc15486e5008a024c1de820e81270bfc37286b300c61814a658bbb0b6a033454c4089a98e022403f8711008a1b443598095012651cc93794cb0c0e475c078839f0a91024e41b82a9298e024c36886b306560edc2ca81f12865025641b860d02e20224372807f012e025413c820e812f1b4435984eb26de12a41ab815a812b17ac2004093851648f411d4089a98e1b9438880450b6e1bfc22e407f906e01fca6386e5008a0804a65845d021e02242569280811314242d99296805b0094492802c808b20dc0448044811700343704089885a106c32283b701124bcc36887111f7a1a340dc943281130edc386814c810f05ec1064085861a519456d4083863219f4343402d9dfe0cf405080a3014a394c76580831c8a0d4c1a78ebb1e2208f40f4802d1c5a04741b481b10dce074c3ba86f50f1e221c30792b4805b3bfc0418e450696028c7658353069e0b9c0b5809f1c0e00b4017833d010a48242c78501253e149c3029182810b3aec74a829320c647c2041c33d014226fc72940818a4204dc03982530a4501fe37282ff0a5901f600686dc80f71acc38892f080db01b44d640778b7a083a036c05d0cbe146c4d1406b80d6258432e896480d71b8c1ac895d0cbe2592022c0030925007e022844c8023007c00840698be2233a033c50b077101961a4842280bf17a435984a3005210bc1cc832b0521017632e802680b7196c01340579e3203ac6284055801a40b2013c37100ae2e2c02a8bf117de1ac4581871f25f23e7c38c805b17c22f545f1880f101a13fc02e87ff1042009c2bf83731351015602b8b8b0e3e08545f7800f205a21444068f9f17aa016c350805f0b2601546248be280bf213c7a282151f5a4ccc1c8892d17c1016e38f8f9f17aa4bc437d805b17c20a1c5e4405ba6c201545f1405780ae0f0c02d801917e1016e3858bc90e2e085402b8b49072a2fbc97c8f9f0e322f845ea8be3092e2974815940c80af016c02b8b8a80b711cc1b78b0313522fc41eb8867184a2f5202bc0570e160f5a02bc21517e21ae400686dd00ae21444278391101a3d1496c81af00b61c745f18bef042a0f5c00b8be1081e15ac32993c080b7015c1c892d9035e085435c800d0dba214440683d700b6005c7d88be317c249545ea4027842a0c7c92792f1004e08244398be080bb153c0cd405b80b6015c1b8405b87220854195800d0d721b7442d87cd06e20e1c1c481bd0b160ad45f7865f179203047ad84cb06621e4405f87e280af0854292805517c616649b0805911160f5a02ac5932396103a029c2c90d190146090865d0cbe2c9c28d8b0e809b1404203404b86320aca024c20106c9011600b835080534e3c304401780521c7400b820e80770cdc44f4029802e00a401d404394f627ec4f3825d143100fe4618a6d15d2095c599403d88163432004c3d9001100ee0e084210b2900a62c18029002e00ec37986a118a20adc1228e7f094100ee2b982448053160c379869f153d005e00b80c126c5005e1c2849f0ae602942c1851b018221d40fc85b508820ae482b401384ee0002005c0130e2e002a009c013002e30a2009cc2f001e30bc1da825300262d741278b14802f30bc1d28013802630c461687a90cbe1acc98c8bfe8027004c1958c2d185e003481688570f5220b400b8c2b0cd613d425b827107221b5c117837d06c5005e359832b0a5e2b04486932f0bd2098c0be40138e3e002e61687a90cbe1acc7a78bfe801325bc4bf825712c1001e0098193000a000c37186b308be0cf41368001001600f4004800d010e144430b803f0086282c0148df11ae637dc7e580171fde00e439a803b00be01fc8e38007027a294a021c009002600043718193001a144430b800b00060014359829d1b4a005c1978492807f004c13680050016002404382790dae3de49d840298026000c004800d00020cf42fa845f005236747e5879510621942014c009001a17d422f898e802f1b5c12183ad1ec9)) (q (ReplayFast.packedGroup 6 0x50e460f8cc9001205ac34f8001202e002c35982690042345c2418d1880431a7c000901700163e6c9aa9439183e1acc34d86b10d6a102c00d87210292358c2a2847921ae354a004c6b304d21ac41be8a8318ae33ec0158008802b1acc35884aa80031acc02c80010146027c012925b0052347469a8cbb000e0b0444388b7117622c43358d6e80030054000811312a50056000811300b23f7c12f80ef0dda2c62000c021004e000435880590d6609a462b8a8306fa102c0048015022a33ec015c18b1a89005634d86a1240a0d8c00c40018d420c8c00a86b1004e1acc02c826906360004049840b1912343491d8cf503163462000c0590042009c00086b304d2003468e80590042009c00086b30d6a00fc015802f043a1692017c027001a016435980090aaa35aa015c0590d66009c00486b509ba155435c800d04d2008434d86a11a8a0f3c1b58173087a1acc02c8467113a281428394412562295a000c6b10d6609a435a837919223434000840b0086002414a817b149a01e450240278042016435986b10d6a05dc013802b07860c6c191889504be09a4017800b03b2327c21e8d1d0082102c01f817b1a92293491d85511a0e138c825402f8056225434d86a10d3e1a6459885068057009c02c86ed209e1acc35886b504d2292c1bb8f9b1a1a4d54205822911f900a602c86b30d62009492d88cd1a39009e02c86a1004251b48a882f515360db482686ed0d3e1a141a38dea8043016401382f30d361a7c9bf8113004200bc0478f75051e0c940b58fbb0e6601d2013c2f300b20a3c14580210066019435086b50e92054489b9151233500762a7825a80171b8c014800b00b617d41d2802b07ad002e0188027003a00a4013800b014d00c601483b3064e19745f383a50242004442887fd0e5e20ac00780c100762f649ed80311ad100ee03383a48063145c040402b804e0154112806c805300c432d8027005600a2018c20f00572fec001805c80531994555401d811a029a003c0070015006e2a8802a800f001c1db8fbd045d001e00386d906fa0d0a005c019000f316497787150762178c10785e307c605ec2198715074e003c33f82090446089c003912d0d9e1c242c9801b00720074495800b0f7a4a4a00ed3f30b91002e0288c47181e273462e80910015001e01c8086800b4bbc001c4a318b21acc009801d0006001435686a70d560cac1998607005201243d98335220a2aca002c4a30d663164009804b003a017c2368e7f0006109c27484ed28e60df401d80a70a22001c00c40038026012c00180050d663164251801d00621aac2f4846c8063128c304805f249a0a2c3da93a8803b028c00e803101c622fc03d400398b2267c37181f90cb6015c2dd84e9014e000c24840058096004c0298003255e0114002927b05aa13a402f90a50d11001604a801300961b8c62c8003255e011400282d900320ddc85185111b3e00ea029c0530dc6012c0098c59000a0ddc470806f03560c6410183c1283e1412002c4a30d660012029cc5900261b8c025859309461acc0298377000b22fc19586d728da05f402f839f02d61aa41248733000a0b443444053a97606ac00c8a1d02a6282c51688a514f1012e25186b3009622fc195817d0d5217ac029827902e21702029c4a30d66012c19588bf02fa17a42f58013106a0014029404b8946012c8fd828d283e017a025c01300964cbc00286090bd620d4029c4350e2e029a025c01300fa49ec02580ed00a600d403f4053a4f6099462c801304f206f43d8404b8026316403e927b00be094c122808300a60b343778717011201a430284cb009501a662c801906ee181c03490e5000623841f9406986ee000400c8511263a3e5c01d80691b3e22244704089806a1412041d27b00263164202833300ff1ecc579892f014d01f613284a318b21acc18c82c9080a1ab435386ab0c0e01ec1f7853e80f7101435586a70e46063407083c080d328745058a2d126a29e2009c07b18b2023400c865b017a1b9400989df273a507c1e840138e22023462c83f90d8a1b9405e808309460a24366851100260f4200fc017003e091495c86cf0e59015e2c2851b00fd012e00c8088808b3d4c447860c8057155c005401180560114008865b001a01f435d86b7205a012c637865d18f1012e195865b058a02ec22b8069262e012c21f806700ad012e018894b219d00ae00686e1008a40b4008804b011600ac52d80e680970114008865b001a1b8481680270aa2157461c89dd127225349e582250095022e03e86bb001a1b848168bf90aa2199461f806715dd01162d38011808a022c033800d0dc201f435d902d15c2155c04d80110a5e2bba04dc52f1559004628086b50b42115c80b8069002205cc04d80e524d616ea04dc50103462394162408b801a1b8403e86bb205a1b645b5822b04de05ac22b901700d221ac28481a5204a038498b8156808b0034370807d0d760114424809b00161544123808b18b61974631409b808a0034370807d0d7640b436c854d0aae0a5c04591ed0cba30ea045c6751f7a1b3422b94bd034a0d6c2a5405580aa162c38e82590a2a1bca02ac5f5048e003404d805510a204ba02ac1770bea091c04d885100aa022c01580e68137116432e8637027a16645ec409987220f7a041c7110105025e007840a812b1b4c973409393c2) (q (ReplayFast.packedGroup 5 0x264a024011800e083c011800100220cac4278f45004e009400493390b0a07041c886932369009e00681fc804b214c006859714a24ccc01c8c35092e3002011c20f010a0006011801906560002006c00d00720092006c3a50036009c003800d005200ac32e8663148e2e44090801110b61f344058137046100ae32e8acc8053009c00486630cba004400385f50656021461085972666300a006c02700e219740068663004e300a006c253004a009c006801110a200a4206865d08b218dc09e8473137500a632e86030241009e01283a5065602ec00040258bea0e2a00fc01f176a006c9e2401f803e008605b8ad4803f31d400d802518be007c107802107921f243e38ad5101a3d1400b8e5f0dfa002424a868e8043082401283c315aa008443a402584a20e545bc832b15aa00060008e5e8043317c5da8591035e07040de801f001200941e3830500422b9c0608441099601343c884c6804b1f243e3880d1e8a3e0c2b4402186162ed200fc5bd0b26472c06340018002007a005c00123810026371802100160064000827f00020054012832b26c21974004801f1cbd00960008595007200049b080030016004442887fd0e5e20ac0068025189a0cac090801f184e1564040402580060a92010c02104fa008e00086fa80434fbc000800b00421bec233402180020aec37d80091899002e0028c4f0016198c606401b80024d8200ac0010b29002e493849d00164f2400a806300c201ca00ac00101824d842c88639003e131a005c49d006e00d401183308013197c55880031811000608c800900161a8400a869b00420d8c1ed801b02e605ac00086f10d3a1bb435886b5290618d422d85390baa00b4283402180160e84004401b802a002c00480010d361a841b383cf27cd00560058271067a00241e183050d6200541e783db06da0d4c00d8d4d1a0e339c0f18021012601ac0ae8011200e215c3c08797009e0a9a010c6f10dda05fc0bc8c9f2272159a00dc00b002a0d4c004836d07b61acc358800d01260164134840b19ea336c0bf8179191244e466240158016352400680590d661ac4134803c80171acc02c82690d62002c6a480971a19002e0048323112a0c6c34e8001122203cc35886b50d3e0de469282a100160054007801b1ad50056359805904d21ac420580151a2e002c2408d188013002402c82fb0d620ddc35982691a1a102c1638043000e147401f83951a75002617d869b0d421ac400482f505e650ca004c33d00021acc34f8059183e41341348f9b064a50e466480f5001205dc0b59355202e002c0108c7f1912321c6418c99008e06840f084f108f602aa010c0591f36) (ReplayFast.packedGroup 3 0xdc6006c1078003000a19740004005802a00e40028009000e005c0114007800a00240078057002e00a2002c007001a158c00d80250022006427f800b004200140138029003a00ac72f93c9092a3dcc11b929510d62044a0080128003000400f402b8002024a014c00115a9009e0008250804b00049ff402380022aea010c001177900660008c40802700045c040118002319a007c00112a900360008c7c8017316400080770bc6319a003c01b0002083c00980208003001c0008003041d001e32d80018036001c006820f00460004008801900161c7c18f8585001207f400c800f0db2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35817 : (runProg 6 (evenMask 217) (s35817,get4 s35817 0) p35817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h54 h64 h78 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R (R Z5078 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z5711,Z1706,Z1706⟩,⟨(R u54 Z2579 54),(R Z7020 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z166,Z4031,Z166,Z166⟩,⟨Z942,(R Z5197 u90 90),Z942,Z942⟩,⟨Z1835,Z5958,Z1835,Z1835⟩,⟨(R Z2877 u117 117),Z7500,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4516,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5356 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6330 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3255,(R (R Z7765 u28 28) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z553,(R Z4794 u90 90),Z553,Z553⟩,⟨(R u93 Z1485 93),(R Z5504 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2380 126),(R Z6791 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z795 78),(R Z5115 u84 84),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1746,(R Z5749 u117 117),Z1746,Z1746⟩,⟨Z2651,(R Z7154 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z983,Z5246,Z983,Z983⟩,⟨Z1902,Z6030,Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R Z7586 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4622,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1224 120),(R Z5391 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6410 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z7820,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z589,Z4837,Z589,Z589⟩,⟨(R u93 Z1580 93),Z5626,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2428 107),(R Z6837 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z5138 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R Z5784 u117 117),Z1764,Z1764⟩,⟨Z2674,(R Z7281 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z293 78),(R Z4295 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1082,Z5270,Z1082,Z1082⟩,⟨Z1957,Z6106,Z1957,Z1957⟩,⟨(R u57 Z3031 57),(R (R Z7648 u28 28) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4679 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1363 u28 28),Z5443,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6546 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3372⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4862,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1604,Z5652,Z1604,Z1604⟩,⟨Z2461,(R Z6881 u116 116),Z2461,Z2461⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z887,(R Z5173 u84 84),Z887,Z887⟩,⟨Z1819,Z5842,Z1819,Z1819⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7442 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4452,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5297,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6194 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7737 u28 28) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z520,(R Z4762 u84 84),Z520,Z520⟩,⟨Z1388,(R Z5469 u117 117),Z1388,Z1388⟩,⟨(R Z2266 u43 43),(R Z6658 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3420⟩,⟨⟨(R u7 Z710 7),(R Z4899 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u94 94),Z5681,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2512 57),Z6898,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R (R Z5084 u84 84) u90 90) u117 117),Z758,Z758⟩,⟨Z1724,Z5726,Z1724,Z1724⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7043 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z185,(R Z4124 u84 84),Z185,Z185⟩,⟨(R Z964 u84 84),(R (R Z5204 u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z7527 u28 28) u108 108),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4540 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R Z5361 u90 90),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6350,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3260 u125 125),Z7779,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z561,Z4802,Z561,Z561⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5591,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z6801 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z799 78),(R Z5122 u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨Z2657,(R Z7161 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z268 u14 14),(R Z4187 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1023,(R Z5254 u117 117),Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z6050,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4650,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5399 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u108 108),Z6438,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,(R (R Z7828 u108 108) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z596 u108 108),Z4843,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1584,Z5631,Z1584,Z1584⟩,⟨(R u107 Z2432 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z5146 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),(R Z5819 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2681,(R Z7305 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4299 u90 90) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R Z1975 u118 118),Z6122,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7680 u104 104) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4695 u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨(R u107 Z2241 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3378⟩,⟨⟨(R u78 Z683 78),Z4877,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5657,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6886,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1823,(R Z5849 u117 117),Z1823,Z1823⟩,⟨Z2825,(R (R Z7451 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4485,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5302,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6234,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7744 u28 28) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4767 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1392,(R Z5484 u117 117),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6690 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u7 Z719 7),(R Z5060 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5691,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u14 14),(R Z5091 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1734,Z5733,Z1734,Z1734⟩,⟨Z2616,(R Z7080 u116 116),Z2616,Z2616⟩⟩,⟨⟨(R Z191 u84 84),(R Z4148 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z969,Z5212,Z969,Z969⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5990 u28 28),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u57 Z2941 57),(R (R Z7559 u104 104) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4567,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),(R Z5367 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7792 u108 108) u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z574,Z4826,Z574,Z574⟩,⟨Z1553,(R Z5604 u117 117),Z1553,Z1553⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6807,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z803,(R Z5128 u84 84),Z803,Z803⟩,⟨Z1756,Z5773,Z1756,Z1756⟩,⟨(R Z2661 u116 116),(R Z7200 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z272 u14 14),Z4236,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1049 u29 29),Z5260,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1925,Z6074,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4658 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5406 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2226 107),Z6462,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R (R Z7835 u104 104) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4848,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1589,Z5638,Z1589,Z1589⟩,⟨(R u107 Z2438 107),(R Z6864 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R (R Z5153 u84 84) u117 117),Z859,Z859⟩,⟨Z1794,Z5827,Z1794,Z1794⟩,⟨(R Z2692 u56 56),(R Z7381 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4342,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5287,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z6142,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3057 121),(R (R Z7693 u28 28) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4707,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1374,Z5453,Z1374,Z1374⟩,⟨Z2256,(R Z6610 u104 104),Z2256,Z2256⟩,Z3385⟩,⟨⟨(R u78 Z696 78),(R Z4885 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1638,Z5662,Z1638,Z1638⟩,⟨(R (R Z2501 u104 104) u108 108),Z6890,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5185 u84 84),Z917,Z917⟩,⟨Z1827,(R Z5858 u117 117),Z1827,Z1827⟩,⟨(R Z2849 u56 56),(R (R Z7481 u104 104) u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4492,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5308 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z6254 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3205 126),(R Z7753 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4780 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1430,Z5489,Z1430,Z1430⟩,⟨Z2332,Z6713,Z2332,Z2332⟩,Z3441⟩,⟨⟨(R u7 Z725 7),(R Z5067 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5696,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6972 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z785 78),(R Z5096 u84 84),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1740,Z5741,Z1740,Z1740⟩,⟨Z2632,(R Z7126 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z5236,Z976,Z976⟩,⟨Z1893,(R Z6010 u104 104),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7564 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,(R Z4575 u117 117),Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z5377 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2151,(R Z6386 u108 108),Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z7812 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z580,Z4832,Z580,Z580⟩,⟨Z1563,Z5611,Z1563,Z1563⟩,⟨Z2411,(R Z6816 u116 116),Z2411,Z2411⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z5133 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5778,Z1760,Z1760⟩,⟨Z2665,(R (R Z7253 u28 28) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z289,Z4248,Z289,Z289⟩,⟨(R Z1072 u117 117),(R Z5264 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,Z6090,Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R (R Z7625 u104 104) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z450,Z4675,Z450,Z450⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5413 u90 90) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R Z6526 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3353,(R (R Z7851 u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4854,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1594 93),Z5645,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2446 107),(R (R Z6876 u104 104) u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,(R Z5167 u84 84),Z877,Z877⟩,⟨(R u107 Z1805 107),Z5837,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,(R Z7413 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5292,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z6174,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7721 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4752 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1381,(R Z5460 u117 117),Z1381,Z1381⟩,⟨Z2260,Z6626,Z2260,Z2260⟩,Z3412⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4890 u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1642,(R Z5668 u117 117),Z1642,Z1642⟩,⟨(R (R Z2505 u104 104) u108 108),Z6894,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3641⟩⟩,⟨⟨⟨Z162,Z4002,Z162,Z162⟩,⟨Z935,(R Z5192 u84 84),Z935,Z935⟩,⟨Z1831,(R Z5865 u117 117),Z1831,Z1831⟩,⟨(R u120 Z2858 120),(R Z7491 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4498 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z5323 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),Z6302,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7759 u28 28) u104 104) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z547,(R Z4789 u90 90),Z547,Z547⟩,⟨(R (R Z1444 u84 84) u90 90),Z5497,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R Z6754 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3447⟩,⟨⟨(R u71 Z740 71),(R Z5072 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5701,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2567 54),(R Z6995 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z5081 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5713 u117 117),Z1712,Z1712⟩,⟨(R Z2584 u58 58),(R Z7025 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z178,(R Z4034 u117 117),Z178,Z178⟩,⟨Z943,(R Z5198 u90 90),Z943,Z943⟩,⟨Z1836,Z5962,Z1836,Z1836⟩,⟨(R u120 Z2913 120),(R Z7512 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4526,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5357 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z6334 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,(R (R Z7766 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z555,(R (R Z4795 u90 90) u117 117),Z555,Z555⟩,⟨(R u93 Z1487 93),(R Z5505 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2382 126),Z6793,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z796 78),(R Z5119 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1749,Z5752,Z1749,Z1749⟩,⟨Z2652,(R Z7156 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z986,Z5248,Z986,Z986⟩,⟨Z1908,Z6034,Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4631,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),(R (R Z5393 u90 90) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6418,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,(R Z7821 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z593,Z4838,Z593,Z593⟩,⟨(R u93 Z1581 93),Z5627,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2429,(R Z6839 u28 28),Z2429,Z2429⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z5142 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5785 u117 117),Z1765,Z1765⟩,⟨Z2675,(R (R Z7285 u104 104) u116 116),Z2675,Z2675⟩⟩,⟨⟨Z296,(R Z4296 u90 90),Z296,Z296⟩,⟨Z1088,Z5271,Z1088,Z1088⟩,⟨(R (R Z1971 u104 104) u118 118),Z6110,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4680 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1364 u28 28),Z5444,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z6550 u28 28) u104 104),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3373⟩,⟨⟨(R u78 Z679 78),(R Z4864 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨Z2463,(R Z6883 u116 116),Z2463,Z2463⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R (R Z5174 u84 84) u117 117),Z897,Z897⟩,⟨Z1820,(R Z5843 u117 117),Z1820,Z1820⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7447 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4470,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6198,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7739 u28 28) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z522,(R Z4763 u84 84),Z522,Z522⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2295,(R (R Z6674 u104 104) u108 108),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R u7 Z713 7),(R Z4900 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u94 94),Z5687,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2515 57),(R Z6899 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z768,(R (R Z5086 u84 84) u90 90),Z768,Z768⟩,⟨Z1726,(R Z5728 u117 117),Z1726,Z1726⟩,⟨(R Z2611 u118 118),(R Z7051 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4131 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),(R Z5206 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5978,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z7529 u28 28) u116 116),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4548,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,(R Z5362 u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6354,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3261 u125 125),(R Z7780 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z564,Z4807,Z564,Z564⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5592,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6803,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z800 78),(R (R Z5123 u84 84) u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1753,Z5769,Z1753,Z1753⟩,⟨Z2658,(R (R Z7165 u104 104) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R Z269 u14 14),Z4226,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1030,Z5256,Z1030,Z1030⟩,⟨(R Z1922 u117 117),(R Z6062 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4652,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5401 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2186 u108 108),(R Z6442 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,(R Z7830 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z597 u108 108),Z4844,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1585,Z5632,Z1585,Z1585⟩,⟨(R u107 Z2433 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z5150 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z5823,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2682,(R Z7322 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4300 u90 90) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,Z5276,Z1105,Z1105⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6130 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),(R (R Z7683 u108 108) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4702,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨Z2253,(R Z6586 u108 108),Z2253,Z2253⟩,Z3380⟩,⟨⟨(R u78 Z687 78),Z4881,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5658,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5181 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1824,Z5852,Z1824,Z1824⟩,⟨Z2836,(R Z7459 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),Z4486,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5303 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6238,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7746 u28 28) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4768 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6694 u108 108) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨(R u7 Z720 7),(R Z5061 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),Z5692,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2541 121),(R Z6942 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z780 u14 14),(R Z5092 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1735,(R Z5734 u117 117),Z1735,Z1735⟩,⟨Z2619,(R Z7091 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R Z192 u84 84),(R Z4150 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z971,Z5214,Z971,Z971⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5994,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u57 Z2945 57),(R Z7561 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4568,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u56 56),(R (R Z5369 u90 90) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨(R u126 Z3293 126),Z7795,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z575,Z4828,Z575,Z575⟩,⟨Z1558,Z5606,Z1558,Z1558⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,(R Z5130 u84 84),Z809,Z809⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨(R Z2662 u116 116),(R Z7217 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z286,(R Z4237 u117 117),Z286,Z286⟩,⟨(R u93 Z1051 93),Z5261,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u54 Z1927 54),Z6078,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4660 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5407 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2228 107),(R Z6478 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3339,(R (R Z7838 u108 108) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4849,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u93 Z1590 93),(R Z5639 u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2439 107),(R Z6865 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z5155 u84 84),Z864,Z864⟩,⟨(R u107 Z1796 107),Z5831,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u54 Z2722 54),(R (R Z7393 u108 108) u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4352,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R Z5288 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),(R Z6150 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7694 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z493,(R Z4714 u117 117),Z493,Z493⟩,⟨Z1375,Z5454,Z1375,Z1375⟩,⟨Z2257,(R Z6614 u108 108),Z2257,Z2257⟩,Z3386⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4887,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1639,Z5665,Z1639,Z1639⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6891 u28 28),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z922,(R Z5186 u84 84),Z922,Z922⟩,⟨Z1828,(R Z5859 u117 117),Z1828,Z1828⟩,⟨(R Z2850 u56 56),(R (R Z7484 u108 108) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4494,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5309 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z6258,Z2052,Z2052⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R (R Z7754 u28 28) u104 104),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4782,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1439,(R Z5490 u117 117),Z1439,Z1439⟩,⟨Z2336,(R Z6721 u28 28),Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u71 Z733 71),(R Z5068 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5697,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R Z6992 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z787 78),(R (R Z5098 u84 84) u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1741,Z5742,Z1741,Z1741⟩,⟨Z2634,(R (R Z7133 u28 28) u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,Z5239,Z977,Z977⟩,⟨Z1894,(R Z6014 u108 108),Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R Z7566 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4576 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),(R (R Z5378 u90 90) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6390,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3303 126),(R (R Z7813 u108 108) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z583,Z4833,Z583,Z583⟩,⟨Z1571,(R Z5613 u117 117),Z1571,Z1571⟩,⟨(R Z2423 u43 43),Z6817,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3822,Z35,Z35⟩,⟨(R u1 Z821 1),(R (R Z5134 u84 84) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,(R Z5779 u117 117),Z1761,Z1761⟩,⟨Z2668,(R (R Z7255 u28 28) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z290 78),Z4252,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨(R u54 Z1936 54),(R Z6094 u116 116),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3020 57),(R (R Z7628 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z454,Z4676,Z454,Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5414 u90 90) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),(R Z6534 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3355⟩,⟨⟨(R u78 Z629 78),(R Z4855 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1595 93),Z5646,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2451,(R Z6878 u108 108),Z2451,Z2451⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z879,(R (R Z5168 u84 84) u117 117),Z879,Z879⟩,⟨(R u107 Z1808 107),Z5838,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2745 u61 61),(R Z7418 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4441,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5293,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6178,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7725 u104 104) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4756 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨Z2261,(R Z6634 u104 104),Z2261,Z2261⟩,Z3413⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4892,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1649,Z5670,Z1649,Z1649⟩,⟨(R (R Z2506 u104 104) u108 108),Z6895,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3642⟩⟩,⟨⟨⟨Z163,Z4004,Z163,Z163⟩,⟨Z938,(R Z5193 u90 90),Z938,Z938⟩,⟨Z1832,Z5868,Z1832,Z1832⟩,⟨(R u120 Z2859 120),(R Z7496 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5346 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2056 u56 56),(R Z6310 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R Z4791 u90 90),Z548,Z548⟩,⟨(R Z1445 u84 84),Z5498,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2346 u125 125),Z6779,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3449⟩,⟨⟨(R u71 Z742 71),(R (R Z5073 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5703 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2572 54),(R (R Z6996 u28 28) u104 104),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R (R Z5082 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,Z5715,Z1717,Z1717⟩,⟨Z2596,(R (R Z7029 u104 104) u116 116),Z2596,Z2596⟩⟩,⟨⟨Z180,(R Z4036 u117 117),Z180,Z180⟩,⟨Z958,(R Z5201 u90 90),Z958,Z958⟩,⟨Z1837,Z5966,Z1837,Z1837⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7520 u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4535,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5358 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6338,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3258 u125 125),(R (R Z7768 u28 28) u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z557,(R Z4797 u90 90),Z557,Z557⟩,⟨(R u93 Z1490 93),Z5588,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6795,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z797 78),(R Z5120 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1750,Z5762,Z1750,Z1750⟩,⟨Z2655,(R Z7158 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z989,Z5251,Z989,Z989⟩,⟨Z1919,Z6042,Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R Z7589 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4635 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5396 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,Z6422,Z2171,Z2171⟩,⟨Z3319,(R (R Z7823 u104 104) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z594 u108 108),Z4839,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u93 Z1582 93),(R Z5628 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2430,(R Z6841 u28 28),Z2430,Z2430⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z5143 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z5788,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2676,(R (R Z7288 u108 108) u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4297 u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),Z5272,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6114,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3045 121),(R Z7671 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z470,Z4686,Z470,Z470⟩,⟨(R Z1365 u28 28),Z5446,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z6554 u28 28) u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3375⟩,⟨⟨(R u78 Z680 78),Z4866,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1614,Z5655,Z1614,Z1614⟩,⟨Z2472,Z6884,Z2472,Z2472⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z5176 u84 84),Z909,Z909⟩,⟨Z1821,Z5846,Z1821,Z1821⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7448 u28 28) u104 104),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4474,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5299 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z6218 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3119 u116 116),(R Z7742 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4764 u84 84) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1390,Z5472,Z1390,Z1390⟩,⟨Z2310,(R Z6678 u104 104),Z2310,Z2310⟩,Z3424⟩,⟨⟨(R u7 Z714 7),Z4903,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨(R u57 Z2516 57),Z6900,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z777,(R (R Z5087 u84 84) u90 90),Z777,Z777⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7066 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z189,(R Z4142 u84 84),Z189,Z189⟩,⟨(R Z967 u84 84),(R Z5207 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5982,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z7535 u108 108),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4564,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z5363 u90 90),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3263 u125 125),(R Z7785 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4809 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5596,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z6804 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z801,(R Z5125 u84 84),Z801,Z801⟩,⟨Z1754,(R Z5770 u117 117),Z1754,Z1754⟩,⟨Z2659,(R (R Z7168 u108 108) u116 116),Z2659,Z2659⟩⟩,⟨⟨Z270,Z4232,Z270,Z270⟩,⟨(R Z1044 u29 29),Z5257,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1923 u117 117),Z6066,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4654,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5402 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z6446,Z2187,Z2187⟩,⟨Z3326,(R Z7832 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z598 u108 108),(R Z4845 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1586,(R Z5634 u117 117),Z1586,Z1586⟩,⟨(R u107 Z2434 107),(R Z6852 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z5151 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z5824 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2686,(R Z7341 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z310 7),(R Z4308 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,Z5285,Z1108,Z1108⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z7688 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z481,Z4703,Z481,Z481⟩,⟨Z1372,(R Z5450 u117 117),Z1372,Z1372⟩,⟨Z2254,(R Z6594 u116 116),Z2254,Z2254⟩,Z3382⟩,⟨⟨(R u78 Z689 78),Z4883,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5659 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6888,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u90 90),(R Z5182 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨Z2843,(R Z7472 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),Z4487,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5305,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6242,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z531,Z4769,Z531,Z531⟩,⟨Z1426,Z5487,Z1426,Z1426⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6702 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u7 Z722 7),(R Z5063 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z6944 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z782 u14 14),(R Z5094 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1738,Z5738,Z1738,Z1738⟩,⟨Z2620,(R Z7097 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z194,(R Z4152 u84 84),Z194,Z194⟩,⟨Z973,Z5216,Z973,Z973⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R (R Z7562 u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4571,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1208 u56 56),(R Z5375 u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2140,Z6378,Z2140,Z2140⟩,⟨(R u126 Z3294 126),(R Z7799 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z577,Z4830,Z577,Z577⟩,⟨Z1560,Z5607,Z1560,Z1560⟩,⟨Z2403,(R Z6813 u104 104),Z2403,Z2403⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R Z5131 u84 84),Z811,Z811⟩,⟨Z1758,(R Z5775 u117 117),Z1758,Z1758⟩,⟨(R Z2663 u116 116),(R Z7236 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4239 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u93 Z1054 93),Z5262,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1928,(R Z6082 u104 104),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7601 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨Z1296,(R (R Z5408 u90 90) u117 117),Z1296,Z1296⟩,⟨(R u107 Z2230 107),(R Z6486 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3351,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z625 u29 29),Z4852,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),Z5641,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2440 107),(R Z6867 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z5156 u84 84),Z869,Z869⟩,⟨Z1797,(R Z5833 u117 117),Z1797,Z1797⟩,⟨(R u54 Z2725 54),Z7398,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5290,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R Z6154 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,(R Z4716 u117 117),Z499,Z499⟩,⟨Z1376,Z5457,Z1376,Z1376⟩,⟨Z2258,Z6618,Z2258,Z2258⟩,Z3388⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4888,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1640,Z5666,Z1640,Z1640⟩,⟨(R Z2503 u108 108),Z6892,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R Z3979 u84 84),Z141,Z141⟩,⟨Z924,(R (R Z5188 u84 84) u117 117),Z924,Z924⟩,⟨Z1829,Z5862,Z1829,Z1829⟩,⟨(R u120 Z2856 120),(R Z7488 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z334,Z4495,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5312,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z6294,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3211,(R (R Z7755 u28 28) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z540,(R Z4786 u90 90),Z540,Z540⟩,⟨(R (R Z1441 u84 84) u90 90),Z5492,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2339,(R Z6738 u28 28),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u71 Z736 71),(R (R Z5069 u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5698 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6993 u28 28),Z2560,Z2560⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z788 78),(R Z5100 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1743,Z5745,Z1743,Z1743⟩,⟨Z2635,(R (R Z7135 u28 28) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,Z5241,Z980,Z980⟩,⟨Z1898,Z6018,Z1898,Z1898⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4582,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5380 u90 90),Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6394 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7814 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z584,(R Z4834 u117 117),Z584,Z584⟩,⟨Z1578,Z5615,Z1578,Z1578⟩,⟨(R Z2426 u43 43),(R Z6819 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨Z2669,(R Z7263 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z291 78),(R Z4266 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1077,Z5267,Z1077,Z1077⟩,⟨Z1937,Z6098,Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z7630 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,(R Z4677 u117 117),Z456,Z456⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R Z6538 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3357⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4857,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1597,(R Z5648 u117 117),Z1597,Z1597⟩,⟨Z2454,(R (R Z6879 u108 108) u116 116),Z2454,Z2454⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,(R Z5171 u84 84),Z882,Z882⟩,⟨Z1814,(R Z5839 u117 117),Z1814,Z1814⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7421 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4442,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5294 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6182,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7728 u108 108) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4757 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,Z5466,Z1386,Z1386⟩,⟨Z2262,(R Z6638 u108 108),Z2262,Z2262⟩,Z3415⟩,⟨⟨Z705,Z4893,Z705,Z705⟩,⟨(R Z1653 u94 94),Z5671,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2507,(R Z6896 u104 104),Z2507,Z2507⟩,Z3644⟩⟩,⟨⟨⟨Z164,Z4021,Z164,Z164⟩,⟨Z940,(R Z5195 u90 90),Z940,Z940⟩,⟨Z1833,(R Z5871 u117 117),Z1833,Z1833⟩,⟨(R u120 Z2860 120),Z7498,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4508,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6314,Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7763 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R Z4792 u90 90),Z550,Z550⟩,⟨(R (R Z1446 u84 84) u90 90),Z5501,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6780,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),(R (R Z5075 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5707,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2573 54),(R (R Z6997 u28 28) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,(R (R Z5083 u84 84) u90 90),Z754,Z754⟩,⟨Z1723,Z5725,Z1723,Z1723⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7032 u108 108) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z182,Z4042,Z182,Z182⟩,⟨Z961,(R Z5202 u90 90),Z961,Z961⟩,⟨Z1838,Z5970,Z1838,Z1838⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7522 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4536,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1183,(R (R Z5359 u90 90) u117 117),Z1183,Z1183⟩,⟨(R u121 Z2119 121),(R Z6342 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3259 u125 125),(R Z7772 u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z559,(R Z4798 u90 90),Z559,Z559⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5590,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6796 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z798 78),(R Z5121 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1751,(R Z5764 u117 117),Z1751,Z1751⟩,⟨Z2656,(R Z7159 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z247,(R Z4184 u84 84),Z247,Z247⟩,⟨(R Z995 u28 28),Z5252,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1920 u117 117),Z6046,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5397 u90 90),Z1235,Z1235⟩,⟨(R Z2183 u108 108),(R Z6434 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3321,(R (R Z7825 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z595 u108 108),Z4842,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u93 Z1583 93),Z5630,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2431,(R (R Z6843 u28 28) u104 104),Z2431,Z2431⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R Z5144 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨Z2680,(R Z7290 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4298 u90 90) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R Z5273 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6118,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3046 121),(R Z7676 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4688,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1368,Z5447,Z1368,Z1368⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6558 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3376⟩,⟨⟨(R u78 Z682 78),Z4867,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5656,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6885,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,(R Z5848 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7449 u28 28) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4482,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z6226 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u108 108),(R (R Z7743 u28 28) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z525,(R Z4766 u84 84),Z525,Z525⟩,⟨Z1391,Z5482,Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6682 u104 104) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u7 Z716 7),(R Z5058 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5689 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6915 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z778,(R Z5090 u84 84),Z778,Z778⟩,⟨Z1732,Z5732,Z1732,Z1732⟩,⟨Z2613,(R Z7072 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),(R Z4144 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),Z5211,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5986,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2940 57),Z7543,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4566,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R Z5366 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),Z6366,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3291 126),(R (R Z7789 u104 104) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z573,Z4811,Z573,Z573⟩,⟨(R (R u93 Z1499 93) u125 125),Z5597,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6805,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z802,(R Z5127 u84 84),Z802,Z802⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R Z2660 u116 116),(R Z7192 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z271 u14 14),Z4235,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1046,Z5258,Z1046,Z1046⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7594 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5404 u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u108 108),(R Z6454 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3333,(R Z7834 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4847,Z599,Z599⟩,⟨Z1588,Z5636,Z1588,Z1588⟩,⟨Z2435,(R Z6859 u108 108),Z2435,Z2435⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z5152 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z5826,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2689 u56 56),(R (R Z7360 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4322,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z5286,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6138,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7692 u28 28) u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4704,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1373,Z5452,Z1373,Z1373⟩,⟨Z2255,Z6602,Z2255,Z2255⟩,Z3384⟩,⟨⟨(R u78 Z693 78),Z4884,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1637,Z5661,Z1637,Z1637⟩,⟨Z2490,Z6889,Z2490,Z2490⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1826,Z5856,Z1826,Z1826⟩,⟨(R Z2848 u56 56),(R Z7477 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4490,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5306,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2032,Z6246,Z2032,Z2032⟩,⟨(R u126 Z3202 126),(R (R Z7752 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4778,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1427,Z5488,Z1427,Z1427⟩,⟨Z2323,(R Z6710 u116 116),Z2323,Z2323⟩,Z3437⟩,⟨⟨(R u7 Z723 7),(R Z5066 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5694 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,(R Z5095 u84 84),Z783,Z783⟩,⟨Z1739,(R Z5739 u117 117),Z1739,Z1739⟩,⟨Z2623,(R Z7116 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4161 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,(R Z5218 u117 117),Z974,Z974⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z7563 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4573 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1210,(R Z5376 u90 90),Z1210,Z1210⟩,⟨Z2145,(R Z6382 u104 104),Z2145,Z2145⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7801 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z578,Z4831,Z578,Z578⟩,⟨Z1562,Z5610,Z1562,Z1562⟩,⟨Z2404,Z6815,Z2404,Z2404⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5132 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨(R Z2664 u116 116),(R Z7246 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4240 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u93 Z1060 93),Z5263,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u54 Z1930 54),(R Z6086 u108 108),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3018,(R Z7621 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z440,Z4670,Z440,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5410 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),Z6502,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3352,(R (R Z7848 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z626 78),Z4853,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u93 Z1592 93),(R Z5643 u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2444 107),(R (R Z6874 u104 104) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z875,(R Z5166 u84 84),Z875,Z875⟩,⟨(R u107 Z1799 107),(R Z5834 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u54 Z2729 54),(R Z7409 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z318 71),Z4421,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5291,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z6162 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7716 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,(R Z4751 u84 84),Z514,Z514⟩,⟨Z1379,Z5458,Z1379,Z1379⟩,⟨Z2259,(R Z6622 u116 116),Z2259,Z2259⟩,Z3390⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4889,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1641,Z5667,Z1641,Z1641⟩,⟨(R Z2504 u104 104),Z6893,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3637⟩⟩,⟨⟨⟨Z153,Z3997,Z153,Z153⟩,⟨Z926,(R (R Z5189 u84 84) u117 117),Z926,Z926⟩,⟨Z1830,(R Z5864 u117 117),Z1830,Z1830⟩,⟨(R u120 Z2857 120),Z7490,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4496,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5321 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z6298,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3231,(R (R Z7757 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z546,(R Z4787 u90 90),Z546,Z546⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5495 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R Z6744 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩,⟨⟨(R u71 Z739 71),(R Z5071 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2561 54),(R Z6994 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,(R Z5101 u84 84),Z791,Z791⟩,⟨Z1744,(R Z5748 u117 117),Z1744,Z1744⟩,⟨Z2637,(R Z7143 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z5243 u117 117),Z982,Z982⟩,⟨Z1899,(R Z6022 u116 116),Z1899,Z1899⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R Z5381 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2160 u58 58),Z6398,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7818 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z586,Z4836,Z586,Z586⟩,⟨(R Z1579 u29 29),Z5616,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2427 u43 43),(R Z6829 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z5137 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5782,Z1763,Z1763⟩,⟨Z2670,(R Z7276 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z292,(R Z4290 u90 90),Z292,Z292⟩,⟨Z1079,Z5269,Z1079,Z1079⟩,⟨(R Z1946 u46 46),Z6102,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3029 57),(R Z7632 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z460,(R Z4678 u117 117),Z460,Z460⟩,⟨Z1358,(R Z5439 u117 117),Z1358,Z1358⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6542 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3359⟩,⟨⟨(R u78 Z632 78),Z4861,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1598,(R Z5649 u117 117),Z1598,Z1598⟩,⟨Z2459,(R Z6880 u108 108),Z2459,Z2459⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z885,(R Z5172 u84 84),Z885,Z885⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7434 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4451,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6186,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7736 u28 28) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4761 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1387,Z5467,Z1387,Z1387⟩,⟨(R Z2264 u43 43),(R Z6646 u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3417⟩,⟨⟨(R u7 Z707 7),Z4896,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u94 94),Z5680,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6897 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩⟩,⟨⟨⟨Z165,Z4027,Z165,Z165⟩,⟨Z941,(R Z5196 u90 90),Z941,Z941⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨Z2868,(R Z7499 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z339 7),Z4510,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5353 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6318,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3246,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z551,(R Z4793 u90 90),Z551,Z551⟩,⟨(R u93 Z1484 93),Z5502,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2377 126),(R Z6783 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3470⟩,⟨⟨(R u71 Z746 71),(R (R Z5076 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5710,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R (R Z6999 u28 28) u116 116),Z2576,Z2576⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35817 ok35817)
