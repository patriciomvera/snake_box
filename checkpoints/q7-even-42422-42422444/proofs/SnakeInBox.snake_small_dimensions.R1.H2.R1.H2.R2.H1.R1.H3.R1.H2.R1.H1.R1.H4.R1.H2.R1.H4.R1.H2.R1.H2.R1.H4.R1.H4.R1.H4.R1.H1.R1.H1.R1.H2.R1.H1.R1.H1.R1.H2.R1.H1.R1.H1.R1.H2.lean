import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36242 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 109963645616186) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1130507971886301232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 828755801064947750) (lf 16175177901) (lf 16175177901))) (node (node (lf 113261375897744) (lf 123158724870216) (lf 113261375897744) (lf 113261375897744)) (node (lf 12349489300) (lf 8855419050058031251528) (lf 12349489300) (lf 12349489300)) (node (lf 103367511432038939215151126) (lf 828753600028393480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 111063023091786) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421711769747) (lf 102265050841116) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691372703) (lf 123159664394326) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 972854491231813644) (lf 6510321755) (lf 6510321755)) (lf 3211535)) (node (node (lf 1368227) (lf 8265096202707324796972) (lf 1368227) (lf 1368227)) (node (lf 14430052547) (lf 1130525561656688652) (lf 14430052547) (lf 14430052547)) (node (lf 15504007331) (lf 792716004769005590) (lf 15504007331) (lf 15504007331)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 119857237147676) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1130522266477199422) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407076245678) (lf 8191210143922015158310) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 119860995244116) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 8412670172889455689804) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 7969786148149640167432) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200232120) (lf 972881979022901310) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 18143888236565) (lf 8412634117704157593628) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744825) (lf 136354072559706) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304989) (lf 882782498147827724) (lf 15101304989) (lf 15101304989)) (lf 3244315)) (node (node (lf 125355869618308) (lf 126455380754476) (lf 125355869618308) (lf 125355869618308)) (node (lf 57729796874309) (lf 138001058545686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007335) (lf 7010555466210603302938) (lf 15504007335) (lf 15504007335)) (lf 3424599))) (node (node (node (lf 9664798852) (lf 125355869110316) (lf 9664798852) (lf 9664798852)) (node (lf 7583834161) (lf 7896161332227578953792) (lf 7583834161) (lf 7583834161)) (node (lf 5839151123) (lf 5460866824533992112136) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011731837104) (lf 882798992432857130) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182981046450943836164) (lf 1785946) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638710399019) (lf 8855464088253328293964) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622509769) (lf 882780299124572168) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249018081) (lf 972888576092667978) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 8855446047466539712540) (lf 121506572230797) (lf 121506572230797)) (node (lf 1859779) (lf 136354877866086) (lf 1859779) (lf 1859779)) (node (lf 123710025162911) (lf 999880487445200916) (lf 123710025162911) (lf 123710025162911)) (lf 3195179)) (node (node (lf 7046832137) (lf 7822338321638029361206) (lf 7046832137) (lf 7046832137)) (node (lf 5167996995) (lf 137999044902938) (lf 5167996995) (lf 5167996995)) (node (lf 66528037642341) (lf 91266444738592) (lf 66528037642341) (lf 66528037642341)) (lf 3473761))) (node (node (node (lf 112711552835717) (lf 125356808634426) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 6124994647185017716744) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 8191327243009885143088) (lf 1728691) (lf 1728691))) (node (node (lf 118208171532435) (lf 7084324429206577840156) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 8486511196778003169364) (lf 4362575917) (lf 4362575917)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (lf 3482023)) (node (node (lf 6375596055) (lf 8855301941074556616748) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 137997836746760) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944727638820388896) (lf 81370840432660) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309885)) (node (node (lf 102266259726498) (lf 8486511180285328752694) (lf 102266259726498) (lf 102266259726498)) (node (lf 42336231399437) (lf 1130507971215212582) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545496207434) (lf 107757508788256) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 3408241)))) (node (node (node (node (lf 1161964990027153412) (lf 3473789) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288719403) (lf 8412634134196832010298) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 138000521297968) (lf 6376005711) (lf 6376005711)) (node (lf 1080994217999302828) (lf 7010555472807673069606) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288473613) (lf 136352864600136) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 8486529204579442917448) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 747672310303211528) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164312) (lf 122058139484240) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120407060603027) (lf 8412580074508629049372) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299327646) (lf 9150666042126304673878) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 7010510422517748121612) (lf 6510321749) (lf 6510321749)) (lf 3326223)) (node (node (lf 11476983971) (lf 8265105209906579554348) (lf 11476983971) (lf 11476983971)) (node (lf 15503909065) (lf 137998641659924) (lf 15503909065) (lf 15503909065)) (node (lf 13134604257418583777378) (lf 1071957876451164182) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 9150593969139103825978) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1130514570298343492) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 882796793409601574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 882806691161735176) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 972881980096708670) (lf 893021) (lf 893021))) (node (node (lf 33537051025429) (lf 8043735265026314502172) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231119024) (lf 126458870415456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8265136760400524181660) (lf 76972793921548) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178785)) (node (node (lf 6912663591) (lf 7379535399074901999670) (lf 6912663591) (lf 6912663591)) (node (lf 57729259970569) (lf 1130525562327777302) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7969849208440028119066) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 109960827576452) (lf 105565330604086) (lf 109960827576452) (lf 109960827576452)) (node (lf 132503030849709) (lf 8855392024062220468288) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 1071950177185366058) (lf 974931) (lf 974931))) (node (node (lf 14295408787) (lf 136354475212896) (lf 14295408787) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 131955086458956) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930389) (lf 909801898499457032) (lf 136904298930389) (lf 136904298930389)) (node (lf 17248821441) (lf 999910174930747466) (lf 17248821441) (lf 17248821441))) (node (node (lf 120956816408716) (lf 126454307012636) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734412161093) (lf 1130480481410842632) (lf 46734412161093) (lf 46734412161093)) (node (lf 8265145767599913156766) (lf 747678908983590932) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391789)) (node (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 12175256455500821782594) (lf 138000520839200) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8121032805) (lf 1071953475719790624) (lf 8121032805) (lf 8121032805)) (lf 3391845))) (node (node (node (lf 918828891648401540) (lf 112163071557696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1532083) (lf 7822338331533634011208) (lf 1532083) (lf 1532083)) (node (lf 121510599237829) (lf 8781325793804024987656) (lf 121510599237829) (lf 121510599237829)) (node (lf 958549) (lf 1071953475720249392) (lf 958549) (lf 958549))) (node (node (lf 117658348609682) (lf 8855211860285916020764) (lf 117658348609682) (lf 117658348609682)) (node (lf 1564735) (lf 8855464092651374805076) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 7231790286609372577804) (lf 122610379350171) (lf 122610379350171)) (lf 3211529)) (node (node (lf 14966579355) (lf 8855337969871575646252) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 1130534357481406472) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709958095064) (lf 999880488116797460) (lf 123709958095064) (lf 123709958095064)) (lf 3350935)) (node (node (lf 33538124898317) (lf 8855464076158700388406) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947084) (lf 137999850209318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925805) (lf 972888576092618784) (lf 925805) (lf 925805)) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 8265096210403906191418) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 16845832272) (lf 7449862223) (lf 7449862223)) (node (lf 7449927759) (lf 855785095410728998) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 119860458373196) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091763) (lf 8855473093253559795784) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967038163) (lf 8781397851398063046664) (lf 14967038163) (lf 14967038163)) (node (lf 141303956299993) (lf 118759604682840) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 120409073901723) (lf 105563585773596) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 8855446081551400173658) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 792710507210866700) (lf 6241820701) (lf 6241820701)) (lf 3162391)) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 15503909071) (lf 1130514567077117972) (lf 15503909071) (lf 15503909071)) (node (lf 15906676963) (lf 82470352060438) (lf 15906676963) (lf 15906676963)) (lf 3260753))) (node (node (node (lf 1155205) (lf 102266124582956) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 138002266128458) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 972868785957175334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8265123241897275113548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 101164197412872) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 972885277557784644) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521685) (lf 8043744272225569259548) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 1071933684510949388) (lf 53332690034719) (lf 53332690034719)) (lf 3326241)) (node (node (lf 100067236438178) (lf 8264979114614571089974) (lf 100067236438178) (lf 100067236438178)) (node (lf 57730333745161) (lf 1130494776270176282) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 84669375315994) (lf 57731273498697) (lf 57731273498697)) (lf 3490139))) (node (node (node (lf 9887652997286160605188) (lf 125356540198966) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 132503030833297) (lf 8265123235300205346880) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 630578719991365640) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 101166881767472) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 136354743648356) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 8855401042256591503444) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627905638600) (lf 8191327221019652587528) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195139) (lf 1071975465952673872) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 7084387488397454164012) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 137997836353544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1004422578034032798) (lf 7969849205141493235732) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309873)) (node (node (lf 10994520702001000833058) (lf 116560447045686) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 981897982156300482) (lf 16844980256) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584161865) (lf 12348882976) (lf 7584161865) (lf 7584161865)) (lf 3539301))) (node (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 8265096218100487585864) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217476) (lf 747672307484590088) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147447) (lf 972881985465417790) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 8412535038512355262492) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 9150666041026793046100) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 999903581552459926) (lf 8265060173910305767468) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840311429) (lf 137998104789004) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 855766396733489174) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 11068532865974057410572) (lf 131953610063926) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 112713566560397) (lf 1130507971483648042) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 122052099571744) (lf 7584194661) (lf 7584194661)) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 109961632350236) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 9150539925943575281722) (lf 7449468967) (lf 7449468967)) (node (lf 1827023) (lf 138004682702958) (lf 1827023) (lf 1827023)) (node (lf 131957436235982) (lf 972878685722574886) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9731940489) (lf 131955086458956) (lf 9731940489) (lf 9731940489)) (node (lf 135802505339063) (lf 131954818023496) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038103) (lf 765686710423339016) (lf 14967038103) (lf 14967038103)) (node (lf 140754200477912) (lf 130854232637544) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 981886983952629915) (lf 109961632350236) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1441187619047702576) (lf 8855473103149164445786) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853197) (lf 972878683977744396) (lf 14832853197) (lf 14832853197)) (lf 3293463)) (node (node (lf 1417349) (lf 8855464070661142249516) (lf 1417349) (lf 1417349)) (node (lf 126458200178888) (lf 137998775877654) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892455) (lf 855768595756744730) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 1613957) (lf 116559775957036) (lf 1613957) (lf 1613957)) (node (lf 62126769446959) (lf 8265060184905422045248) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 138004682096720) (lf 1728595) (lf 1728595)) (node (lf 141303419363505) (lf 101166478917674) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 8412724216084984234060) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987481672) (lf 7969849198544423469064) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2105565) (lf 8191327254005001420868) (lf 2105565) (lf 2105565))) (node (node (lf 85837127663781805736280084) (lf 8265123215508996046876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161584323) (lf 131956697071716) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 747678904554356756) (lf 123710025195735) (lf 123710025195735)) (lf 3309863)) (node (node (lf 1035927981531652258) (lf 7379562420672666271798) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502109321) (lf 1130507970409906202) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161895) (lf 792724797103849504) (lf 7584161895) (lf 7584161895)) (lf 3342687))) (node (node (node (lf 112710479126669) (lf 112162668904506) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080961229026328720) (lf 123158187999296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 6124985639985762959368) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 855780693203468336) (lf 2056403) (lf 2056403))) (node (node (lf 1252047977422446610) (lf 136355548954736) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1126002723126591642) (lf 8412697198885266473044) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1117015867454554312) (lf 5534689831825006821388) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260675) (lf 1071975465952804952) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 8855274919476792344620) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 138001058430984) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 882786897804951572) (lf 53332689952801) (lf 53332689952801)) (lf 3391803)) (node (node (lf 837765199746654370) (lf 8412697182392592056374) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119860593516738) (lf 1130496976098770982) (lf 119860593516738) (lf 119860593516738)) (node (lf 7315480619) (lf 972881979022753824) (lf 7315480619) (lf 7315480619)) (lf 3441003))) (node (node (node (lf 1695889) (lf 1572928) (lf 1695889) (lf 1695889)) (node (lf 1515699) (lf 8265105225299742343240) (lf 1515699) (lf 1515699)) (node (lf 990910679573102740) (lf 74772159660040) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130791) (lf 909834889216999492) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404224882845128286226) (lf 8043618171436002656284) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691405495) (lf 119861129461846) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956933029609626) (lf 7010456379322219577356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260685)) (node (node (lf 87046201075363972919820304) (lf 9150503889449974857772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 138001058463756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 7453250300183650320406) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 11611234445) (lf 8412580091001303466042) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464516) (lf 138000118644778) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315693613) (lf 118754235842592) (lf 7315693613) (lf 7315693613)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 15906218125) (lf 7822338323837052616762) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472097415308) (lf 1130514568956166192) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 7453250308979743342630) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 7010510420318724866056) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 972888582535184458) (lf 16577650871) (lf 16577650871))) (node (node (lf 102815008792731) (lf 7822284264148849655836) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 8855464093750886432854) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869909) (lf 76972793528332) (lf 6241869909) (lf 6241869909)) (lf 3244303)) (node (node (lf 1400995) (lf 8412670155297269645356) (lf 1400995) (lf 1400995)) (node (lf 15503794371) (lf 1130534357749841932) (lf 15503794371) (lf 15503794371)) (node (lf 1035953273856082082) (lf 855785094336987158) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 8412724206189379584058) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 1130525565012131902) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 855775195645329446) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8486457149184428113996) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 8191147077034557440008) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 999903577189777470) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236557) (lf 8855355975473992138780) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 8855464099248444571744) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832804045) (lf 882782499758440460) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 1368103) (lf 9150666019036560490540) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1130507970141470742) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 855785094605422618) (lf 16577847527) (lf 16577847527)) (lf 3227993))) (node (node (node (lf 109960827576452) (lf 131952938975276) (lf 109960827576452) (lf 109960827576452)) (node (lf 7583703057) (lf 8043735284817523802176) (lf 7583703057) (lf 7583703057)) (node (lf 14430150867) (lf 5682227753418909384712) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541424) (lf 93465468338218) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1243039678052057092) (lf 125359358771296) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638576050203) (lf 9150611993433217990732) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 7969876220142187741192) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018049) (lf 111057654382666) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 123155772080156) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 81370840039444) (lf 122610245099727) (lf 122610245099727)) (lf 3260715)) (node (node (lf 162734700625958) (lf 8265060179407863906358) (lf 162734700625958) (lf 162734700625958)) (node (lf 6107537483) (lf 1130534358689366042) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227529) (lf 855780690384781344) (lf 62129454227529) (lf 62129454227529)) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 9150666030031676768320) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 675614716265152520) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126035161941164210) (lf 972874283515314224) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118209782145171) (lf 7527046286976412385308) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 8855446078252865290324) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955625001034) (lf 6493920523659648335884) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3514795)) (node (node (lf 6375858207) (lf 9150449846254446313516) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1130522262853320712) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212121) (lf 8191327227616722354196) (lf 123710025212121) (lf 123710025212121)) (lf 3244351)) (node (node (lf 1417261) (lf 8855446061760190873654) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130514568285077542) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545496207402) (lf 972885277557686304) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 8486421110491804434490) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1130534360165761072) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1638472) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 8855464086054305038408) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 7969741112153366380552) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583272) (lf 12348883024) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073885339) (lf 8486367050803601473564) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 131955757547606) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321741) (lf 747674510937079820) (lf 6510321741) (lf 6510321741)) (lf 3178773)) (node (node (lf 12013854883) (lf 117659287601196) (lf 12013854883) (lf 12013854883)) (node (lf 14430101699) (lf 1130494775867523092) (lf 14430101699) (lf 14430101699)) (node (lf 13134604255219359170628) (lf 855766399552307222) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3178833))) (node (node (node (lf 1122437) (lf 136349911810076) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418129) (lf 138002265931850) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 972868784883367974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8265105227498765598796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 101164197216264) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 999903577860980798) (lf 892989) (lf 892989))) (node (node (lf 33537051025421) (lf 8265096193911231774748) (lf 33537051025421) (lf 33537051025421)) (node (lf 140750441922744) (lf 9150666047623862812768) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826911) (lf 972854492306014220) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 10847144912193109418018) (lf 7527109351664846848054) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 137998776467478) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846502) (lf 855768598575562778) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391835))) (node (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 116561118134336) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 7010393326728413020168) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 855785096081817648) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 1835104) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 136353133035596) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026697) (lf 972852292208951304) (lf 136903762026697) (lf 136903762026697)) (node (lf 1157561459784024256) (lf 1071967769371410506) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 990878240020267148) (lf 131951865233436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 1130484879457419272) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708973726) (lf 765693307493105684) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3440941)) (node (node (lf 3154485291) (lf 8412670160794827784246) (lf 3154485291) (lf 3154485291)) (node (lf 113813212455107) (lf 104461456883744) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047258185) (lf 104465953177632) (lf 7047258185) (lf 7047258185)) (lf 3424613))) (node (node (node (lf 918828892453732493) (lf 116561118134336) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1466531) (lf 9150503904843137646664) (lf 1466531) (lf 1466531)) (node (lf 121510599237781) (lf 693629111553441800) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 882809992917844030) (lf 2023543) (lf 2023543))) (node (node (lf 117659959222418) (lf 9150359765465805717532) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356244535) (lf 9150611997831264501844) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 7453151215494289850380) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 12819095703) (lf 109962706092076) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1130484879725854732) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589668572) (lf 1071938082557460500) (lf 140752589668572) (lf 140752589668572)) (lf 3375425)) (node (node (lf 33538393350157) (lf 125356540198966) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 1130534359494672422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893029) (lf 999910174259494944) (lf 893029) (lf 893029)) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 8412670162993851039802) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 138003206307928) (lf 1695947) (lf 1695947)) (node (lf 13503521126143398363182) (lf 882806693175001126) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288604689) (lf 123158993305676) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 9150620998433449492552) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 6494019600652427411464) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956299961) (lf 1071975470918910040) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120409073868947) (lf 7527172387765978988572) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356260897) (lf 123159932829786) (lf 35738356260897) (lf 35738356260897)) (node (lf 6241755165) (lf 882806691430170636) (lf 6241755165) (lf 6241755165)) (lf 3211543)) (node (node (lf 1417379) (lf 8412724198492798189612) (lf 1417379) (lf 1417379)) (node (lf 117661570236610) (lf 1130525562193559572) (lf 117661570236610) (lf 117661570236610)) (node (lf 15369789637) (lf 999881587628425238) (lf 15369789637) (lf 15369789637)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 136351925076026) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298487312) (lf 1130534361910591562) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488510992432) (lf 999890383721447462) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 125358687682646) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8412697194487219961932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1071957875511640072) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056429) (lf 999906875724660804) (lf 2056429) (lf 2056429))) (node (node (lf 33537319477261) (lf 8265105201110486532124) (lf 33537319477261) (lf 33537319477261)) (node (lf 5033730115) (lf 9150621013826612281444) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 6125012668180596998164) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162407)) (node (node (lf 126455515504802) (lf 8486340043499488362550) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270277) (lf 1130496975293464602) (lf 14564270277) (lf 14564270277)) (node (lf 7047274597) (lf 8191327230915257237530) (lf 7047274597) (lf 7047274597)) (lf 3162463))) (node (node (node (lf 9887797112474236461060) (lf 131953610063926) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 132504104607889) (lf 119859653066816) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 630578721601978376) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 1071957878195994672) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 1867876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998078634) (lf 9150548947436481200212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117015867454570708) (lf 972852293282758664) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3219847) (lf 122052770775120) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 8043618180232095678508) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 1130494775062216712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 855765300040679444) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 102816082665643) (lf 8412679167994082541622) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263389532354) (lf 138003608223776) (lf 113263389532354) (lf 113263389532354)) (node (lf 8121032777) (lf 130854232637472) (lf 8121032777) (lf 8121032777)) (lf 3359079))) (node (node (node (lf 1216014783430770704) (lf 125357211287616) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12282388627) (lf 8486457146985404858440) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217428) (lf 792708304429383688) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798679) (lf 999903583229689918) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029725442067) (lf 100066027552796) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 131955623329876) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410684874907) (lf 666609717644263436) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 53330676293661) (lf 8412634126500250615852) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1130494775330652172) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 972859988789952534) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 11879686315) (lf 136351656640566) (lf 11879686315) (lf 11879686315)) (node (lf 130305886871693) (lf 1130514568553513002) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194637) (lf 6979977248) (lf 7584194637) (lf 7584194637)) (lf 3424633)))) (node (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (node (lf 1958095) (lf 1130511271360757822) (lf 1958095) (lf 1958095)) (node (lf 131957436235950) (lf 999900283486847014) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456909) (lf 136353133035596) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 8781415865796572561416) (lf 16577650839) (lf 16577650839)) (node (lf 140754200477880) (lf 882809985938522174) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 981886983818403986) (lf 7822338307344378200092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1441187619047702560) (lf 126458467762266) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832853149) (lf 101164465848332) (lf 14832853149) (lf 14832853149)) (lf 3326231)) (node (node (lf 1876141) (lf 9150611975841031946284) (lf 1876141) (lf 1876141)) (node (lf 126458200178882) (lf 1130494776001740822) (lf 126458200178882) (lf 126458200178882)) (node (lf 61029942616103) (lf 972862187813208090) (lf 61029942616103) (lf 61029942616103)) (lf 3473749))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 8412634137495366893632) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 138003608305758) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541484) (lf 972878685991010346) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 8486511192379956658252) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509781) (lf 8191210127429340741640) (lf 123709622509781) (lf 123709622509781)) (node (lf 1941725) (lf 972885278631592004) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663780156267462668) (lf 8412697168098940895260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 855765297221861396) (lf 123710025195727) (lf 123710025195727)) (lf 3408169)) (node (node (lf 3288653833) (lf 8412580088802280210486) (lf 3288653833) (lf 3288653833)) (node (lf 118760746287240) (lf 1130514567479771162) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500755017) (lf 101166210138144) (lf 66527500755017) (lf 66527500755017)) (lf 3375457))) (node (node (node (lf 112711552868493) (lf 116560715481146) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855301943827497320592) (lf 9150611986836148224064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726248130400632900) (lf 6493920521460625080328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 7969876242132420296752) (lf 2056371) (lf 2056371))) (node (node (lf 1252047979033059346) (lf 1966192) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4362575931) (lf 8855419056655101018196) (lf 4362575931) (lf 4362575931)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1071978764487688286) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 102266124582956) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1130507969201946632) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 909808493958610964) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)) (node (node (lf 95669055742114) (lf 8855419040162426601526) (lf 95669055742114) (lf 95669055742114)) (node (lf 1679437) (lf 1130500274633703462) (lf 1679437) (lf 1679437)) (node (lf 7449894955) (lf 999903577189629984) (lf 7449894955) (lf 7449894955)) (lf 3457387))) (node (node (node (lf 1433759) (lf 112163608428616) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 9150548940839411433544) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 74773770272776) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 107764488208452) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404368998033204142098) (lf 8412553052910864777244) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115691405487) (lf 8412724221582542372950) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224362949183415074970) (lf 7969687071156861091852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293453)) (node (node (lf 10625756967207516225552) (lf 112161729380396) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 1130507969470382092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 828759098526138390) (lf 15369789635) (lf 15369789635)) (lf 3342661)) (node (node (lf 15906218155) (lf 8486367067296275890234) (lf 15906218155) (lf 15906218155)) (node (lf 990904631520952460) (lf 1130534359763107882) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315497005) (lf 1071975465952673824) (lf 7315497005) (lf 7315497005)) (lf 3539321))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 1062946280693907596) (lf 8043699252721969889338) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 138000521101360) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 765703203097755686) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 126457259802696) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 9150593976835685220424) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384979) (lf 7231871349203642138632) (lf 14564384979) (lf 14564384979)) (node (lf 1117028512710705334) (lf 111063023288394) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120407194837147) (lf 8043645193033766928412) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 125358687682646) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869901) (lf 6494001588452941152268) (lf 6241869901) (lf 6241869901)) (lf 3260687)) (node (node (lf 1466531) (lf 8855392013067104190508) (lf 1466531) (lf 1466531)) (node (lf 14430101705) (lf 1130485979774369812) (lf 14430101705) (lf 14430101705)) (node (lf 1876069) (lf 972878684648833046) (lf 1876069) (lf 1876069)) (lf 3440973))) (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 8486511182484352008250) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 138001460822078) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 882796791798988838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812111379) (lf 125358553464916) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 8855392030659290234956) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 792708308187611144) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 104460584615998) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477275) (lf 112160655638556) (lf 33537319477275) (lf 33537319477275)) (node (lf 141300197695665) (lf 125359358771296) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832803997) (lf 7969903243938975268876) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 3691307043) (lf 131952938975276) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745221) (lf 1130514567211335702) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941351) (lf 972878684917268506) (lf 135805726941351) (lf 135805726941351)) (lf 3277145))) (node (node (node (lf 109960827576452) (lf 136350985551916) (lf 109960827576452) (lf 109960827576452)) (node (lf 91882494649641645491191824) (lf 8265096213702441074752) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698586323) (lf 630578716770140168) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525040) (lf 972870984980430890) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10537312403) (lf 126458870415456) (lf 10537312403) (lf 10537312403)) (node (lf 11584834534455804051498) (lf 125358016593996) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762043081) (lf 882780300735184904) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248952545) (lf 8191327257303536304202) (lf 17248952545) (lf 17248952545))) (node (node (lf 86321998758028) (lf 125354795368476) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 138002266234954) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 6494001592850987663380) (lf 122610245099679) (lf 122610245099679)) (lf 3309867)) (node (node (lf 162734700544008) (lf 8486421108292781178934) (lf 162734700544008) (lf 162734700544008)) (node (lf 6107553867) (lf 137999849668640) (lf 6107553867) (lf 6107553867)) (node (lf 7584161893) (lf 96762392346656) (lf 7584161893) (lf 7584161893)) (lf 3514795))) (node (node (node (lf 774704907479523460) (lf 1523770) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691405347) (lf 131954281152576) (lf 3691405347) (lf 3691405347)) (node (lf 119311307530389) (lf 7969669054559328321544) (lf 119311307530389) (lf 119311307530389)) (node (lf 991349) (lf 8781623053369664536624) (lf 991349) (lf 991349))) (node (node (lf 118209782210711) (lf 8043555121041219354652) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9150593983432754987092) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625000986) (lf 828743704692031500) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3383707)) (node (node (lf 10671579287) (lf 105564659515436) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 1130525561388253192) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490649) (lf 972858890352525332) (lf 141302345490649) (lf 141302345490649)) (lf 3277119)) (node (node (lf 33538393350187) (lf 123157516910646) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132727140365) (lf 137999850012710) (lf 51132727140365) (lf 51132727140365)) (node (lf 1630362445313294378) (lf 999906875724562464) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 112162668904506) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 138001461477438) (lf 6375989323) (lf 6375989323)) (node (lf 7584211047) (lf 8191147093527231856678) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 116561923440716) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161687) (lf 9150611991234194735176) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577667287) (lf 8191102041038283653128) (lf 16577667287) (lf 16577667287)) (node (lf 1693419988264583256) (lf 130854232637520) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102815008776339) (lf 8855301932278463594524) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144030826654) (lf 136353804124246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321693) (lf 765688909446594572) (lf 6510321693) (lf 6510321693)) (lf 3195157)) (node (node (lf 15235080355) (lf 8265123224305089069100) (lf 15235080355) (lf 15235080355)) (node (lf 15503843523) (lf 1130496974890811412) (lf 15503843523) (lf 15503843523)) (node (lf 13134604257418382426180) (lf 882787995705966614) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 1130522267282505802) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 91266445082662) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 1736788) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8412679180088710447180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 972878683709308936) (lf 53332287332425) (lf 53332287332425)) (node (lf 761917) (lf 7969903274725300846660) (lf 761917) (lf 761917))) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441922736) (lf 131956428636256) (lf 140750441922736) (lf 140750441922736)) (node (lf 53332690034775) (lf 8781623033578455236620) (lf 53332690034775) (lf 53332690034775)) (lf 3244321)) (node (node (lf 127005875298467) (lf 7822257256844736544822) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1130534358420930582) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243941) (lf 882790196339834906) (lf 62129454243941) (lf 62129454243941)) (lf 3440987))) (node (node (node (lf 24740152582149) (lf 112162400469046) (lf 24740152582149) (lf 24740152582149)) (node (lf 106114751766673) (lf 8265105220901695832128) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 7231754255613330292744) (lf 14430134467) (lf 14430134467)) (node (lf 13651122103079349665842) (lf 909828291610361904) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670533) (lf 126459138850916) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 8265105231896812109908) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930377) (lf 74773770665992) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 999917870841004112) (lf 3162371) (lf 3162371))) (node (node (lf 120956816359564) (lf 136349911810076) (lf 120956816359564) (lf 120956816359564)) (node (lf 55531042054213) (lf 1130485978969063432) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 7010555462912068419604) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457325)) (node (node (lf 3959791659) (lf 8486457137089800208438) (lf 3959791659) (lf 3959791659)) (node (lf 120410416455883) (lf 138001460477984) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 107764488110112) (lf 66528037642313) (lf 66528037642313)) (lf 3457381))) (node (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466515) (lf 112163608428616) (lf 1466515) (lf 1466515)) (node (lf 119311307415701) (lf 693629114774667272) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 909831590682116158) (lf 8121147495) (lf 8121147495))) (node (node (lf 117659959279767) (lf 94568469331996) (lf 117659959279767) (lf 117659959279767)) (node (lf 35738356244527) (lf 125358553464916) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066955) (lf 666609716033650700) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 14966579351) (lf 7822338316140471222316) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1130485979237498892) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668568) (lf 693636808134836246) (lf 140752589668568) (lf 140752589668568)) (lf 3408193)) (node (node (lf 11068532865974057410602) (lf 8855473083357955145782) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 121509793849541) (lf 1130500274902138922) (lf 121509793849541) (lf 121509793849541)) (node (lf 893005) (lf 111057654333472) (lf 893005) (lf 893005)) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 102265050841116) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 8486457139288823463994) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 138003608961118) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058063) (lf 909828290939273254) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436088337) (lf 125358016593996) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 126457259802696) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134423) (lf 765686708812726280) (lf 14430134423) (lf 14430134423)) (node (lf 136905775325369) (lf 122058139566174) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 837756402579759250) (lf 7822320292945868685340) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738356162593) (lf 8855464095949909688410) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 909828289194442764) (lf 15101305051) (lf 15101305051)) (lf 3227927)) (node (node (lf 15369347235) (lf 9150593961442522431532) (lf 15369347235) (lf 15369347235)) (node (lf 126457663258818) (lf 1130534358286712852) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906676933) (lf 1071939182069088278) (lf 15906676933) (lf 15906676933)) (lf 3375445))) (node (node (node (lf 1220741) (lf 109962706092076) (lf 1220741) (lf 1220741)) (node (lf 4362477615) (lf 7527172407557188288576) (lf 4362477615) (lf 4362477615)) (node (lf 101553901350691461298454544) (lf 138003608223824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312604388730732592) (lf 1071947978162110502) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 8855419052257054507084) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565960) (lf 7231979435594699227144) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056413) (lf 107759119499332) (lf 2056413) (lf 2056413))) (node (node (lf 51129505521677) (lf 8412679153700431380508) (lf 51129505521677) (lf 51129505521677)) (node (lf 1614019) (lf 126459138850916) (lf 1614019) (lf 1614019)) (node (lf 12913153249393756454942) (lf 7010456383720266088468) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943)) (node (node (lf 126456052375714) (lf 8855274924974350483510) (lf 126456052375714) (lf 126456052375714)) (node (lf 13490495625) (lf 1130500273828397082) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642343) (lf 972862188887408666) (lf 66528037642343) (lf 66528037642343)) (lf 3277151))) (node (node (node (lf 9887797121270329483268) (lf 1490998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 864788446912544912) (lf 8486511185782886891584) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8043744303020015894674) (lf 5682263782215928414216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 7453340386469849055280) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 117661971955796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117012018962530504) (lf 999873891047030792) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227907) (lf 130849266532432) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 8412553061706957799468) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 1130496974085505032) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018385) (lf 7453367392674450538516) (lf 53332690018385) (lf 53332690018385)) (lf 3408183)) (node (node (lf 102815948431523) (lf 8855401025763917086774) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860593524939) (lf 16845176864) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449976907) (lf 909831583300042784) (lf 7449976907) (lf 7449976907)) (lf 3359083))) (node (node (node (lf 1302673) (lf 131954281152576) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 9150539933640156676168) (lf 12550824099) (lf 12550824099)) (node (lf 972894631594852500) (lf 101164196823048) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798647) (lf 104465953521726) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 7084387479601361141788) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893667069982) (lf 136353669906516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9224371956933029675210) (lf 8781316788803793485836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 10625612834976808796176) (lf 8486421102795223040044) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 1130496974353940492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827491) (lf 82470351667222) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 97318390292621) (lf 7379562422871689527354) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 138000118448170) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 130849266335776) (lf 7584194605) (lf 7584194605)) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 117660227125306) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1130514569895690302) (lf 16040845519) (lf 16040845519)) (node (lf 131957436039342) (lf 101166210678822) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879456905) (lf 1671244) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 8043735291414593568844) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 828759097586614280) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 882809987549134910) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 981886983952621714) (lf 8043699236229295472668) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1441187618913386528) (lf 9150666044325327929434) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305045) (lf 7969849200743446724620) (lf 15101305045) (lf 15101305045)) (lf 3162395)) (node (node (lf 15369347205) (lf 125355869110316) (lf 15369347205) (lf 15369347205)) (node (lf 1646665) (lf 1130496975025029142) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 84669374922778) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490133))) (node (node (node (lf 4899020805) (lf 119858310889516) (lf 4899020805) (lf 4899020805)) (node (lf 7583703085) (lf 8486421113790339317824) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 1130534363252768862) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 101166479114282) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 123159932829786) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 8855446073854818779212) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441764553) (lf 855758702970912776) (lf 119311441764553) (lf 119311441764553)) (node (lf 140754267504860) (lf 999906876395864132) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 86322065875085) (lf 119857237147676) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 9150666050922397696102) (lf 1663171) (lf 1663171)) (node (lf 123710025195679) (lf 81369229426708) (lf 123710025195679) (lf 123710025195679)) (lf 3457321)) (node (node (lf 7046832167) (lf 105565330604086) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 137999044706330) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 855775192826560544) (lf 8121032807) (lf 8121032807)) (lf 3408225))) (node (node (node (lf 95118293049477) (lf 119859250413626) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564880016) (lf 125357211287616) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726248130400632852) (lf 7010429355525432049672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 882802290967740464) (lf 1859795) (lf 1859795))) (node (node (lf 1252047979033116695) (lf 2031736) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124077) (lf 119860995244116) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189211) (lf 666609712812425228) (lf 52233044189211) (lf 52233044189211)) (lf 3350935)) (node (node (lf 6375596059) (lf 8412580083304722071596) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1130511267736879112) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 8191264177221939052564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491)) (node (node (lf 102266259734699) (lf 119858981978166) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535388921925) (lf 101166210785318) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449698347) (lf 104460584468512) (lf 7449698347) (lf 7449698347)) (lf 3285391))) (node (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (node (lf 1466517) (lf 117661166649416) (lf 1466517) (lf 1466517)) (node (lf 52232775720983) (lf 6272640657369000624136) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 972885284000301124) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404369013426501156891) (lf 8855274910680699322396) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115691405471) (lf 8855446079352376918102) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956382669815962) (lf 747674506507845644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326221)) (node (node (lf 1335331) (lf 7896161321232462676012) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 1130514566540247052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 7010555464011580047382) (lf 15369789603) (lf 15369789603)) (lf 3162443)) (node (node (lf 11879686285) (lf 8855301948771138011194) (lf 11879686285) (lf 11879686285)) (node (lf 1062962225558880396) (lf 138001058758704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 122052770775072) (lf 16175177957) (lf 16175177957)) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 8265060181606887161914) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1130525564072607792) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 828759099599880230) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 131954818023496) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967054551) (lf 7453232278088559411208) (lf 14967054551) (lf 14967054551)) (node (lf 2039929) (lf 118759604551760) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 8265006121918684200988) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327662) (lf 126458199326806) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6241869853) (lf 828753600296828940) (lf 6241869853) (lf 6241869853)) (lf 3293455)) (node (node (lf 1859747) (lf 116559775957036) (lf 1859747) (lf 1859747)) (node (lf 15503843529) (lf 1130488178797658132) (lf 15503843529) (lf 15503843529)) (node (lf 107598678076773038304280644) (lf 101165136936982) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 8855446063959214129210) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 1130534361105285182) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 7969876236634862157862) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 9150539935839179931724) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 855785093397463048) (lf 53332287348809) (lf 53332287348809)) (node (lf 958557) (lf 8191327250706466537534) (lf 958557) (lf 958557))) (node (node (lf 15944730714125) (lf 7896161312436369653788) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 8855473106447699329120) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832738461) (lf 909804097522712588) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 3691372583) (lf 136350985551916) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 137998776270870) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 101165405372442) (lf 16040911015) (lf 16040911015)) (lf 3342681))) (node (node (node (lf 13422895236) (lf 1409068) (lf 13422895236) (lf 13422895236)) (node (lf 106114751783085) (lf 8412670166292385923136) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 6124949611188743929864) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 999892582744703018) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051482) (lf 126457528238156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622493385) (lf 909801896888844296) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248952513) (lf 972888577166475338) (lf 17248952513) (lf 17248952513))) (node (node (lf 120956816408724) (lf 9150620974244193681436) (lf 120956816408724) (lf 120956816408724)) (node (lf 1613893) (lf 138004682154094) (lf 1613893) (lf 1613893)) (node (lf 1008928926708973774) (lf 828753600833699860) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375405)) (node (node (lf 162734700625928) (lf 112162400469046) (lf 162734700625928) (lf 162734700625928)) (node (lf 6107521091) (lf 138000118136864) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738633) (lf 96764002959392) (lf 66527500738633) (lf 66527500738633)) (lf 3375461))) (node (node (node (lf 918820095555379332) (lf 109964048269376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1499315) (lf 136352327729216) (lf 1499315) (lf 1499315)) (node (lf 117112149942421) (lf 675614717875765256) (lf 117112149942421) (lf 117112149942421)) (node (lf 958565) (lf 999895881279586352) (lf 958565) (lf 958565))) (node (node (lf 100066162565266) (lf 8412490002516081475612) (lf 100066162565266) (lf 100066162565266)) (node (lf 11658630518499585654812) (lf 123159530176596) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 12765561280206010400794) (lf 7010429357724455305228) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178761)) (node (node (lf 12819095707) (lf 8043681230626878980140) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 137997836943368) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942040) (lf 8781623037976501747732) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309887)) (node (node (lf 26941055131661) (lf 8486529194683838267446) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 1130525563401519142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 107759119400992) (lf 1941613) (lf 1941613)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 8043735281518988918842) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 138002266783818) (lf 7449731147) (lf 7449731147)) (node (lf 7584211023) (lf 792724800862027814) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473609) (lf 117661435084876) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 125357748158536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384919) (lf 747672311913824264) (lf 14564384919) (lf 14564384919)) (node (lf 1693419988130267224) (lf 999917876880851032) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120407194820755) (lf 9150449837458353291292) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 8412724223781565628506) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820749) (lf 7010555458514021908492) (lf 6241820749) (lf 6241820749)) (lf 3227925)) (node (node (lf 12013887651) (lf 8412697176895033917484) (lf 12013887651) (lf 12013887651)) (node (lf 15503909059) (lf 1130507970007253012) (lf 15503909059) (lf 15503909059)) (node (lf 13134604257418583777348) (lf 882787997316579350) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3244369))) (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1130525565817438282) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 8191327237512327004198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 999900281473581064) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711431637323710524) (lf 909834883848290372) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 33537319477269) (lf 116558702215196) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750441873584) (lf 136354475212896) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332690034767) (lf 999876090070286348) (lf 53332690034767) (lf 53332690034767)) (lf 3277089)) (node (node (lf 127005875364007) (lf 8043618185729653817398) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 137999044313114) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 7969903251635556663322) (lf 66527500755045) (lf 66527500755045)) (lf 3473755))) (node (node (node (lf 42334217805837) (lf 117659958689846) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 117660629778496) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 7453115184498247565320) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 972878686393663536) (lf 2056439) (lf 2056439))) (node (node (lf 14295474325) (lf 131956697071716) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 8412679184486756958292) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843240136) (lf 1071931485487497224) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3187075) (lf 118754235842640) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1130488177992351752) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 792714905257377812) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522861)) (node (node (lf 3959808043) (lf 8855392018564662329398) (lf 3959808043) (lf 3959808043)) (node (lf 120410282221763) (lf 138002265882656) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121098345) (lf 118759604551712) (lf 8121098345) (lf 8121098345)) (lf 3506533))) (node (node (node (lf 385055) (lf 119859653066816) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 7896161336625625464904) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 693629116385280008) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 104465953325118) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386419851410) (lf 7527091322972686172188) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738356211759) (lf 126458065109076) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 7969660049559096819724) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 14966841503) (lf 8043699245025388494892) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 1130488178260787212) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589652184) (lf 7010456384819777716246) (lf 140752589652184) (lf 140752589652184)) (lf 3440961)) (node (node (lf 90673421238059478307651596) (lf 126456051843126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 138001058709546) (lf 130305886871749) (lf 130305886871749)) (node (lf 892973) (lf 118753162035232) (lf 892973) (lf 892973)) (lf 3375481)))) (node (node (node (node (lf 106663500726404) (lf 105563585773596) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243495) (lf 8855392020763685584954) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 16845832296) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 101166210482214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219409) (lf 126457528238156) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 9150666034429723279432) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716439) (lf 7969759126551875895304) (lf 16577716439) (lf 16577716439)) (node (lf 141303956054201) (lf 1071978769453793374) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 981871590655615122) (lf 8265042150715703230492) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738221944865) (lf 125358956118106) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832853205) (lf 101164465651724) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 1876131) (lf 123156845821996) (lf 1876131) (lf 1876131)) (node (lf 126458200129730) (lf 1130488178931875862) (lf 126458200129730) (lf 126458200129730)) (node (lf 129757741859012) (lf 747682203089240090) (lf 129757741859012) (lf 129757741859012)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 112161729380396) (lf 13221666949) (lf 13221666949)) (node (lf 7583703087) (lf 109964048269376) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 16845176912) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107185) (lf 828759099868315690) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 119860458373196) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449987498056) (lf 855758701360300040) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105581) (lf 1071964470836330564) (lf 2105581) (lf 2105581))) (node (node (lf 33537050976269) (lf 117658213859356) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624713411) (lf 9150666049822886068324) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 7969687075554907602964) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260711)) (node (node (lf 126456052433063) (lf 102266795671606) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270217) (lf 138001058578458) (lf 14564270217) (lf 14564270217)) (node (lf 62129454243913) (lf 8781623041275036631066) (lf 62129454243913) (lf 62129454243913)) (lf 3318163))) (node (node (node (lf 9887797121271134814221) (lf 105565599039546) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1080969475564880044) (lf 9150593972437638709312) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 666607513789169672) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8191210149419573297200) (lf 2056419) (lf 2056419))) (node (node (lf 1252030385236402194) (lf 1884262) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1126004372998013082) (lf 8265123246295321624660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117015867454570696) (lf 1071931485487693832) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3252619) (lf 999917871512141912) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 8486340038001930223660) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 1130500272620437512) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018337) (lf 882786896194338836) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 102816082649251) (lf 117659958689846) (lf 102816082649251) (lf 102816082649251)) (node (lf 119860459299010) (lf 138004682096672) (lf 119860459299010) (lf 119860459299010)) (node (lf 7449976875) (lf 104458973855776) (lf 7449976875) (lf 7449976875)) (lf 3391851))) (node (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 855758700152094728) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1071961177267748926) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 7527109337371195686940) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 8855419057754612645974) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029675162) (lf 6125012663782550487052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 10625756950164884652048) (lf 8855355984270085161004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 1130500272888872972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843875) (lf 828753600967917590) (lf 843875) (lf 843875)) (lf 3195205)) (node (node (lf 130304007577771) (lf 8043645209526441345082) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 1130525563669954602) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 999917870841004064) (lf 7315693645) (lf 7315693645)) (lf 3473785)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 8265123232001670463546) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 138001460625470) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317645164718) (lf 1071957877524906022) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 96766755176584) (lf 117661971955796) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015642841255) (lf 8265096220299510841420) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 7010555456314998652936) (lf 1777753) (lf 1777753)) (node (lf 136905708208312) (lf 909831585313407038) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1286173) (lf 8265060165114212745244) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 131956025983066) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 855760901994168332) (lf 15101305037) (lf 15101305037)) (lf 3195163)) (node (node (lf 1876101) (lf 8855473077860397006892) (lf 1876101) (lf 1876101)) (node (lf 48933703852101) (lf 1130500273559961622) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911075) (lf 828753601236353050) (lf 16040911075) (lf 16040911075)) (lf 3359063))) (node (node (node (lf 1188989885118226436) (lf 123156845821996) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 138004682096744) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 7453340383171314171946) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1243008891726479364) (lf 136354072559706) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 136903762043093) (lf 7453367386077380771848) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018097) (lf 1071964470836527172) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 8412724189696705167388) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 131956831289446) (lf 1728707) (lf 1728707)) (node (lf 123710025162959) (lf 972858889278324756) (lf 123710025162959) (lf 123710025162959)) (lf 3522857)) (node (node (lf 7046750217) (lf 109963377180726) (lf 7046750217) (lf 7046750217)) (node (lf 50032947060803) (lf 1130525562596212762) (lf 50032947060803) (lf 50032947060803)) (node (lf 7047274569) (lf 91264834125856) (lf 7047274569) (lf 7047274569)) (lf 3440993))) (node (node (node (lf 112710479093893) (lf 123157785346106) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475564863632) (lf 8855473088855513284672) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974708232082422267924) (lf 666607518621007880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 972874282441506864) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044239291965458) (lf 6862963500321660567580) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094124061) (lf 8412724220483030745172) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 6124985642184786214924) (lf 52232909905947) (lf 52232909905947)) (lf 3449251)) (node (node (lf 4228112407) (lf 8486367059599694495788) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1130514566271811592) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 999880487445594132) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195197)) (node (node (lf 102266125508770) (lf 8412724203990356328502) (lf 102266125508770) (lf 102266125508770)) (node (lf 44535388921869) (lf 138001058676774) (lf 44535388921869) (lf 44535388921869)) (node (lf 6644391979) (lf 1071961172301299744) (lf 6644391979) (lf 6644391979)) (lf 3309935))) (node (node (node (lf 1695919) (lf 117661166649416) (lf 1695919) (lf 1695919)) (node (lf 1515669) (lf 8265123239698251857992) (lf 1515669) (lf 1515669)) (node (lf 12618104422856315822162) (lf 6494001586253917896712) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577781975) (lf 107764488405060) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404369013426501148690) (lf 9150422815860589019164) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691372719) (lf 9150593984532266614870) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 855760899175350284) (lf 1810525) (lf 1810525)) (lf 3162383)) (node (node (lf 2886000675) (lf 8043735273822407524396) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 137998105182220) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 8191147084731138834454) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 15906250925) (lf 105565599039546) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097464460) (lf 855780694075883568) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177933) (lf 130849266532384) (lf 16175177933) (lf 16175177933)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p36242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac43208c110c5626925fecfa317f93f7e01480409f4708ac14a8faa974308ac0c08fe504560c2435886a51fbe3e8c0a7816f02d6059c197830705062e82808cff900e540368068072a01f1fb438a4ba197fa3f445d04ff98e2a1fb43814ba197422d64107808f176e3fe4053900d8e0a3d1c06b4fa384561ac43528fa2a017083c8028b6100e618ac3a8c707048a1b6e36d8750a01340245df8161172d40260ac815d1751401e2ee8ba4a00b025c0478b60a0031ff43884fc180e63f043734ff9982a10440394fe5852a06c2391c7dd0e453f7e35886a500ea3e8a7ebc31102e93ed614a83068da70c44141830686131b4c7da81fd181600c47f283091fbe2faa184c22b03020c240d84fc582b2035a399c7fd0e651b4e5c18fb51ffe2f5c043822120022fec7fc8fd702de05ac0b38c3d175a2f0c09180a71f723f14367807304222fac0d8828301ae1c4c369871f039e03e27ebcfb51ffe08843528fd69ff33ed47ff82210d4a3fe47ebcfd706153fe65c18bd700223f8c5e1812320022fec0c08beb042200540438fc50d4601f40b7816b07b230f45d68c331f72029c2708ff8a0071ffc38f50019f6a07cc7ffc6b30d4a08147fec2271ff53f967da86b30d4a01d403b830b049a3f941028ffb830607827f2cfb50d4a01d403b830b049a302c7d886b101320cbc7f28b689ff303ec039871f0ffe1c027dacfb518313fde39481768d9f029c3674ff381263fca7d2c6b10d4a3e927fac6a50616020418884051fe705d40398ff19f821ca27f7c6a50d4604627f6c6b10d4a0c1c7f5c30f04420cba7f4c07504a91b5e05380730d9f1bfc38087030d9e1b4c36b87290e3e1c547f3c17701f614b406c4fe5852a06ec5f54fe382ce3e7a7f0c0a901cd3f7638b87dd0e6d3ed67f08fdd056a3ed47ea8bfb0d6a1a94185807502ce095460581e7170609fc018814700c93f867ee829517d63ed47ea8bfb00ee088460581e7170600c47efc04103762da27eecfb51faa2fec35a86a5060e3ec4188831f17ae302c7e2809303ce2e0c13f803100ca2e54020811f028e2da40b38f9f003a02847edc175017e3f263958fbf8ffe1c327dac6a51f7e3f2460c82b51f6a0c3a7e4cfbf0d4a0c2c7dac077045608845f58fb518153efe3518fc91faa2fec03a816f02d6059c61e8bad1786029c7df8fb69fb313847db4fd7863e30627eac6a51f953f4e36d87389fa3009c02047d7900a1f5a7e7c29701cd3f3635286a31f853f2e11381dc9f933f145eb4fc7801600440d043b98772011a7e2c14f0d4a1a8c0a8815317862eb47e1c0b102393f063fe86fe9f7f2f0c5eb8fbd1f721a9435184e112a6073c07d871f0da61c04039809518713ef608f812102462e545c18fbb805e01927dcc6a3081a3ede7aa8c329f6b06ec5b48fb3805601027d8c6a51f5f01d403b830e9f5b08ac7d5c18103613ea615b869a9f4f08ac3f2c18103651b8637087e49f4b01dc04e8fa3865e0c2a7d0c6b50cb20d9c2384f9f8d4a1a8c08e4f9d883215427cdc6590c9e0e541cb841909390c2614a8c18860f0c2403d83069f3301f41854f9786c23e5629184709f2712fc34e418d831606343314f9189961a62371c6e30ff13e3e02c8402827303d409c4f799ef21d5a23fc67308fd3e3613382809f1719f415b869c8ee31f0c371877106353e2635f86988ed73d0400b46e58dca1daa3dfc55f0cd210ec3df879908b93e1e0c1803103413e1622184bf1f013e0e22185251f03033c2394753901e1d4a346c6650d193dfe28c86bc8f331fd43cc4f7d806a06823aec7b10f8a1d727bdc7950f53203c3d44f79901e1fba3cfc80f0f3d3dde35282d505ae09d40ed4f7584a6092c0404f738a4e01640a44f71832208a40ed4f6f8cae3c3a7b6c22703b11b7e35788070dbe1f2c2c44f6b844a076a7b4c5230c060db41fc4f678fe61fd43df4f658b2e1aec2384f638016004c1bb4f61830a060c16c4f5f85aa0b647aec1831eb7089c0ed4f598932124405d4f57813a010278dc33d1e353d562098f53867a0f627a8caa70b922a827a7c6c10d410b6635282d89e9b01d403c854c9e9710640b684990a913d261ca867f07253d1e3ee87169e8b199c7a1c58f0d5e1f2c3fa88069e8306140c386629e7f104c1c94f3d882a0f6279dc6990cf219ec1cd4f398c7619141118f37883a020279ac0af08a93cce28f83fe9e63194432e849c9e5f1b0c3504f2d8cf21a7a795c40708651ece3fe87b29e5302a40694f278a3e100a792c4cd0d413c8e30386bc9e4302740224f1f8ffa1e2a78ec2230c3d3c6e20983d09e331ac435a856e8a972d7c2708b648a8f152c03e85469e2f113478ac44f1e213c4e3578319100620143b64f11833e065c00b4f0f8a4e1af2786c505078617b4785c4e30d5e1ea4784c80f10013c1e0c481d89e0b199434585891e071fc43e4c8050f913c0628285fb1dff07b477ec6af0e9a1f9c4044efb8c0e3be628f86bc9def141477ac3c309cd3bce28084e49de302e408b4afd845a06c2568cad115c6129457e4ad1895212bc5684eef8cca19c43464a4994920b6c17188fc9493243416f89fc930b292417089849ddb0b8c17289609dd7243417088e89dd3111c22480169dcf098c17582db05893b96280852d1dc710fc2714ee18be6142c1f34edf847e17d40f64edd8352070a344c6650d11) (ReplayFast.packedGroup 6 0x2e7c18a82f4a1ef3f340b48ba921de059c5d181a51736428c5ce8213173202340a780730e0e1edc3ef87050fba1d9403d81810366166487b85a7175944062ac8434a1ef053c03a807b0c260bd43118fd7862209721e0cfcd034a42045cd41a582d2059c7e6814f0d46196c32786a503460acc0d290f717322e8c5d4808d042e43bc8808fd700e62db437f870100361ff43ff86f30da242945ce817f0782046c08f8051039a26da880cfcd21ee06ec5cf50f7807643dc8809103811a40145e45101a1ee06947e681670cb6193c0d182b302d2053c03e807b0376301c5e490df21d21f7487c90fca1ff10447dc50f780f606fc87981a51f9a059c32d864f03460acc0b4814f00fa43dc87487dd21fa05a45ea90f9187543f635189dca1f73d545e750f98e5e1c5c0a786a30d4a035c06e80a10a5a046c08f8176a1ef1ad435890f5214a2fdc5fa856b0ab2279287ad0a5178d43ce046809117a143b60a786a30d4a035c0ba80a121d906960b381a5051243c60df8c249fe301cc7f8817a834b059c7e681a5170b06ec83d41a59f9a3f5c5b6801b02d22ea487781671746085c5cc808d029e01ec03987010ffe1b4437f87fd0e521bcc03a86a30d4a06941e0811b023e05d4028831103c609521e0cfcd173201f43518013014202ac1ec8009170a2e941e0812d00a53f5e7e68169175243bc0b38ba3042e2e64046814f00e61bfc3fe872920aa3f5c81650ef8d4610347aa8ba4a1db047c08d50eb881a01ca83dcc0105122e7a7ebc11f1f9a053c5cc8fd720f543a6108817f0e0a1cdc03981ab0b3218443108fb91879439e352822120d5439607c90bd21c7403c39050e181520a023a2c7b70e89437e3528ffb17d9437614b907ca1b7088c31050d9a1b22f0a852c183214943661618bfa8ef31fb43bc50d78d4a07d40ee50d584fe2f7a814d02900e5434e38080729e3f01cc21a8f1f0dfd4346111863aa19f00740468121007e1c3638680bea19b02345e250cb814a028c5d88fcd173543265f682c318013ed63528fb4a18f026c12a50c586b23c42861c11f02462de68168b78a14b1a9485250c1810a014401f90bfa08a1bda85ec0a701ad42ee16181d0a173140421f852d09c942de2968b24a16b1a94859c167216308841855087a10e01ca857c6150d621acc31d50ad8d6a1a8c352821f04aa01d404d811921573e7c055814ca1530b8411d831ca14f087c12a50a5843a0782851c6a521251d664028758a14302340a9817501ae427e807872ca13b0ad4156509b8f261da437e50998e8a1edc37d5097813607f412a502d813607f481650958fe61dba36ec6dd0f25424e0c4822503c1424610f81b0a11f1a2c846c6af0fe22014401473d8fce1cf2845c00b004e42260a6811aa10f1f74382508580ea3f7a841c6b50d6215aa371c6e30f39420610f8faaa0ff3d9c2af507b8d6a01ec03a907b04a941f6352831f060d3f9632d8fe4a0f707f40a647ab900a1eaa83cc24106311fce3fa87f2a0ef1c1c039507597723f345d150739f9a2eda3cbc8050f2d41c60f08bf08eaf0c7c5db46e586321b943ab506fa06a3072836cc1d081e309a833c6a520cd41ae0b3830ea0cf077c0ee801100f63e7a830c5af1e093f360b28fcca0ab1a8c3529054971f1a8c352801b003a2dec5c79055815604f408d470d8e1a1ffc3744fe5a0c60a025ddcbb30bba2eea3a8c751061241547f24fa580ea3e927f2c2311fc91d4682a8231045e1d445ef81bb20c22d622a5c54b169d304621483c318551d46352822f20ce0c3c82a8fd5054a169c30d86210366188c202841d00223f8c80486a506160c445f78c110412025c3a85067845e4154118807d02d618842d3901aa0b708241058bd8a0ab08c482d904120aa09fc8335069881a40f2833c22f0d6a051c83382951f6206c4006806516de23b2833c6b5028e2f145d88b8b0242204282ac231208208bc352816720a9419604c9026a0c702ac7f14b8780ea3eea5b7d063170e2dac0908b6e970f04b40918b86a0c72e245d7812716e1416e82d904f045e08c4830c02b0d621acc020807920bb191430e4fcf82d63f3a82dd05b1fc606ec82e8b4ea0bf09fc5a5505d8d6a1a8c352883d106203d4408827f028d416e32d865920b605ac0b3827f0175416e827822f0d4a415282ccbcf02a62e9282ad055061d40ce8198b9702a22e6282bc14f178e05440a98bb31f9a2e72827c231209e00ac82786a5008201d403b8fb120ab0ad4185505380f23eca828cf551855413e82081bb037a2d9a826c6a31eaa2fca825c7ed0e69412606b8b9ca08f1cb4822c7ed0dd5410e3518f5516bd41065d083091ffa2f643518f550bba2f8a7fec6a51ff940fe04c8040a07b3d545f1503b88162f9281cc0731ff2037a81bc07d061d40d63518f54a067054c0ac8baea0631ffc37a4f098c9a1abc78487e8a05f40545c0502d80620192815c7ff0e81405620c9014a0531bfc3fe86f2a04f009c03250258086408e35a80270052052a36ec0730dba1c22810c70300e5407e0fc81dca03b10542a8501b8d621a9432d864f055e0cbc18350158d46405280cc01103c1405e11381e0a02b12642a84bfd8d46103c7aa8c0297432e847ff8fd51f462ff45f750138e2a035a5fecbfd06122e847d18fff20262de23a8c75100e5402e805840b16c1404e0f38fe58d66)) (q (ReplayFast.packedGroup 6 0x2340a790bd0e221ff4394817b0ab22f92308c6d505da069c03e807b0d621acc82e9040834f05bc30886cf0dea1cbc3ee8705011a053c0dd81a7180e01cc206903518051bd6367808d029e05ec0b781bb180e156460246cf8c220a0c0b7907d182a06945db808d029e42948618bef0d9e0844039840d206a303a308c1a503761bd45da8bb7063e184237ac14f0376023405390bd21421c5c08f81230fba184438287370dea0c7c5bc46d585da069436a8b8b0376276c5dc8c01014e428408f8123205a2dea4edc14f0daa2e2c176807b0d621a9410b81bf13b607745c780a7217a428438a811f02461fb43088763065a0bc4161902d16e92e3e0d28bc093b72e2c36a81bb01aa196c32782b305da069403e807b0d46276c5da90a50c22093c30e8bc317133d545dd49db829e023410b807d00f61a8c35880a7217a428438b87150fba1fb430887050ec60cb4127807305e2187416180f51712183c4ed4b8b8daa03540d2817105da053c5d88be1014e42f45c790a10e2a2dcc08f81210fda2e2c3b18b8703f22f641098c1b85860bc236ac0d5034a05c417686d517622f8460d812121aa2e2a60dc1a5176202340a7807b0d4a1bac1619110971f06945d882ed011a053c03d86a5024605d4375872f05861f745ec86f903ba078c5c2c01b00a11bae05390c901f11b5606a81a502e202340a7807d0d6a1a8c3588289177241c40538b85023e051c0a48b8f02ea00bc196872d0e5e1fb43ee86d50dd61c543c880d908f6151c2a98c1b007e00241ce83310725306e03a807b003e306c0fe806904b20f6c1f88623183e3cac60e4b85851241c406a8c2117090bb606a86a506220bb41418307207a0a245c78c2120e22e16866801b16f640b45c250cd834a2ee405380d502e202340a7807d0d6a1a8c358803f0dce1ff4366871100120364198847b07b2151c60e856f0666306c865c3b3072541c603d86a502fa05fc8384c2181aa06940b88c1f075a432c2438c20a1970e7403e83a3183641ee19a8392971f1ad40d281490d4a0a0c18380d503762e3c83d50c98d461c8438f87ed0ffe1c5439590ad81b205dc23d85530a8d40f618886a505da0a0c1838be120370bac43242ed8622023406a81a5029e0bb43088bb1217a1c4438b87fd0fba1bcc382901b00e606945d88311011a01d403d823517b640b412a8b7303c62e4e00d8b92a0371a8c32d864f20d22f9c0b782b321fa0f1481e4611834a1844809c1bf178118460a781bb011a42f438b87dd0e0a1cdc37a8611037e42945fc4b93824601425c4d0a517f518460a790bd0e2e1f743a187370e0a023403e807500f605fc10880730356166412a862103c607448748611058605bc61346f5829e01f403d90df02fe084403981ab17fa16643108c0a85db0c4417686b5034a05240a78b89217a06ec38a87ed0e42029c08f807b0dea03ec07c84e1171e437c60381c902de43225c7c07b212d2e260d2807b03762e2237ac6b5034a052408f80d5029e01ec0dd8b890dea029c8724b89a12e2ed237ac6b5034a05240a3807b03761bd484b8c028deb01f403d86a30d4a0f54031909703ba09fc80d90c885db069408f808d029e1a8c5d880a7217a1c5c38a87dd0fda1c1439080f901f60bb481e43c1803e00fa176c14f09c22f9c0b78be105da0f1403941a5829e01ec351865b0c9e1a947e6816702d206941e091130dea0acc8668be117ce2f14886910f17b2419c0f081e30022046c08f8b89062a43f45ed90f921ae1f745b986f900a12e2688690cd02ea428439790cb0fba2e2c37c905500a22dca37ac07d00f62e4c88490a322260f040b3814f0dea2fc45e3808d171e01cc3818b890fda00048094b8fa14601f403d821b220e2fea5c4c3c121462f1c046816717e22e4c889814f00ea01ec35186a50dfe1c0c3fe87ed0de61ca438a80d721da0284188831502362fb408f82551712078c02846f5a1e6444c1e08167029e1bd40008b8f01ae084c80846f5a1e6444c1e08167029e01ec35186a50dea046c00880a101ae1c5c3ee870500e6084c10a81b30b4e309a37ac03b215a440c0b390ad223a047c5c99113029e01cc3828b890fba1bd43b281e7039a0bdc600511d8426082460050ad9726059c0a7807d00f642b48798b8900e6446e1098215220e309a5c4d1130782053c35187030e0a1fb43ee871501ae028c5c490f911812e265b89055171142b608f81670d6a1ac4025814d0dea078c856911984fe0caa37ac08522260f040b3814f00fa014486086f70dea0e743f687ff0e2a1c0406e807308f6084c10a8c270b4e0e625c9d0a322260f040b48167029e01d403d86a30d4a308c5e98bf7011a084c88c80730dfe1c0c3fe87ed0de61ca438a90ed01ae0c4418a80a10002028c603811b1726095408f905503c601445c0511982d21a8c88ad115222f3d546175113834a05a4141911321de2f9a88ac07d00f6103c8838c3ca227069403d86a521ee443c888cffb17b1443e0d2910d20d2059c5f090cd029e084c03986ff0ffa1b9c5f4803f075e2f92886c01b003a2dcc82a8b8aa217007c1d4803ea0d31a8c834510988223ee4883c5a70c41441610d8bfaa1ef0a0c877c07b1f550f067e690ef05062eac1e081c1173d43be7e68169175243bc0b38ba3034a2e6c8518b9d04262e64046814f00e61c143ee876521ee) (q (ReplayFast.packedGroup 6 0xa1607b86a517c60a1460e89db06150a165f1817f042a2d140ae82c303a20bcc17b85ef05c2176c14249db8376303c18f8c028517057410a84e105162f3a36bc6d713b6088c1168c0703762f9a4edc41b0dae441c4ed8be6850f0a9485e82868daf1b5c116822309c21a8c7aa8b46971f1e2c2184b4798061c260dd8be28dd7079c5d546d781ee1ad435186b10d661b5c20b83d507b2020430e833701fa100a36bc4e10836441c5f181bf186103f604d864481ef43cc07e807d00f61a8c07b8f55220e410207bc0f70bad1b4e38287dd0f6a2f1c5fb85350ab22fd22efc6a30d4a0b0c51045d78d462302146c70900e50a1e5d484e11749069661e84e11f6d03de07e814f00fa01ec35181a502de05b4143828d01ee175c7aa910720da0b0c36986eb0bbd1b4e5d6840f1749175e85191070bad0a3688d90a317e2441c60c40f7850e06940b680fd029e01f403d86a300e61c043ff871f1eaa441c14680f701f2029c8038bac81ef0694143828d0e061fb438a86ff0ffa1ca40b7852b029e1a8c07b82c31f722f32146c7030fda1c5437f87fd0e5205bc07e90a317e23ef45e34287850e436414685df97162f5a146c11f051a048c2ef840f206a437a2efcfb70bb3101c61c45d7a09a103c5fd4287834a05bc07e90a321b20a1c60c9070850f06940b790d9023e053c35180730e061fb438a86d31eaa0a1c5c78bd6850f03cc283811f02da05bc146814f024a048c36b80d9217a10fc2ec85d70bb6177460e8b45050d17665a38c271f6e177c2ec82868daf40b45b646d381fa428c0a780730e061fb438a86ff0ffa1ca41468bf1209a40b47ec41a5834a03f4851814f0d4a42b486690c302e24364184821500e61bfc38187fd0fda1ca438a8b930dae2ea43698bd28daf2e4c07e90a3215a0694861817121b20c2410a90cd029e1a8c2708f55179e1b5c5d24b93834a03f485190ad218605c486c83090d462e4c08f828d0d4613847aa8bcf0246437e8168b7ca1b303f486ac07d00f6441a866c07d00f61a8c88390ff2229430e07e90a3215a05ac86182c30d4a21927dbc6a31f6d430e3518c231eaa138460e50ada09a13845fb507197e208546134fb9a15a3ee2369c1750da642f2837c46d09b141a62ac8a2aa08303f485181a517772eec5e14fbd834a03f48518bb3029e3ef27ecc0fd21462f1c0d28bb3029e1ad45ba8149024630945fb8fbd82da2e7485e86eb1e130bac0ba4c258d46138449e4c19842644123b1c28303611c4605380d88c23156478f460fa08a1e3a146c0fd00fa01ec146860f1802441c5d0460f851a01f403d86b10d66183c5fe905d1815183e07e90a3051a2fb4109814f00e61c143ee87650e061fb438a81a5051a2ed407e814f00fa01ec3078c0702da2e7c05390f701ad183e8518bed04260b0c35186a514420bdc270828318060f6400a81b0851b01f403d86b10d66417414642f5858627fa146c2f517ae069407e82f51742428c0d38bcd178e2e2c5d782c301fa053c03987050fba1d9487b82f6850f0a341438f0885eb03f403e807b186e18745d08fbd05ea0c54613862918490bd661b80fd00fa01ec30e8ba11f7a428c0d3861105ea060407e90a3034a43645e1814f00f606c460c828305360bc45d687110ec50bd607e90ef029e183c03987050fba1d9414182f48c23069407e814f1772309c30786109f7b03f4851807d00f630dc30e8ba1034e1ac41968a65062a309c7de840f20dd3ef618a81a5177203f40a7861180e61c0c30887ed21de2e8c38a828321793ee6611816d174530de35886b30c89308637f807297570c5416189508c23303414d90ee834f44741068bf081fb069c5e2808d0c22053c5d58be720d201cc37f87fd0f1601f403d80fd0c3a188c5f48be50ab20ebc21a41a7834e2eac4ed41a7834e06ec0df81a517822f545d58c090d6a1a8c35886a50ad630dc7aa90a50ab230c45fc84e10586287a0d3c1a702d643c2308c1a702d6184410b90f08c23069c0b58be1042608345ec90a517b503f60d3816b01fa0c4e189821904362f82189cbeb042e309a07ed0f3034e05ac5d5807b0d4a0c4c5f58bd7184e30f407e8ffb17f503f60d28bc3029e3ee403987010ffe1d0438f80750d460b0c0bf81d103c63ef47ec80fc86272eac189861117ee1a8c5c9c5dd222d0c4e0d3816b0d461ac45c9832d0626410461090c3178a2f845f1907117b5432618a8a52a18701ec0dd90dea0e30c542708a52a083069481e431397260694189903d976206ec5da4b93834a1a8c5c98b89a14a2e225c9c31321ea1044879814f00e60c4c61087050fba1ed437f87fd0de601ec352903d09c22fcc0ee90d703c62e4c5be503d829e14d42ac90a517e9308603e807b0d461a941de83d9002a07848264313882243cc0a780730e0a1f743b281a702d61a8c7aa814f171e0a2c2ee8c1c85171a8c35282c305e6288417b831309c2137c26e85db0bae2f8c5a2828585160a147844b8f8bba2f3a0d3c1a7171d2eae0d3816d171f2e6c0df8baa97171a8c20790fa96f71cd43f6876305e91b3e16189b6834f1b3c0d381bf17a92de6067847693b706fc61d47118fda1c5485e46f58d461a9487e82eb14411b563518a528d9f069c5e2461180f60bb63528ffa834f0bb436a81a70c221b3c141907d17bd1b3e17686d5034e05bc5f381a51762) (ReplayFast.packedGroup 6 0x1d8c06b43138d463d5418945db8c5610c22ecc417184d0c4e5f4831321462e547e690df17d20c4c8518b950d461a9407b811d015602840098011077e0bdc7e68c190bb22e945c8801d0bb601cc2028fb71855176e37f87030ffa1fb43738715007e036406b839d08f60a0c5ea45d997d20c4c8518b950d461a9407b811d015602840098011077e0bdc7e68c0b1832176c2ec80728bb7428c61986ff0e061ff43f686e70e2a176c2ee8b8d20920074141803f01b20e7423d8bd583622d1e03f83928bb7070461f4313877e137c7e685db077e2d1c5f48313077e137c6078bd50bb3103c2ec4bd5a0ce078c35186a501ee04740508fef023e0bdc7e680730dfe1c0c3fe87ed0de61c545ea81bb221a01440fc8b7297ab2e7c5ea8bda981f303c61c4c3b862a05d2619d0131759302e6018bed0bba302a5f4c3bf0836309c1df8bf917b607045f44bf9877e30ca2edc15f02aa2e6226fc0f32079069e88e81a717d90efe35183bf09be13742ed85dd17133d5460e45db89be406410e8bf089bf0efc07b86b50d461acc5c484df2146087c5e18b9507aa0f642ed8ffc89bf1a8c7aa83bf06262e2407b86a30cb6193c3528bf91f9a04745e182b30142087426f855108f630e461d85dd17c62e940bf828901b61c5c3ee87370356166c6184c3b9f9a2fcc5ce815f181d30e65f581bf187d137e10e86a30d4a03dc08e80a11f9a03cc5df84df181e41345f18ba502fe0a244db80d7039a1c5c4a787dd04921cdc4f8860d0355303e35186a501ee04740508fcd081e17745ec8b9d0512035c38b87dd0e0a01cc0468bc689bf03cc5df86a30d4a03dc08e80a11f9a30f47fc90ff0e2e1f7438284df00e52fe68528b9497871ad435186a518752e560798bba97131a8c5c48b95214630e45fa85dd20a12ef65ce90a1178d2e560798b89172a2efc03f83bf01ee1a8c3528313177a3f3408e8011014207847aa90f317852e5603f80f301ee1a8c3528c0f082a2ef4615811d0bba00440f08bf4971301fc1df80f70d461a9420c90e51712047400880ab03663d542cc90a3183203cc5df8091080a0e1c5fc80730dfe1c1c3fe87b70dce1f7c5ca85dd186244163138612972b02445ca8c3f003a0ebc01f4bf98d621acc31d8bfb17f2189c1d78a98a1cb03cc20c8bbf077e0c4c048807f01ee1a8c3528b891f9a047400880a103c23d545e1c405178601cc38187ed0e2a3fe42ee8be317aa2e927fccbad17aa2faa5e1c40517b22e7414480731ff241225c4c0f30d462e245e150df82be2eb45d290138bba2e725eac28901ad0efe07980f70d6a1a8c352822317aa106c5c98223083618741df80f301ee196c3278f750daa0acc7e6901317613cae10b8bd8877f088c07980f70d6a1a8c35283bf17ab2ee47f7811d0156106c5ea43bf844603cc07b86b50d461a9420d83bf177a30ee7f7811d01562f5686f8080877f106c5c986a321e6106c7aa82230c3a188c1df821301e603dc3688bbf21d201cc37f87fd0f162f545f18c31075e43925eac62321e60f0c7958431075e30ec2ac8bd4877f03cc07b86b50d461a941df90a317663fbc08e80ab08363ff486fc09b0299406607980f70d461a945dc901917e10efe1df822301e603dc20d861d0c46437c8268bf517b22fe42038217075e1b445df90e4877f021404883bea033406408e4bbf82be058c5d48fcd177d40ee0dd903a8deb0c544fb46d58dea1b52881c6a3222d2ff65fe8c0aa1fb0b0c14489aea03f0c4c80f8308a0b7416c1088bda9873106c61c50fb9eea187284fd09f02f5288635186a5144143e60ad815d184543de2ee8beea1eb156458950f1824630923bfc7ff0efd43b610e8080a1d31a8c2048407222d03ce07985d6a1cb01cc37f87fd0f1606fc61d910117a9437e35281dd04a3094404050d98bba2fc286bc11f219b00cc03350c387be2ac2838c0731ff20362079d07101e542f635886b3045e4172838c0f70da1309e35886b3184d41b6260856ea0d31a8c1ec50418bba137280fc20f04322f6a803d0a517e53ff610f808096ff30ac2ee8c38877f2dfc1df8bf49f6f1ac4359840b184e3eda7ecc3a3085d3ef614489b69f73411c0bd4c33837606fc604428582b60a12613c22d20b9303e20e8c388da31ad435186b108321544368854c975701fc80f4b93845a441a5a2cbd903762fb236bc20d042e2f6a368c4870add0a160538289207103ce81a828501e602345e943bf843a435a079c6d7050a30f461780f318463ff41df40f38dae0a1461e80f321460efa079c6d7050a30f407983bf8bba2fda079c28517ce1b5c61e840f02b6086c03980f30376301a079c7010ffe1b4437f87fd0de60a14352821d21ae07740f08b8103c605f400d828b00a20efc079800893b701e412e45db866e026c20144df812230e2142c6a31eaa0a1226ec309184d0bde047809118090a2e00d8054850f18344a442858dae138487f815d18560244142820700e61c143ee8765050e2fcc1458c1d045608845a3428b89c230ac61986b10d661a94161828b043e0bda145c4e1051630ca143d0a3043a2d1a142c4e11856024436b8c3309ba137c87f815d01ee1a941768bf3042a01cc38087030e0a1ffc3f687dd0e821c543b282850bb630741878283050d176e16182f285ef1904601862b14610bce61586b50d621a942b59069179d)))) (q (q (ReplayFast.packedGroup 6 0x6419686b50d46196c32786b307fe05241df841d0a9a15442b7848b05660f1a1dfc6b3040a1ad435186b10d4a15ac1df82c30ec6138447c8a05143e27dc4a9804f02e62dc21dfc6b10d6a15ac5f68b75178e2fdc5fa83df062a156451c41a58dae056c0798b5316c22d545ab8097080e01cc38287dd0eca0b0c0ad80f30d6a1a8c3588b510e2e0c5420e854d0aa2306c2b7828909162d3200cc01901e6072c5a74019803206940798b5b05e701d47d941cb80563d5a0d2c65b0c9e072c5f186cf039603cc5af801900f61a940b682f3058606945f941cba14a006432d864f077e0acc0e586d08e0f42145b746d185ee0f1c39082c30bba195c32785ab0d621acc31d86b50d4a2fac5d68c3f051226cc36889b507f216dc1da89a88bbf43c45a441cb803201f403d865b0c9e187431181cb17c630c410b85df0d9f0acc5d2900705121a9436745df9856053c03e816d179e1c2461790e900e61bfc3fe878b22020e741d083ab185230b419a848f0725072e852865b0c9e0efc1598019029e01d407986b50d66072c1e3872105861c1c5cd8b5317ca2f140538027080e025403987010ffe1c7c07c811f0bbe019a383c07501e61c1c1448fd116991c1e0bf807b00fa18842cc814f0d6a1a8c35986a50da226bc0d583f9078a1ce401987b70e0e01cc2ec83b51e411c8603a80f31fa22d521e3c6b50d661a941ff8149078e0b0c368883105122f945e2872116e520c63528b99174e1c845b643c797ea2f1c5ec8b75173a0f7c091828911dd0efe852801902da0efc1e382c30e2e01d47e843c78d621ad42b586a317ea2f1c85690f517ed0efe0b686b50d660ffc0a483bf05860f1c3b1c6a517022f4c61a872182460f7c47b47178d621ad42b580f30d461a942a58b6516c22d442ac8a1e8da31a8c35289af078626aa1e3c4e114410efe35886b50ad61a8c5fa8bc716ea42b45fb855921850bde07986d116a906960f0809d034900668528018834b0034020404da052015200cc019009a2ee40af8bbf202a2e5a026c15b02b243e480a8ba28033069417b8bbb077e217432d864f05661a94161801917c63ef45d240198cb6193c15981cb0da2027400c8763051217745d6401985861a8c35289af078a138461985dd078e029c5f58c3d083205fc2a8847b050a037c38b87150fba1fb436c87430e4200240e880f9003201340f1811f00ca2e0a3b1c5dd17d51b460798830877f0bdc5dd865b0c9e06941598bf117b22e7414486d1077d177e1fc84df876a01121dfc6a3215a277217bc0f304460bdc0d283bf08361b4411187570cb6193c15980f30d461a945a98b4d16b6152c87e41a589be1d8c42e901517760b0c0d285dd05e70bcc88141a5a02a06942ef485da082307242cc5dd187920c62ee8b688ec7088c079876305ef2d3c04e82f68ec7137c20d9015044603cc3b187570a951d8e11180f314420b0c5ad8757813a0202384cc2b012a2f3a369c4e10bbd17660798b51012a2d8226fcbf3077e2fec20780f316aa02745d981cb178e137c03980871fa22dd226fd01517f6103c5fb84e10da501260168048877f03cc5aa809d0627088c17bc41b0101073e013903e8397072c109821117c1072e7958bf081ef138460a40f3862603cc07b86a504560c3c14a8fe506261d5c079c31301ee1a8c35280f309be047400983d900fe1054185830f06220a0c0e540f3862603dc35186a509be0474008901709be3f3418981cf061203cc82b85dd20b1073e18980f7077e1a94117830b061e0c4414181cb083a42f20e5c6a30d4a03dc08e80a11fde047c7e680f3039642840b08bd283972e640ab8ba881e70c4c07990f30396073c2ec8ba0839f0c4c07990f3039603dc352822b061e0a94141830b0622428c35181cf1fde04743b18bc3023e028420b8bbd042a0c220e7c0f7062643cc38481cb81e603dc35186a5077e137c08e801307b201fc2028417203e2e22079d0f306260bdc07b86a504560c3c15282950616428c3588b8d065e1a8c35280f301ee04740508fef023e0c4c831830f05060c2c18886b50d622f0c5de814d042a073c0e5830910ba20c420e8063049e15ac42c88631822217a079c6a5062603dc18580f3172a2ecc1048bb5083643ea5c6c31305ee03dc352822b061e0a5418586b1171a0cbc3b1c6a30d4a03dc08e80a100223fbc08f831304560c3c1528bc300f210147fa80730ec62e625c6c31305ee1d5e07b87098d4a08ac187829501e62eda17bc3130cb6193c38487571f9a0bdc5a2d0b521ce0c7c1574757811a03cc5d74709862603dc351865b0c9e1a94384820706160c3c18882830eae3f347f7811d055e047c00880a1063e078482d8bbc8eaf1a9418980f7040e0c2c0798bb104161d5c5da4709862603dc35186a509be047400890170e120efc1898b45061240ec6054b458e12101418983bf21791c261df831309be2e24113822f18160c245a285dd0e112e2635186a501ee04740508fef023e3f34189830b061e0c4414180730dfe1c0c3fe87ed0e521c540ba80d71731137e26f83bf862603cc07b865b0c9e1a94110830b061e0c7c83982ae86271a8c1898b8901e60c4c83a8bb90d461a9407b811d014200441df82f717f22f848518bf1034e177426e822d171a2e440b08c2317ab10746134b918ec601ca5c6c40517251d8e38187ed0e2a) (ReplayFast.packedGroup 6 0x2d3a26ec0f316b5122e0798b66878f1cb40ba43c58fce1d321dfc6c50c890c263648ef885eb13140d3c67b0d310696009839481ef1edc3b340438032196c32780431f9a2d12021d0a50032010c83e82f701ee009c7d88045034a009c00c82210d4a0c3c03e83071f621ad4359861d076a093c1e341a5a1ee0c2207bc019008641f45db80430d6a00640a480f720fa0884352830f05ee01f418386a317de1774184861d049e1c1c47c81cd11c903de00c82210d4a0c3c0b7907d01ed010e0d28043013a196c7ef8280834b0bdc021c283214a010a039c7fd0e39010e00c90dd2066072c0798b5316aa08442ee81a516d1006600c8043077e0bda021c01901e6122c00c80f3078a010c17a90a3034e1ac41968019077e3f340798b57200a2d345a8815f062a13745a580a30bb205a45b2840d00e61bfc38187fd0fda1ca438a817b01ae0364141852d0da917660798fcd169a1a8c7f7811f02ea1cb439787ed0fba1c5438280d900e611ec202840d0aa22d9226ec0f316aa2d5c3599055169208140f3896485eb006407982f509170efc5ad42f5803203cc17a83c5877e2d7a17ac0191f9a196c32782b30d62010c19682f5077f0f1424586b5008240fc03a83be878b02ac8428f9e85eb1b541e286d71f9a03cc5a98b57200a2d34144815f00e61c0c3f6871520be0a1605180d68087010c04e82f50031010e14280f316be010c5b480f321461c2217bc0f316b10a1600c828501e60bdc5ad448b80521ad435186a521150f1e1fc8068877f05347f7428580320a1417bc09d05eb1ad435186a500823f44005802921110a167e680f316a62d7c5a88b4d042e055414481a516d217748528b54834b03cc352822316c2176420380730e061fb439a81a5035605f40bf81e116a9069611185990836188200cc1a50032428c0218bba834b069460e801921462fc40219040834b1ac40d2832d0032428c352828518062f3c5f9831505e90bb60c081a0850b00640d286b1065a0bdc85182ed078e0b0c1df828500821ad435186b100ea01e42a8854d0ade130402343c78d621acc320872117d90a161e386d30586301c5e9831505090efe35a86a30d661a940148027204600b45b7840111f20f0c47b42f7a1460efc5ea82f6834b069400c82ed0396428c17b42ed808600620d2c0f303962d7a021c41b172500660218019176a2ec40de8bc08087010c00c8c1d034a122c60684dd0d620cb435290d91ff601ec03f82ec8917307461184e1184613745e68c010d6a1a8c35886b30c82307c2b585590c562c420d2cc0d091606922efc2290c41152e015804489171074358832d0d660bb403d905c85db1ad4351865b0c9e1ac42a685510ade130c24582b3057906965e68c2309c21ac435a86a3183e15ac87a4043834a006436b865b0c9e1ac4196804305da2f8c6018bcf062a024c2ef8c2f02da0acc3758ba485db010c03d8019034a152c0b682ed0cb6193c15986b1065a1b5c60586cf178e17745eb46cf8daa056c18a8093078a30cc03987050fba1d9436785dd17b21bae14489bc8d9f056c5f58bfb0512306a2a5c0190d9e152c3a08c06850b1a8c35289f709c22162021c6b100320cb40d286d701e61ad4351828516be300c5e7831501261c042ef8c2f00862f3c35a8b7d02921c5a2efcbcf02b61a8c35290ff00e6294c4ff86ff01ea1ff439481790ab230aa142c6b100320cb40d287390dea152c2ef828501e6073c5a842858dae0c541428beb0d621acc320871f17c90a1635a86a30d621bac021815b0126103c18a80f30d461d8c2a8847b050a40545a6476381e61a9403f81dd03c6402a375c0f30d6a1a8c3588b690087009c04c80430d4a2eaa2efc52b0dae1ad4351814905da01fc2a685510aa611ec2ef8bc517ae2e2c5b88089050a40545cc45df82b60c5404986eb16e6048c2ef46eb82b6177c0918b83081e0a148178b6c8bbf1a8c375454b8d62006419685df039e03cc3518b510a9643222efc6b1065a1ad40a482ed00ee1d8c35a81490bbe2f4c6128fdf16dd1d8e18a87410e2e2e022efc0f316a2177c5b246f58dae2f6c5e48bfd0e82301c37a86a316ee021c176807f0aa211ec1429015173d1d0635184e111811ce63588019065a06943598c0b0c821c841618b7f0d4a17745eb831513fa18bc61f472197f62f1c5fa83150e3f18ac532471782462442384c5dd16a906960d2822905d906960d2807d00f6187400c8c36834b00640d2870197e60b0c60186b1065a2f3c18a86a513fd1bd607981cf16ad1bae0bc89050e5e0f1484346d18e0a01ca367c6b100320cb41df81cf0d6a1acc352820502921b3c16186d10dea13845e986eb17011bd635186a513ee254c18a81e716e11b4635186a517922ddc603812309c223e2367c6a317da2dd45e38bf702460c542708904877f03cc35186a516aa2d5c5a8854b05861bd20d2c6cf17b20b0c00c8bdb034a1ad435186b10d4a0cb41df8bc50132009c18a89f709c21b445f346cf8032069436b86b50d461ac419683bf0132009c36786d1883a010e2a685510ade130402146cf82b60f1c161817f0da21c043ff874103a2078c36746d18da230145e88c35012643aa368c40700e6025c04a8bc88d9f009c04c86b50d66409c0349025076a0fe21e3c6b10d6a15ac3518bed178e2fdc5fa831509c2156452843bf8d62)) (q (ReplayFast.packedGroup 6 0x14da6f1cde30aaa156c6f24de39d7215646f14deb9bd63b142ac8de89bd715542ad8deaa093026c0fa80689cfb39f41d18e86a087106c1cc5041843a076a81fc21d03e6077281ec0131f9a3ba4069503b8b8e170454850338b6a16ec2d78a8aa05f19fc2bf85aaa0531704813c58f1e061a2a812c44d092e0d0433150238702005a5f8c44b17e13e0629084bb08863e022c6c5750b19407e01c8b4ca0330f7c1ee8ce8a02b199477782e12119404e170823f1e254046319900b8dc21fda803c01b07be014a7fdc1e700a242640e84ff9844209527fbc22106193fd63e187649fdf0244203907091ef009447b4fe5844e02027ecc2cd060d3f4601c80169f9b15fc7e2c6810cc52dee109817f05122dec0d54fbd80fe01e40d9800d00893ede0b280b101dd3e4e2438f9188320e62613c413184d3e160a9901101b90806100825f813601a212bc25f00ee095a7afc2f904de0b4a79fc52700c6053279bc221061d1efe35684a10f7d3cae2b985889e4310ec250845c9ddb1b0c35e4eeb8a3a1af2770c51d177d3b7e28e8470987f1afc34d4c3d889613da61cc0ab022930d61b084789867193c35e4c3188e230be32e8596985b11147cb4c2b844e0c32614c44508e1309e19e83948fb31f143ec4c258d7e1af21bfc5fd0c890dd61ba800f06fd308e3af86e10c69308601983f1066e0dda60fc79d0ec9307636086bc9837145c222847290c7042c4314c19888a11da60ac36d08ed30461b38c0f888611d2605c36708f1301e3648566980b1b142b74c038ebe1f4c2f243398cba165c01c833906ed2ff6221847297f71ee43a34bf98d8a1af25fbc6c906552fd628d8bf08e4f1c9c3b24bf38f7a15725f8c10b09ed2fbe1b38f6497db1e743fc868c97d71eb45f4c79908b92f9e113830a97cb0d4c3b3878c97c71b1c35e4be1885217cc1f44bdb819a11da5ecc57d17af15ec00b4251888a13d2124c24904a12ef62818bbc8637425418d4bd58fe63bba5e9d08d0d112f463c387ae979f09a41694bcd89963e225e4c18303b52f1e3f987d8978b42e43d68bc38fe61a325e0c5750bc92efe36486bc977b10f42734bbb844e0b3c8354bb9881e1df25dbc51909f52ed619a90ca97670f541ec83371e4d2ec6010808705e20a161428bafa0021bca178c12d00a103de106831520ee03dc1784bad8a4205325d5c02700cd150e2a1844b09e92ea60b280b102292e9e3038400974b13bc778456d80f201dc30e45698ada1ae42b44b4f80a22d3c0bb4ba3816e09a408a4b9f82ca039a5cec44b0a2a14e427a4b9b834209ac1404b45866a12645a24b998116008c1f18054972f045408c80b909e92e560b7854e9727004c05680af07362e3e2cf85a30cc52e3626d85509717160c3314b89839e05125c1c341067e198a5c0c51f07f12dfe400837696fb0c9435e4b77876e01125bac2590d8e0caa5b9c41907352dc6204877c96df05ac0404b6d80360e8c1f1803f16d342fc02946398446096c2ff86390d792d9e005804096cb40047fb4b63844609525b0c21520412d7e2ff86bc96bb148c35e4b5b861a09bc16c4b5985fa02025abc16f16952d5625e84431f2d2d4e01c837696a305dc0298b4fa0621caa5a6c80106f52d2e1178f3696931c3c37b4b4588320e4a588c3e300a528e629184729443156c0bb4a0584f2198a4fbc07700ea0c2a4dac2030d7926ce15a830e935f0cd41bb49ab802a0de24d4cf410341254e3be8ff691f31df45c748f788b20302477c3350735218e13482d890bb11ec2cc839a90b3106c418c3350729203e117830a901b1e2c217480b80a2202637b870f017d201e19a8378900b0cd41bd48038d5e1dcc18d480186760ce433147ff8062080c1fb80688ffb08bc18647f58d7e1a82158c2b101d11fb63c4876485631a0c15542a98552195415847eb81223f623f4c40922011f9e05290ce8fbf1a947af428582a60a123eec15301b1162e333858a8b1b199c2c647db88523b8222fc66908bd1186334846088bb19a422e468b8cca1a2a347c6650d1d116e334845a8fab3bb477547cb85c23b7a2c7c6670b1d161e33385868b13199c2c447a18fea1e823e2c7f50f951d8e40287628f0720143c14749900a1d22392c8050e491e8e3f687a28e1f1fb4387477d8ffa3082366c7fd0d991dd63fe877c8ee71dd43b9474f8eea1d3a39fc7750e7d1f0e3e287c28f631f143d8479d8f8a1e723c4c7c50f111c9e3e287268fa71f9c3ed47878fce1e1a3e6c7e70f991d0640787408f73203c3ea47b7901e1f4a3b4c7690f711e9e3b487a68f271da43c9477b8ed21dea173c7b705cd1ed63db87de8f4b1f743da47778fba1e92397c7dd0e5d1b663ff86d88ecf1ffc3bb46af901a1aba3b2c80b0d5d1d8e40186ae8ec32004357475f90121aba3a6c8070d5d19363f5864c8e831fa432642e78ec20b9a36cc75f05cd002636c80088d9b1b340044739814e3f1239ac6791f211c862928f848e3f19ec7c942d58d4a0b5227bc6a309ed13e635184f889f71a8c27d44f58d4613d216bc6a505ad0b4e35282d289fb1a8c27e4043877a010a38ec0f320851c5e33c8f888e2b0cf479f470980563c82383c0f316c91c160798b628e0703cc5af470181e62d7237fc0f316ad1bd60798b548dd703cc5a946d781e62d4236ac0f316991b4e0798b4a8d9f03cc5a445d981e6) (q (ReplayFast.packedGroup 6 0x13342b3436586ca100a8f0c24f2329477e1b88402a3bb17c435747d98fb216228edc34d20514456114863e9d67170c88a4a7b895a12bc2508a7a9bc712b4250887e9bc312a444f4d5f8512387a6a0c2290c3934f624f8d3d0aaa156c6f184591a8134f669e8eb30aae378269ec4591abe155c69e51a38952422a5a7c087169d464604891a2a27f02348c851258b5e44925a8c08716a13fee0448ffa9b7336e489f50f58b7a43d28dbc08d02ed2dee0af8b7a8a6f102429b4b9388362e4a89bc5eb236d04e616f813882bb057489b51158bd6445281dc5af20752c460458b1085e3008417851d58bfe19125b6c08b16d942ee10990ba8fd302543f450c180364302856c51d2159471628d91d48317062c8e243c9880e0f228ecc1692099462e04d918aa2e300848b84c558a4e31528aac6c722a916362f5858ca28f02c48a351038bd2440a3fec16f0ff93c862848f2097e3146c5f84b9f81622e7a145c08505153c963608f24a3af1a8c352811b0026046403e83d902ce0062277c16909dd433e36090ce974b05a45d24f07844a3c1a8eac10b09f1474e08584f70cc20b628e8c41d045202028e7c419090e2ed28e6c4290ab9472e77e81eea39309bc15551c7897a11c2795c5b30bf23caa39dc21f036d07160e28f2b0f921cea8e2c2930369470e0c081b4978f2f1c346500b8c6a402c34751c184d20b528dfc41d237b05bc2a6464382fe190a8ddc93705be287282dc50320b546e67428e990bba38f28dbc34f0b1946d62f485ed0bd62b0282dc5110a1e24726cdc81d103212c44154cfb99f6416c6cd51b38a3a11ca339c6730cde2d028d8c5030a1e22428d7c6830d020e5a2dbc5c30b6e173459951ad8c1a2a52442c8890b6a22128d5c2d903e61f7a8d4c5d10b9e2a328d3c5ad0b8617045495033951a40cc54451a589223e72277c0b909dd2d2e04c8b4aa3470eb42ad8434975702645d551a180523ca28cfc1830341467622284f6a33705a461c41398a0e04e28ccc6631002465e2c08016a32b1b1c32043c986660f741e4519385b20c3a7b5c1891ed546460ac8b650e71463e12a860104b9463629086c522c944ce13391328c3705ac18646198c3201fc30d518b83ea46260198064a30f152c0238079230b003c1c945878bee161a892c66d0ae6449434551838bee3c128c0c527029945fe2918476a2fb140c21e845aa2f70c7c3224b5180422d427facff50ac1413627881168e8b07443a2904ca2f30c7c1864cfb825a048467d51778c063c3a8bac6530cc20aca8b9c51907fd45c6096808700a52d460968b50969300840438b48a2df136426b916d8a46110c23b4c9384160844649516b8fee1a3a3b4c5330ed21c6a36ec6dd086545a60e68ee6a2cf19bc34646e38dc6116a8b2c6010d79458e0a9817a998f010c3814c51998e0f8462851618a06380a8afc7f10f2e11828aec5750bd616228adc5730b0d3e16363912298d7148c5fe4b49825a2d22502c5931409305622185231829315e14482171f093156303806308052de62928b78988b145c35e4c439886315c620812318a9310e6218c45024e31aa621c12d0242310a5a4c053169203028acc5fd0b2d455e00f803f06a61d9c3745155849e0cba15cc67d057243928a9c67b22a30aec872514f8876116a8a6c76706a131ce28d810b028d31c663881bd18e536e60df81c11b71452e0f98254a293146c35e4c5b9a9e316c0df8d44a28f059424780e8a28b146c0a6512d804e44b21dcc02d0771450e00780151dd211d28a0c41b072944fe6e381bb1b8144f603c80770c4144ee1f89139866e0f42277c4ef023944de27080fe9ff708247fd513582b2029c06f5133889a44c61a28662a25f13c478d4643842206aa31fc63f0d6e190a2a1c519079a150a896c09900890c6e18d868ea257105c1a283d2a2531f4c3d7512781d20aca417c82f009e204a892c7f10f92161a891c6a50d794486221911f8d06198a88ec029008d446e2238378a22f132c7cb5115869a163a889c5210ad544462258c2709e9443e35b832ca21b1aec884c149028e00bc03447ed8af2165a3edc50b0fda1f6a881c60d0aee1782880c60700c6081287fc35906d6005a87ec5f921f70b8411d81f0a1f319ec87250f79c0238542ee8e1ea1eb06a470e50f38cf243926bdcd7b1c0e0a2472550f1817a117269ac4c51a6943ae108877ca1d319e434d50e58d861a6a86fc259065d43763308280a1b33fd42af50cf898634d2865c2e9065543263ce845a8c9b1e7432650c38bfa1af285fc52707fd42f62e48f04a15b131c23850a58aea1704851c6711e09428635d8204a133147425d8bfca12b103c309c6130f6a41da846c5fb21172f0c3a650878cca421a844c5750b11421e84690758b9e1a2a82ec5750b8a162271fc3c309c5380e21e845c9af307341e18e3f1af20a2470145e58786179269dc6bb02911d6e3e9875a99ff1d7c3e6858699f333e482e8d3b024e33fa3aac7590ea933e667c8d98a0e7112c27d505f803600fc85f828a9a6b19ec34e4be997d21d3260fcc1f08b52f4e3328bd299f334d40968cf8a0bb04840918ce6a0b7049c6805059844a06240d95057843e1f920c8c03300d1063e0c781910cc54156331819105b1414677284a90a5a1eac3de855ea09b082483b4eb987a60f6428c8c3c9bcb070470e45378aaa) (ReplayFast.packedGroup 6 0x19a4982930314d94b4615b8f8ca59709a43ef498d931a477e8ef92f306ba4b4413482d9020e3c4253fc7a909c9263644e92f91d4209a43ef80f125fe4b2c57383db12e23a8454e930714fe2634528834925b60b8497d5307950e0d2497092db894622c2965c3db1d424bfc13487df01e22a7496d930714ee109496552ff84d2067c3ef810725fe3c42965d30925962b52984c4a7113d4c1e2f692f91d420f6c54e82690fbe03c496d93010cd24c0c982ca3705c225aa97fc44d25fd4c0e3b087a915ad4c061a484ad25c14b6e7508add25b62a0a97fc6a50cf64b4c33152db87b64b6c75092f9153a0d2425692fb25fb294c1708990a5f709a43528c1f087210ec0cf92d30cc619ec57c52f99d421b0c15d92f78d361a8433d84d0a5eb43fc2cb52f3a3be180c9698596a5e342e45578ad715a9440e5548add15de2bcc1e1910298570b6461582d4a5df143c55e52ed8c1a2ca2975c41507a54ba60788146a47f17f43ef923f04ea09dc87f52e78c92422a925c183208147ce33791f2953b492c54e52e5887a0f0c2568349084a116c1f387870f350c7611f831c92db17b42f7896ca5c710f47794bbd977a0f0c56552e1878647a256bc43d1ded2a7e006801506ed2a7654f850b0a022a7254fca9f0a0a2b5a96fc649183d3f162bc8fc4a5b3492c5438b1325b212c492752dd8ba62a1a96dc5ed0bde25ba4b8c5ed0bde25c2539c5bd14e54b6655f8349150d4b5e25784b1110129ce2e98a72a3bf149c301805f23bd4b5657384b314ed4b4e2be857b25712b9611d831895a70a545724a7b8bde269a53cc4150a9d29be53c8a7b14de2b4a8f4c50323d14b460c192b895ff3b3c6fc85591dad2b967b58acda5660b4a53ccacd14f22bfa566cacd15ca12ac5384a79894a12c453c4aff950a128c57f52cf9c3232b40dd8e4e95a72b4c2538a7493df19c433689eea59b48ac17c810301d20aa2750d2c506e60d7c29280cf032e3a82965d0b90a5a2fca964c66521154b1e26b8470a58b149406784772587111c960c4491e214afe35b8596a57b4acc16a52bb895212cc43f52b9a566005c95bc1071eb54ad644084ab11613a8e03c85489d43051c08380169baf375c751855b1bb5375e2ab85551bad37666ec8ea10ab23a9a959c27504ee005a958c07f00f20962957c52d1e194ab611f83189ee30b4c7b88662a55703047e48176a5531d843d48ef6a54f0db419b83d2a54b17b42f7897aa54717bc2f489a49dcb14b45f98ee492ef17b42f785e912ed4a862f785e9134525e62f685ef12f14a7e2fe8c24a24f0be41379126a47f48fc2cb529d888612fc238529b8b564a6620d83929eef01ec0b78f76a3f7180c8fd52978c0649423b7c67d04de0b4c16a8f6b0206041c893474b8e961dbc18c82e905a605340e4804b03dd4a5611f874b03e2012c0a652938d4a005c13a9198a46f3d7c17c9236a5230cdc1eb47a18f421eb2947c601224549ee352927aa51b14b44eb528b8d0216043315289805e4a1e04d8064a50b3dac16952838a46017c1b784029eb70b647ad82d4a4ff49fc280850b156d4a062ff85231f0949fe55f8505162549f62e384b324ee1622482c9050a02241a93dc26f224149e683f868ca4ef3c0c34451838ce2460a52bca570a1a243a93ac5fd0fd949ce3368ac6a4e319fc331526f84de0c0c169526d882e18fa935d26b0a161434490526b9572144c49f5269a4d22afc2898942a4d3142c2868924a4cf2c942858ac4a4cb145c2229263807200d423b526184763c4a92fc5fd245d497656e85051551478630091e0a4b7496c28085071255496e56b850d1251496618682d2a04f17ac81350c98b1e43243e752578a42045c16c52538a22494a7c7c5271f1d2ace281850f156549562fb834f183d494e2818509127149463528f0ea49f10f460f524d85c21d92925c5030a1e14245585217a1a2485a924c4170c752d6e08b8b5b05ad491e1e287d303e21784118860b0c7d49160e48bc088c311843e752318a1e0b84918524384aa18fa920c7b70fdd41862b9866d20c143468688644a1b7436c322523f8cbe1f7a91ec26f24771a041574c1f8cd2307a91cc09b0c7d48de7b591c8a46b0ba41695233806201b2918c5ed245b19a4916874ca3a7146c8e95131868644c2917c6bf0c752bee25284af15f548a62f59228a45b1f1489b522b84de0be416a52298bde17b44b9491ba45248ac48d850b125548ae2868513153d48a628785090a22247a913c03100cd48960b9880288c31e7423052238cde293a910c3450b05487e1748318a43b105c320521b88a6044c27b5219867a104c1e95217882e18825adc11716b524ce2528932a42b09bc18282d2a42715d42f586dea41301d4904521180f20f62907c173118548360638016a41701f41865209822e01e400983d897b7148c1b78bda8ebb1d7416451a38cde468a5f9c7ab17e5481e21685d10c6148162268016978317ac5e0520381e22ef2900c34507b147fe3ce87cea3fb0d1419b8596978f19b45e39102a3f70d8c3f651f9868e165a8fbc2ad23eb059405881169ef73b947bd8f20a3e7129484551f18f8615828f7c7630fe21a3a537c4a9096629ba8f6c01704ee47ae2278662a3d310f45de8f7b08b523e604b88f89cfb39f465647bb8f521eea8f3c6c50ad53d9e2b08f670d1d47963068aeea3c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6e25487daa5734c4406787df021614942f5899114a64bf411d85c925714c6e25488aea63312f45fe531788ee1a0c98ac0391351263698888ad262a12bc2f585c913194c5645686ab095e4c4e2e49304a59b17fc201513784d24adc9664461869e118489b5311846e2372987c44d1f994b367af82f9056a3dac942868325994c363639250a60717e43e55295a13610ba909c6671e251f2e2e092950f9545ae3d492e28fc31f348b541e58bf2199c90981e526061f82982d3050d1d1d161048744a61717249835309894a22c2983c689260b1fc4981c7c9211149462ff9250a0bb199c3d687b10f8a1d94170905d13454be615e8280a55b4ab42c652f3a3fe44da5e8cbd107cd4b6615b92d88a671b443d28532a50b09bc94291c8a5e30adc7964237846e232a95bc011256d4bb63339012a5a72c4c2818ae6a5734ae43a5526185c24982881d2ed16591b66284850115b908de11b91530db12ef625f8bfc8db32ef436c50b984ee3d6a5dec23704d20aec965828101e202f406788bb21721eb43cc8f2111591c8629392da8db32ef44604237838608dc469431d869a2aa211bc6d903860c74914887925a608dc390850111b622b46119102a5bb1afc7d4c67d1f5108de333889d108e08dc45d52d9819e0a02969d2d31181308e33d84c51f111b6633381c3063a48a4969887918461c8454e87210cce2304423889d0db222b2611c1c3063a48a4969927f108e0b8497880f11846470218ec31d2397070c469431d8a4e1a9496d831d11b5308e17490128fb3131434f41e58aea18cc0f287d925b11abe1de823f05c2199c357874f03e2012c3af87cd0b1a0d1c1fd431da5a6149c0e186a525b6266496e887911821c8442382690a02199c170823f0ec61d843b687a9063a22b461192e301e20b640a481c90096472a611c6670ab2171461149998bd217bc2f58998a5bb070c46992cb01e24b4c423866725ba4bc428088c0a5e31d843d488c1217222ea96ec2e110f14b6e2ff8c24a5b315d42f15295a52a4222969c10b25a619ec225826920ab1a9482a8f5aa5a74b4c3308bf2a5a7146c0858bf509f63ddc53c52958e9e1f428e5c2e1047e472a1f9c51b021609a46158f7709f20fcc0a4496792ce4a542e292b98f8a4222957c34d249d49163e292948b3b15dc33a860d035216728f4c41722620f62894d1290bc11f4e1e1834f22fa47a43cd80f10fa6491416c4237887e08da94bc6a51eb60b640089296a55b1ea43e3529f97060e6a94bc01508aa063a926c667242548fe1a7917d23fe163a903c34f219147e624e84190a99477e1a39158a2072274972888a9ee31a947b850c5a61221f2817d2db11013a8603c854e97e7042c3ef4bc58bde49320e1c1c3177b042c9654ad7885a402a4c6c6690a1247ba3edc66f1789090e11d86af1e261d3c174824303d91b6611f8bbc8a631134788452f816a03aa173c2e9048707245e7423785c24aba0e1c8cb23be0b9c4c688c11d422a743ed82e7115a25dc134819f1d4212bc56b831111b608dc4bd823d0b9e1a3c3f887f70f561cf437086330c1618343ef8ac7032e03c40e192b925e2068c8174237895e10f41e1842917e614bc2988429095e199408f82bf0b9e4bfc805868f046e090c3f890d30db21d8a56bc2690cca2b5c44e84af078610a477284af178e22ec1c488d695af25dc56489a514ca0b843b087a925f22b5a701c2e10ec51f6e46087db11952ef617087611e261ea417492d915ad1f6e3ed8bbd252e1b0c46e4bbd977a23725f9c50117e6138a5dec7db05ce3a8436182f50d861404352826905761a6c1408f2f0cf21f7c05e849f01e204fc94f92f10f5a1ebc3cc87d31c06440a3edc2e70fb60d8c97947db8a020b9c75092a50fb6299c4d38af505c219a43b086af0f521dcc5de80f1238248fc17492ad16851f6e75088ad05ce263444e82e711b6481c95290c50a5a19a41e188791176211c17082f50fb61adc8fc5207833e4b4a862c89d087a19a4786887905c2211a5eac67b056e1a7a4c6c19f25a648fc4c6915894f710541ea498d820e4312173c2e71181173611e863285cf26342e68ea114f62f5494b86c725460b9c96e8997150e2b9c596823d09621a3c80587f10fee1e5c39e917d0746071a901c44d0cc50b9e7508603252e1b1c90192a30622047c15f9303085a174c25985010cca1a3c80587f10fee1fe411b823d04861d8c37087c305ce481c2ae84110a6241da981c6c711b5480e293826914ee2a6425785cf0d1e1fc43cb87ab24052f564c685cd14f63a845ea8abf150e2b9c1e18349096245f48f4879d01e21fe491593019dde27925ead2a51d422a744c685cd14f62f5445692e511392f5695282690d4a29dc4b58a6d095e4bfc54c86c70bfa1af43ef813f01e20a0456b82b50f5a2f544df52ff8852173c11e900a94f73a845978a9b15ea29ec28092e523be2b2a97dc3bd07f14b6607891c08b9b477c2e65203a2fa0d1c1fc87df077a480a2e6cea10b9a2b9c2e68971131a2cbc4cb8a5905c24b6297cc0f10fbd173675088ad11823a844c68269033e1f7c2e685fd01e22a7495292f9095a4c0451f897b05c24b4c8fc924e8b9b25dc33482690fbe03c454e92ff156e2c845298a8313222c7c21285cd25f54bfe4bb866925f24c0451f8acb159225ec2e6842d25f708fc1708c22a5f3) (ReplayFast.packedGroup 6 0xb4c14c8663253610e423183f9077a293c53f84e694a7294c13481e50fbe042c0e18f8102063e7253fd05d14cd294e88981c2949f1ab43a5c9a71686299c8d3874a8fa7070c3e986c104d2263606792f88fa709a406787df0216040c95b81c31f02148435286bd0c121f4c8d984790ace111c1b78551002e01fc0c192588fa709a406782810386132415e41e584d207923d6c43d08762bda0f2c1c30f5a079489b8bf3149e2634364925114a61f4c4be89c694a725f44ee4a4f97e61eb40f2898d226e070c364852112fa2774281843d13e217ac57c932f0cde26fc83689d6931b44dc4e8897d8ce226323d6c26912fa07943d681c30d8a49445278bf3150217ac33382e114a629fc281924f0e9a0d345e1866f24e629b41c48aae94ff0b8455b8a538bd6143c9164a4f83861b149288a4f14fe294a527c5eb0386130c5278a3f0876143c2e492068f5b25f40f281c314961eb456e89870d8a494492e82e10d8a49442ba85eb0cce2f143d88aa90786300c0e482d901e24b9c2734adb8d0216aa4bec99903ca2fcc4be4a8193221f4c4bd4a7f8fa628fa4beca7f1502140c4be8b1e95032c6c56d89a516362b6c33381c3178a0b843d8874d163e2f0c33787df252e2c2c2608a8095b717040e18b19132210f49978af90cde25ac4c584c10d1e1fc43d58ada963725f45324b1985c24c0c11f81c9246a484a57cc5c1260d29fe579897d8aea4bf23d6c1c309861e6656a866f12f9079613481e483df0d3c99541e583ca07bc3ce87990386130c53f479983ca1e7457a44c38a722fc20d3c6c10986069a0f7c1e50f3a07bc57a8bf3164210f428181c30d921484889856f0a56120c24484c120aa03c427287ad0f3245f41a68a9a95b71f7c540c43d0a0603c4272852b0ad107be0e187af15ea472c590843d03dd1ebe36292508f3b070c36084c308c314842b741e583ca1e743d7846114ff2c843e98aca88c31ebc0e181e50f3a14840858147017a11842878aca88c3118456547af83ca2bd43cec7af03864b2c08580f10d820aec14080bd222614ac3ce88ad0a0610f45f584e492ff133460247af8fbe042c3ce87af15aa1f4c55747af8fbe042c07881c30a421a9460e8609245210fc3d787d31139259e3608fa88f5f15d4525898715520b841e18ef70f5a1ebc3e2858d069629dc92384cd07c63d54760479d956e2be456e834f087646c4979845a83cb079446e476182063dda357ca7f0ec10fce0e186c50a42448a0f7c9a714ce0b842f58667038614845a1823f03de2c842818bc50f3a1ec422e80bd028e03c435741ef8386148408582d505b207241138f730a7a47140a483bd00962f045fd81ee83cb070c0f289672596040c1f9476f85760caa1f9c5210d4a4b6c56d41e583ca0fcc28188ac8e97491484443f38386148435281e50d5a4b6c4cc83f288bf1dfc3c643f3838614843528c1d07e64b6c57c899115ba294c58f843b047e4cc4541834d1d661f3c3e2879d08be02f43a545ad8cf24cb21f9c10b07e60b5418183051ee507960e1876f12fe148497686a525b6136c4cc8a81087a43c433c85ad265e25ac0f28a949503070c5798b190cf22c6a2d6ca990b5a2cfa4bfc6a50386148496d89990ede2a044bf92aea663148497652af8a424bb494bca65134a2a6417092ae92ff2a0421e81c3265e25fc33c8521252e4bb44b5529783ca4bb454a497f9502136c0e18521252e03c4996843d265e25ac21e932f265a25fa997c34d0b8643224bfc43d0cce28dc4bf8bc4a65b1b04266869895031a940e1852125b62bcc54086791633261c0f28aee9503136c0e18521252e03c4333898714962b545e2843f12ff1ec4357c6af09cd1dbe35281c30a424b6c4cc876f12ce43c433c92ed15ba25fc57b8b19150210ec2d652ed8d8213342b750f183862c6e94b810315b71b0415d832b065e0bec12c9113148701e42a8497f95f210ec2e290890f9e0aec140879d21e1259e08582d505f60bf47b9476f8d4a070c29092db1332259c3b782e906060c147b98a5313224bb458f49678d4a070c29092db183a0fcc4b3867913222c6c0f28b1e92cf070c29086a525b626640e186a50a4230741f9897f14a6259c21d8af892cf070c352852125b6264433382e1178a307c3ce834d08ba02f40e186c10a421a642668967150125fe0e185210d4a307496d8667265a1dbc1748303060a3dcc56d897f2026290a7b9c1c302163dcc04083cd0a764712996c3f315b94cae1a68a6a8b5b0d342d890c883cb16b430681e4a65314942395327895222ca8e5c6a50216112c11b8f5b05b21a0c0c741c38386472a567c4a9159d468e33291a2838709a40e153258d8e3dd419752a98a0a4aa2991c65d088e4a6a990c67f0cc6465e2bf9196a63f17fc1b083f8a63b4a2c00b531782160b520e1c1c311954c46338897ca61b0d6c23b52fd8b821f828ccc03906f242f600a81a0a14719fc8cc50298f261cc24c6c5eb261525f62ba85eb21791f863f085888fb712a4257897c846f042c5f885451855070e4c681c3019e0a043ef80f102164c4411b82b521461f6c29286a50bd622ec2218bfd097a11dc1a38039224a068400a8f4106f219ac33f930d20522cfa851c5eb2146277295cc5eb260d428e2ba85c9214508de06782810fbe03c498892b90fb6149411b81c30d4a0af445d8443262d)) (q (ReplayFast.packedGroup 6 0x67c1b6819b01fa01a2256c14100b244b40cb819b00621b1c2fe89b30d7a077c37a84d90e0a12b40e68c2105ed216e42f84af10b5308636385fd0d7a09fc61086d30e02116442d49b38d8e149c034807700ea01e404d932513660cb20a0c0590d8e17f41348f8502860504140917b23812b2e7138cc30376396a43bca9b159621dc5904c2198421b1c2fe86bd05ee45ec00c52b5802a0044351811d1fc601f4956d06900314a9e15782ab02d603a294bd0a50a63484c2984ae585c22b92940c27f05ed290e03a8a42a4ff27dc03450a7845606ca53cca7909f5016602c90a70a363c44921c0c5240d48061178620a3d310641ca4a3399a6398c0eec1bb1c6101660cd927f00b2149c01890a703ba17f484585970ca2195c1fc920123d201fc92149f394660bac4f9527f8062066c0ee9275250201a290ec16d0175472e08e8146a18b19948f750a783ba17f42bd8596a14b099c88f4ea7879e0fe2158c2b1055135e66fb8ea7062a39824ffc51b08a604244ff8bf1a5d613ea4ffc51b09ee042400b4639a43a0f520eec1dd0d4a17f45fc85a58336070a0eec5fd03ba1b140cd92ac83bb00cc0ee90c503ba44b401991cb0c72078c610833506ee149c2d28a6f0e0a15e402c8f11211627fc329929b0b4e429c31f49ff818a0a047e282bc8b4b15e42fe867f1e22422c062844f0cc61ac4852864483bb18e40f191cb0af217f4019849f09b214941b6835f08da118c0c8807700ea01e404d89f70c7e191435881dd254e051c5f880172116042405886631f8a19ac2d289ff13e628cc5658d79164127fe332868d0fe2078c952927f0ec6264616e82e113fd18e601989910c7243161af81971f01428e788908b252d18e6610819b239615e4019833506ee3c4402c80c52146149c85290970c7201fc10f905ca14717f48e58579066a3c44062803321160a0431f86450c2a1ac415e9213072541763b083929323472c2bc85fd00660d1c025849f09b214941b6835f08da118c0cd819100ea01e404d86450d624a9c0a38bf1002e422c08486630cd6269c34687f10f06265c4bd8991078641725f8c011030a047485190c517e14abe34084b10cc54ab632290d1218d4a5e0628280a503026c92ed13d0c7d49662fd81f0a4a316f454a52478f72178a922c335211548d695d92b497e311145f846d98db24b4a916c2af243f02d433151cb8066066c8e5809b00d209541ae807f0729484e34191eaa40f04240a351cb833618fc019913d00d20d748a051c5818a005a845c26b04da005a706c66513de422a258c2711c1912b625884aca363265c4c8852d131543162a384452189383613980169947396465e81bb1c4532366518e0d03823232651c1bd037e328a8afc22d036543c67228ea9058636d2862c5470a3613ec082854f217f107431f505d8a16417285ace6f0ab6372a852c019216a051a844c5090a162aa282ec5ed07d521de2f692e48fa71f4c43b4fa9996239440dd8e1c820304040a24f9d8d06113c13986629f0314947748017018e11ca5fcc52117f129ce346915f14e53dde25692d725a912b654d8af5095a2cba6f1cde321893dce4608ec18a5a22ea759c6850cc5327603190be983b148460e4c03815a02bc3314bfb84e60aaa569cad31c0e06fc64e4bf3910a2a442de8a9697e3146c27a4bc588a613da5acc68b163319bc3368b0695a706f40e08c8085f70bec5ac48af8a422efa450d1b124b91f4e43584a510d91f2e45084a5115d1ebe01880688e97088c12c44e583ca13940e18521093e1b242b744e583861ebc27287cb0e96070c0f2849f0f3a266413785211f02033c14091b308f2194c32e8447068e0dbc2e48ad3224a409c94d866f160d1d2e0e181e5093e1f2c3ce899909ca09bc2908f81019e4b6414091b308f2194c32e844706de2b4c94d874a8f9713944cc81e5178a211c3e5849f0fa609bc46d887916322fae28188c08f972bcc525823f05c2170484487cb0fa207243b9921f179d2f162728bc503c90f2e1e58f328fa7042c8e087d306063dca5e2c49f038623743608f8a89cb070c3d784e487972ecc1e58f3c896320e4258883489cb13944cc8855214a236a44fc5751e0921fe5e2887f0962227a43fc87f178b12942558a7695f320e4252883a8fa7070c7bb85688f3b30b457c46af887a140c35747618cfe16aa251c8ab1112128c45c44e58fa609a40f2849f03862fac3ce856915ea14ac3b08c2b01e2130c4d386671642140c21e84e50f622f145334beb84d2070c2b487611856042c2a8807f061a2f0e5e48bce978319bc5854b1b8ce227c257cc52106c23e5c22384610d6e0fe479e856895ef042c27d4add8c561b72540d2ad1ded29fe03b80750619293e19a839683cb07940e185210d4a3e0413480cf0fbe040c0858a4f0d921af40a680310342060c16982fb14fe182402c91130832020253fd28114fd16c62d88b3c949f09a40f280cf0fbe042c08181c31f02293c362925114ff14840a680310a4205340348a4323cd294e8d28568949f293c4cc9312949f09a40f287df0216040c0e18f811f3a070c0f28a4f0ad2033c0e18f810a42131c0a6803100d2068403c801507251d2e4d38a6705c21d2a527c1c30ad209a40e181e51f021f4c96c80cf0fbe042c5908a530d6e0a044cc80f10a421a94263928305da068400a8183030e) (q (ReplayFast.packedGroup 6 0x144c3b14b13a4ee4d22528c93d0a1a2c4a482c9050a1a141c52853ffa7fa075456653fd802e044c95e4ba786b60f3c5d353fb85ca14343b153f98d7618ea9fbc1cb065d3c0e781858aa7eb14e42b353f38146058406c53f1a06245c29f7c15f01f94fb604883c09e8717ac7a153eb895e23129f4c4af118d18f630b863c9ee73dcc46553e78d020aca164c1cd05914e1e9c3873b0c794f9670e8d87051239d27b8c2d1174a3dc29f1c2eb27c30b6c78953df890e1c521a1c34309da0f629eecc03002d07b616e81ec935700344d553db8336095a9ecc52306da11c2909d213002d42360b4908ca6b706a49ad4c79811e024c04b8c78a7af15640bc53d5812202346e253d3811e08243684c458d463112028c12d0042021c02885fb22e14aae051815325554f462929374a607009c98153cfa55a0cdc00c53cda132147425d93cb806e11c271fc43f1c7d41d63389074a79302ac05784f6a78f149423b51c78886471a67bc12d024233da9e2c155012a0a329a9c67503524d4a372cee705d61b929e1c52308f134fe1a585869a7319a428887629a6734cc66f4d3799de34dc0918d3e9a6734cc0918d38967b4f0c59e4d9d825a049c6ce53c38b7a17242e78b30967b2cf459b85b916652cf62d985c516794f062e58b36a77f06ec68553bd84fe0cba9ddc22f0c394ee628e856ea76f029c07d53b5831e07629d9c41509e244e29d8c4db022d0cee19d83789edb063c7b64d6f82aa35ba9d7d1d70bb14eb600d803ea7571474364856f239e15aa9d4c89b009e21129d2c00b27490b1e13182c6a74f05b407653a580260de284fc153213e035a3bdc77b0df94e8e30285969bb31b042b74a21812a28826ebcdd71bb106260c4822503614e86054908501cd4e7e7d5802b273b01dc020539ba5ce06dc05a807b01cd4e6633c867b036e01ec0765397813a087c12e4e5b8162396a9cac413067a0e6a9c9c2ed2723099c15a803505010f961f281f0a71f21b40b9881ea71b21e4465817310594e2e208840b0ab94e2605480eaa70f08b40db538582d603b229dc53b0acd0bee17d8bcf21da0ca29c1c4070861436628690d88fb319ec3ec5381819e3e329bfc6a30a3630929bec41507a14dee330865509394de60678c1a907320fc2578838a6ef148c20153759dd211c29b9c2b51f194dc616f8762a6df15d43e68588a6db093c9b5c6c706593dfe3518f7ea3df199428982e323dd4da601c84ac8bb7025c2ed5367827a045a973c18d03694a7e00e80a50242023407d92e7007d062e0c5839b253e005414e81b4a6cb058423e80fca6c7155c0ab91b6a6c311641a84285850a45c28cec51723394d7e1b386050fd94d7628587628883028c2208480a39b142c8e6535b84c60a3a0bac08d02ea411c01f535986ce456293cc509095e49e29abc65f0ca20aba9aac51117a54d4e13182eb051d4d462fe934f86ce1fb29a6c3d50bfe2eca8afc5a722bd478e28f91e2a0a31404828414b8a36052a976c51f25d92bde28d8af6a63f148c98f525b8d92444a929d25324b54d2e35f91d4a69317ac2c74b4b82de2d2a178c08705e12f1628d8bc49853145c61452b58d4a4ad29a3cf55003140f600a903c87fb09d416940f782aa03da1fdc3fd0d760fea9a2c15301f90f061d183c0a68700ac3b553418cce1d8a99fc24d048e020299ec5050e993d8e01b8f6301a54cee0148044a6731f242c7533784823c4a99ac03706ed4cce1368280a66305cc286855ea1b7436c31d532f80f601f430e532ba3d21272989c0e3055d484e2589212a60f0a643315303813201a297ec57b06be165a927c503249d4b9e80186e880b3066c02c51a38a16468a972c61703c127ce4f98a66a5b70f5400c52d9891a2e0a96bc017020e4af2901c6832405428e0cf90a2a5ab3ba423952d3a38a0532965c2671f9907b60e681ec8ea31bfc3a886cea5770db420152b786be47ae2238476a32b19fc8f5511fa1122b9c2878abea11b05bc16a41418d4612c48354059828201642fe908ca23349d47b190ab866a3c42846d08d0af60cd42cb508d9e2203140a6414b818a04240a547618ec21c525e2c109178941ae225911e9ff31af4855814894e701fc5394fe9805a011a741c27f1d2105060a086b906fd396e0b280e88283149c29286b90282067c72d89af24e9396e2fe8b630c7538ee03d8fe89a330b6c4ad4c2193ee3fe25b1d13d16c529ce03c8254828301642fe86c702821484539414180b2050436385fd0a4a29ca3a8cfd50ea2079c37a4b1180462c42539ca730d79050636380590bfa050435e86c714e52f5e0c181de94e705240a69063223126ce2fe88778d8e191242fc269050105060cd8f770b4a149c28d84ff0d6a1b1c02c885f06560cbc1258877017a09f406289b30282065c0cf85fd14e62f5c2cb4a738bfa0ce47e2819f09b20d1c1bb88010cd629cc74849b380b21694363851b10be0cac197824b0a4e065c7b684d90c463eb4187807d029e05bc1ea8dcf1c3234647418e3b1d1e3a1c04a8211081a15641ef86dc90ef05147c6906a90bf149c27f82b510ca215442388dd113a19c416e8665211904760b3811c895b0cdc00b414195ea21dc59740fd8146036202cc5fd00b21b1c0a080fd095a2fe48898f1909aa150429f8f75264a0cb48ca82b5045e0c3a07ec5fd0a4a033c35e865908ee) (ReplayFast.packedGroup 6 0x515c88390770f6a106c67a8599220a33ca06dcced002614dc1ca85990726441ca2b86d119e2121c67794511882518c06d83ad19c61c647a380df1fa61bb466f803f000606aa368d457002614dc1c9847b0586336488380a102c2102481c45378a6e31043688cdf01be1046a318ce286870b0c008840b081233d46788afd04e650cc1a180ba81bf004406f821f08211b46a2985378a6e1c6c3c9839d076a0edc66e8ced19d233bc2ad946109da338c06f945f287d14de1618cd928b214da06dc2c319b2028423d80da8a6f0b0c66c80a101ad037e1618cd9220e02840098537043e088410e8cdf19ce33840af80df0e86408229bc2c319b2441c05082f30102020c66e815320191046a258cf50b4e06ca06fd00f2096037c42e864285870b0c2088ce3043e337c0e5945288235194161807716cd0b0e29b874305863384209841b19d6177467a42c38586339c2088ce5052e50c2208c4130162336c88384050da21c8c050801119d6078415f815d083233c2161c0b119b602cc050801105d210443d287230a6e107420b82c319e114de8c28cdf19e60bcc0de81bf19c61d5c62042c399d6057416185369eb30f641e9851909ed1e9620887430162336c0ad80b50166441c5b586d10f4a33c4676840719d612645c793948f4b1024676441188221d0ea2b8cec8a6f50ec670441199ea02c466d815b220e1d0c20886d10f4a3d6423d80b119b6056c24c848f19e214dc6774f598162336c883815b230a337c20890771fa63d642cd8cf29eb30ba48c28cdf016602c400882f328763384321828301d9104605980b10822103c6788ceb1eb24e523a1c2f30e8619fc34080ec8e8733d40588cdb02b60ba48c28cdf016a02cc005801116d6198c2bc943b19c205fc16187432176078c0d04743a20e02843a1902b0e46434c07f840f09b63d54675543b85aa07828c2d43b230946ae2d085a90cc5461600881b0a20f46ac1038011036246ac8838cf504364612883c41b2356081c88351ab99be08446708207002207841088ce10416338c10b8ce70026002c95982cf2355516e0df945aa8cb3104a31c1c119e518460ab8610a8b3054c66e53bf82be515ca3294590dce411480080dd08f6518c9df8cf4a8b3515ca2c803ea8cb057ca2b800101ae403c82b85a719ea518e205821b204113b61ce855b09da33c4204943d19e513b619e839d0ab6127ca2b8b6b19e60eec317943d086e102c1ed8cf522563c6c276802b28c6513c8458b8ea8c72dac24b934304da198aa30d45719d6356c203842ea8bf106c17982230ead5176046803ea8b7415c66f545199e6514419e833519d233b41fd8d5b074221eaa28c41919ba47a41c98487093233bc66c945119be169c67a8cf328b633b478fc40b1e3d516e1798207041e516a78fc15328ae156c31383ab1e3d516e3ab8ce2a8a333cca23c1bd288d0bce1799450a8b30ebc67942f385e650dea1b8cdea8af025466e5455830607cc0ed5453988250de0df8cf28dcb0b6c372418f831e07828c2d43719cd2e461db918500890bce1798cf300f633947d5829b19b22e4466e545185e63102885c6231e39435628e847697232e4486a8cf4972331045c881c119c52e46620808d1722336c0b48cf1082251440a7807b16d633940c08fab20ae0a7414985a10cc602e47e88ce91f82442a5c8c18128a2512c053814f00f62e42a28c2150436083c6708ce719c64204182903ea89f106c1cd544d82d603ba29bc53719d9184e676821f19c608b467a8207012e102c31586129fbb06ac7ee913491f318ac47c521f8166487a308c4090c21512e2058ceca89302746718cf3037a337c7d18ce4a88f1c24671544582aa08343be4fd190023f42a21c16d01d1510603b80790c3d50fe2058cf4a87b025c3178434a8770a6c672514b843a452aa1cc415068550de14a8ce4a86b0ed4024543389e23d52a18ccdd02a22e7c66d510d8bfe4432a17c81d104612bc415542d9f1a50ae01a80d2a85327ac52e82eb1459509e24684850cc5406e42a901b10f13bbe77789eaa84b292c52c84af14cd21162de89a087db0fb45be483990722112a11c6830939406629383f89aaf40646ab4d5ba846356c1f08ceca8470f8c1ee8ceaa77f106c8af85a7002a0e6a9c1c0a320190df601c837ca0bf021482f50fd87ba4e0a7f3c1591e8e1c8c3978fe69f5302441d684351a23183c01f4d05a13610c2624c2d902ce0b4a623cd111a0a31240de8c469a0b06fc0e08d049a2334449df8c529b732b4c7d44d49a71a316a638c16909d2046262dcdb918e231ea62ccc5b18b2317c0dd8d489a8b02dc08a4c599a8a06f462c4f0983660aca485c9d114360bac5254739947a013c4854135826a43f207cc0a70dee1bcc37c900f00e61cbc39c8f0901f150863848644a83f110c938541d8cca3c4aa0dc4290ac13de621d84a508b93b9e7778f791dcd3bae2fe8d378d8a3baa67dccfb1a6d50662638c04a82f0d9c61790aca82b0d9c8e354138a3a131c6055129898e46ca271c3c30bda44a427154118bfe18ea6a2c1bf03823512a07c2bb21e5503635185150d79491e3038f0e8e8f07b40e692470e8d404e2fa901299fb049c67e4c91a31e18ea63ecc7d0bba3242a05c12302ed5026236837aa80f112c27e4c35899630d2a02cc2707fd500e3018596a803180461252778bda)))) (q (q (ReplayFast.packedGroup 6 0x1a9420e8bf927751e8628d8521237d1e2632f827304e21e1e87f91588edf1b0c3b74785a846038c81147818f02238416d88de8f030b8416e88f48237045408d816909e91d6e66083df197d1c9e5c183928c93032c06291968c83100c28c83d907f518e636491228bc70bac51b45e194423f2447b45df815e4812162c5e30eb60b122e3c5df24020b4a2ddc26708ff4b2c98e413985be1c9c09c43eb8156045a1f3cd0307c2379a099c02f00cd04ae09588dd026612fc45d41338a462274095813311ba132c44541338a2e147427f813307cd0fa65c1839687cf127c23d88c11ee6235c21f8e3f0f4211fa099c47b08d2145c28e86bb119610943f688c11ee6234c1a58bd0825704ac291889d0a2e0f0c460412b8a3a148c416812b113a17b427f849f02662a1c25e8b010cde4b2428e82e5132e066c9858b24826720b4095888b0a2e20b428e8523113a199423584ff0d721aec24f84bd0a8e3dcc46088bb087e41447728f0d025e4e3421482e51aba236c423824f0c7104ae291812b026617ac952819b158904ce28e8523157e11a423584ff093e04cc56285750b8e49f424f8671138e43141719373147d04ce2918517156e199427f86bb02660f9c3b28bd30f621924338866f24e6139c4e38aaf0af203d493d8a0c87cf148c172819b12f504ce2dd85970af22b1a095c51708d211ac24f813302562302099c5ed0a3a13fc35c86bb0266109c59683e7164a15d42e3834b1a7e1f1c3e787b90f1217841f5860b009e19044cb824f23de29621f3c51d0266109c59685ed24ea2ca42dd87810cda13fc1728bd2826717b428e84ff02660f9c1f4834b009e2c943c0c19b132d04ce33287850f0e1fcc3af82e314b24dcc980412b89fe127c21285d30bda19943c083e9025619243448bd30ff204cc8f8412b8bda04ac7fa8123255104ae099812b0ac21eec77b47818bda19943c287810f0e1fcc3d487c10ebe1a242b081250c923bda2dbc45308a23c422d8d08b255a198a1e0c3c10b6e16c42e385bb166116c62db8b370b0a16dc2d851078be2476a882c4af17a542ee300910ca12f00ac023507785be4b2281dc4290c613be62ff86c51df140ce3638601049e19122c3c34f0b0d40361b7917e9ffb1ae42014fef84ce15e494b48a7a7d6229a7e9c6b706512c2e2968b0a9f7b2c942f88b2c9e3f33d446488ab094222e267accf52612228a67ac4af1bc133ce4468893095e226a678c07b03652f4628285ed07862f4471f4cef890e10645ca4ced88864f62675c361278533a61b384750cba4562673c6510ca62fba672c70f0181338e29292c699c307347224cdf88760d3c287845a99bb0d8426b4cdb8396191266cc5c9164932760628146974f2e9c620c19916ef064c00b4b71802e3ba41ad93c696d7181c0e14b678d722c9e35b83f88d5f19a43574afd8c0e3272520c65f0ca20aaa3a3c5f50c1a15dc3a3485d813600c4034902d0a4e425c5f182588f6b02ac9b347a580522dda3a1c6b902991c6604a8b708a6f087c840937304a910461fd86071eaa146420143c1a06640ec8d38a96868700cc25641b583e6095a06dc1b5188250dc06d834319be06d46208ced07821042276c1811fa10f060da83c11881036e84080da868706d4a2940db836a027c06d42f3895212bc520429d89d2045a146c2791fa1036e0da8c4119e607046718cf3036a310406d82f316d606fc1468cdf19ca3ff48408181053a0a4c7e88ce9075233a4209838707f6356c536418d831a06ca146c1b528b631020dac4ed19e606d467a945f19c60a3403b87e5068513b60da8cf528be338c67985a706850a360da8cf528be338c20d8cf305e602041168342836b33cc06d81b50b32166c66f905919c200ac0c08017067a0a320dac1b509da338c29b81b519e633b43138cdd083233c42ac8719164e15a41db94471f7a337a38cc60b036a33b466e841919e2156459486d1a3ce184e36293f88a6f0e1c38444ed836a01e403f8cf3037a337c3f283870a9506d667980db16d6072c67181bd19be33940158181002e0cfc1a082792356198c0da868303150f06672828305360a5466c93bf19cd0b0e2788550851b177467541ab86221ff206fc0b7017246aa06dc2c319b2036c0d58cdf19ca0a2467380df18820a0c179828d078245e467143c181be06ec620428d844206ec67141ab81be310406d82830022424420840df81be166406d8283058633640088cdd02a60a340d58ce6851b0a3406f82f3070e51246798081044208ac6718343837a337a146c00b008d06ae1448cdf0c2606c206fcced05863364a2c801301be0e6c161828d1882515c23d8cd9220e02840d58fef19d60d0ca1b428d8026037c1cd828d19e2121c6778395073a11ec1618cd9220e02841da8cdd19e633a40a9855b1e3e036467a871b28be1e4c67184ed28c10a36a2b801301be0e6c23d82c319b2441c0508161081241c20d5c01301be0e6c23d82c319b2441c050907081bf0b0c66c91070142101420c8cf119da0584a2b907119da515c1618cd9080a10646788161220e1df4373801308f611f41cb8cef07660edc67483c11881036e1618cd9220e028400980db080a1064209841b19e233ac6768cf502c2515c14690390f2611ec23e8cef01be0e5c1ce83b319d233cc31390fc81bf036c20c8cf105863364202816119da) (q (ReplayFast.packedGroup 6 0x18fa6ccc02b008201e403a8d7303024e7c15b93730d02073c0e582791f460edc6cc4def825611da6ccd15f0b420e0c52982a30b6205142a88ee90ad23c7c7678def0c524c326bfd203242535ce1408267273d2c2608f91d888a71adc2b742a38d46198c14dc45308a2005a149c293273e0a8c14d802b008201dc3f2828107123662149d39f0056010403b87e505260adc1db8f2c85272e847d1802b008201dc3f2807903020a4c529c383255a15261c180df002d0a4e015804100ee1f942d3802b008201dc3f2939f17420a4c13f81cf028a0ad47d1868100f201d40e58181076e15223e9c65d1be9152631f85a107060e2400b85b1286e3ba452985491ae61f4c5848f73048235fa6b9d38d1ae52e86015804100ee1f942d3939f0056010403b87e50d02072c0c085a1070612c41568ba127ba0a0247cc20f11f14e76010935a9bd724944a1893d078637aa7e5c02b1f95424e01093eaa0d710742a84fcba73a06ca6ccc0a9210a03a26b8d09304090a6e14d939e9adf119c79a4b2b87ea4332584cad116562c242508af09adb054c06b415b82b605640a9815f1b31056e6b6815102b635c26b6cd6f1ad93c1e835856a957b3c1c7e582aa9283129445449239282248c2868abca11f19948475447882e0f4aa1fc113286f114c05d42cd82ce0b346a24eaf8a5a29f2720cebf1c8217747575431a3d23cc26bac15702c235d2a11d4231be6155457f53dd80524f72a11c55715fd506e289850f1229502e225849c87830f0474854098a262232768c44508a6034a47cc40b11f118a676886291cbd4fe618392b318554c1e258930696eb01ec03a816b16ea38ea9f5c0a5024e202a7e1cfc30289451642f8f8d060d3f0e8a28fc2a7ab1b1428f864507fe026c8c44f9f82d210547cf801320d146261ff918907f14d4e2f585ef13351d5620b9138858f0b1c3aa93529e87199c7a153cd897e33b29e1c4290c694efe33685bd0d154e662e48944a6d7038c05d52f5832a4bd2486c5cf12194d6e1ef935aa6cf110c76f535b880e0132912c50d244937d605d91969283142c2898940858f0bac1634dc9925e14345734dc59b9237143148df49b9318bc3138dc8a66f2bcc2848b2ca64b17ac461531d8bd217ac467531b842e084c700530d918e21d40b98828831f195432d8661031d4c2e059944ca613046c27d49d78ce2275a980c52316bd46fe0a891be82571494095529f82a24a7a97fc15301b94b1e33e939883db17bc0f6453b8a2a14ea2edc40b0bb527fe00889fe89cb161427241e58b0a07923cec4c70f3937960dd8de4a023147480852a98c0e3dfa7c3c1f91f0d4a5e291930c8ea33ffc3a84c358a4630d25c0c5ff17014a2e04793d4a4fb02149d64c11897a3042917c5ff245d478e36091e284a3145c128527988864f327e1c1651f8549ce20d86a31eaa4eec00c52578d4610747aa80190086088c38e816f0ead14c61338530a2671a0c89951f38cd247ca916c273245948fe2fd92fea19317ac864520d8cf216aa07bc09301ed27fe00589fea40b17dc91f51f1a63622fa835c51524ad3a9e28c8ea690ff1a8c83544a390fe128a836c51f20d92f862858be084e309c494551eb866a47aa3b4c76901f9477e38a83fea3b71554737476b806a1daa8dfc08728151c460ac871090bb07f442e445f881a0f742ac83c908be1faa593c51f164e15ba5c2c1e71709469e019833707e20de214ec169015604fc14e432386461af28c2c4f11e7908a61148bc8a2f303340639196a21b180c1b183f8845708ac0db4f67887219748ef845a862f0c5c7b350b58a16506a83fc67b097e1a625e6d1170ca62f323cfc60306da4bf48ac865d0afa4f1c5ed920c8abb19d49ad44818d8e094c1bf4441a0fe459a116c22d1f550f1e21d866f095e142434692790fe21fbc3fc87970f3e1f0c7bc914f090211042ae802502a602fc04a870f078d414647783baa077132c616502f8d8e3112811c5f320752fa63348be8a02313242394ff58d9211827e4d0110d153c3630391229dfb0b942fa874c9def0b8c99b4ee58d8a147c2b54e3f868e49d26f1c6a3088a49944d44d5d968218345a14d3f85ca013c2898efd03e132fe2c081e097a30d8c8ac4b379bc640bc4514b31806e502255fc4bb0a7215a255bd0b51ce128fe2bc92708b3b16e42ce4a37855a0abc115818c91eb088412c80751e6d06e611581b891bf06245e782d904561ef60b3830c8f6313247a74765848239422afc7b10f561d943de812f0abd1ff613392968ef7008c1a8877b00a51f3e52085aa8f43128466f463795362a1c2548a7c89273dd49b5429196ae08bc0b787a10292124c0a680ab20c61074148830f02160b342a891bf0d921ea431c867f0c6e198c241856e8b83170c2e08a9a85232d5c3d08149092605340559063083a0be42778291172a1b243d486bd0d0218dc3e0c2670cc50a460b787a10292124c0a680ab05f204745ab9063083a15b411786c7264a1af414886210c6e41aa3d4c41d2401124e20e920116ae1ff420e816f045e1e840a4830b02161544341814d020e1a9413787a90c6e124c3314637a32e15b40148637013d124e3d0822f02de05243fe830b0d4a042c083814d083a1544137930f0d06124c3e080cb002d1f060d687bb84fe0aba3dcc15302ed1ea6117816f0f420524185810b237e) (ReplayFast.packedGroup 6 0xabaa4dc6c71eea18f4040455f8bfe157c9ea4ea180ea3a82a4ccb570c7d525e0d6948ca92b198c35a8472a92737bc23a54918d461114331548f998e1d42a45c36929160eeaa46cee9255d00a61b483bb005211e2a45c02908e95226171927688ab0e0c22a91aaa90f17b45624afb8b922bb2567cafb0b922b3c56f4227844e32fa57dc5c915f5521618183050101520e15582af06062dbaa40c99128ff17244ce503d801e40f2870c267052e4384074547d8b92234aa3dc65d0afe51e6a2c8472a8ef006414a82f6a8b30344a2c5475866a4a62a39c54f02d213eaa38c5250cba45e42394a9784de2a5c16a546f85c61e0250fc5030a12287aa36c5c9158951ae3629410a8d311cc9e5911d05ee4aba9e5d3cb08e5519e3b58476a8cb22eca31c4a51159518645d84a9119547de13782f923ee48aaa2fc2b5270129c62e48a70a8b7231c25488b6a4e749cc2d545fb8bf634faa2cc0c9002d515e28a856ea8a7129445254518a22140c49d47cf8d02088411187cea8370424a1b536f8a1614245505271853616ea6d6c0a9055d29c62e78b38888305cc2204a6985c634e24dcc5df24e111362269320922f02ac0694915922e29c448a49139226506c53445c1951e2a642e089b926de1fda5fac10b04d236b45fa816f18554d9e0cc8016a23712ec9b34a71922e14345384a018d8a27d628f856e937f033c97c91b28b832a3c2e08a9893731a2c33889be8bc728044dc8a010bc627d2500ca0105d626fa273c1cd09cd33fe23582808ebb199c67f41e5a2360792273c3c3087e03d43ae84e6a89b00e4774444189521102544c5bd1511512e22193209cf311dc68bc449088e310268ad3a51fa1344e292814c98a3345c627cc4f07be0f746894c4f9cf20f8c68a475b8eb631441ee83e3189d345e68b8e8107c239eaa24c4771a02110c26b511b893e033c68091b30072446aa0cc1ad25354fae0e686e4a7bb294c74853c19cb6051a9dac2791aa14e7e5cf8146a5f3033c33092f89a3b3f1c08b406b813601aa39fcf2b04761f4439f8d1c83cb46340f24f0d869e21ea54bce5b05592a1615e885e888314b422047bf952e29ac0f787bf1509139678684e4922714442878912922f14442848916a70b0a5c9c2539d881210ba971c5ff1efd45ae13387268f7f10a475847958ce24b222afc065001e3cf2094c52d025245843df8795024a45aa094c1290abe4b8a3a7c74f22b94dbe2f8936ea72f19c4847474f8e9e1f428ffc08702a63f6a09dc04f02752a36336908e94eb19fc26b41ef94ea07bc54651d382e622025fac19917e9161e2c391ff19bd1dc63b8856097eb474c5fa81d505354ce63018f26a43f0d6c7ca51c5859e046224dc49b0d020e6a8d4c0cb2389456e362863a95b706b456d5111815203a2626d21f01d11d6e3ad8c4c97d310ec5f4509b8c060c2284ac6b9065d424e364832e9a4f0f741f18d26a01717cc8054fcba6721fc278cc2e5211d32be36390c298eb31d4657855919553b7619086bc9d5b17fc5f14e658a26423a6fdc5b322b5306628b8c189bdb1dcc5724deb98b604b46234db7814e37aa2dac5b51b6d37ae26d80fa9bd314e48884de7819e34026dbc66d0bd218347e44daf82ae05da6d6c269262d36a606790dd278d366633c869c8c6317a430686309ae71474a0c4d71975202c47db8165224d359e33182d127692cce2868bd29527359c59985cb1525359e2df85b31519354601c8b9a831f089c0c74d2da066294a692c363280530c61b384cb0d321adc35c8c309a3b16cc76e4d018a4a11e2602c6510ca6132c5f7498980f201a24c0cc0308ce1daa3edc7db131212944c04ba18c4e18bc7324b899bce36b40908d58964f37cc6948bb11ac12a2e28a851d08a91d3e3a781ec94a7294c2e491a90ba62a2a529ca5327822a5a529c5c52351275e6918de71762363a4d1cdfd0ab63b4a06ac0d5212d1d962e7876481f308ec53240d581f209fc06a4293948615a206ac29301aa2e82277c6611afd03e60c08fcb01f24dcc9cf40f99ae6060413c8fa3005603e4352854905a90f9e1f38dec81f303e49cf4225847609044d1415b8cce19a457540f9805635cc7d18181008201e40e782b701f20e241db85a10706294c11292ad002e4abc0a284491e3e33ec4a640f981f200ac277815b05d916a633789d682b7181c0e581cf1ae103e61db80f880ab101c1ef842f2136015207cc5a9005613bc17683b51b3200ac0c08d7304f23e8c1c38383255a46ac14d8f1b14a6457c0f1859905262e2406a815b17562c9c67a80f91b5234748498d5081f333d467d8d01180a37ec6b38d2d1b6e03e41784c058c4e3012680ccf519f636bc7568de91a4a03e45cc4cf5811602546804c0584364252593cd2b1db23aa46b28ec70116086c9ce4a53870e294a2d4cd73030209e40158fa3070e0e0c95691ab1dd2127c1c4822519e913be3438d991ae60ed413c87ed23f6066c35986bb260605341db8479044a0e241c191ab243216dc78f854708aa02e467d8dea844b35cc0c083b504f23e8c01585691e32457c8d584ef0b521aec35c85210a3e1fb431d8bab05da4e5c11245a9876a16842d481811ae609e47d1802b180a15bc0a393970d6e1fb4176822517560a8c7aa8b26844b0814112943aa427131c901c51d08f137d677484769b33072c1c48d990b4e))) (q (ReplayFast.packedGroup 6 0x425c94d84b106da06b4a48838d0f3d116e28e947d0d06505422184bb24f21b8c9ec8edf0af20d7c0a092af25220064a34829524e511563c48a4504ce0c2c3c4947d0d0e066c22d85e70d661adc35d86031f8a159c1c48985035a067c2db838308aa152479a8c9d0fbe4dcc3c085cf17822bcc3f3905b2591159e2bc87fd09aa378420c856688b7173ca3e87891ac6067c0cb83890af2165c34091fb04ce0a8c1a38af30f122f043d687e717da45f422d850f1569358e3c485cf0ba62a6229dc4c1173a14ec1e949858af21a042d5838713091f9e25287e6933f16f44cf4c11897a30447d080c929692b4630292f4952301ec03a82589483194432f86570cba28dc05480e900f605ac520430b86161e24522c5cf121b16f459f48858bde267a371c5d30d0e22142de8a90861751f43c4830b0dc64d3c359857906ce0e243408387070624342d589850cc209cc762490d861651f437183830af24d3c35981ad033e52323f3c5cf116d1b8e18587e7076a1a1ca3e878906160e24269890d0fce0dac1ac84b10af21a0438283870dc616ac4c2c681265e4eec62693e68dc751f40cd868128fa15e418587e706d60d6425881ad05461e241c4868709a647ec54e890d0e0a4abc00b8c0308720d1c4bb93730b9e2f04964868d0dc62612486c5cf15a11f9ea3e878906160e242bc86810d0e134c1dd802b008203542b685aa871b0f5ca3b430ba8fa066ca3e8687213a135c91a82670616425c0cb819f0e0a3ba47e2430b84ce427491a868709ae51f42bc8681212e065c0cf870505463f142a3830b10023f446b780b91ee636cc6fb8d6319a23b341d787e686174274340947d0af21a1c0cf8267032e0a8c2a3923509ae425c3828fc50f12165ca0186bb1bc201fc03c807d17920964034838d056a09fc0a68a451de22d6c7b98cfb061635e4486438d9f1a0e3479a509da8fa15e43c4868704ce21fc84e927b283e1acc35a8597212e531c97e836d29760f5c12b801924fe1d4284ec57909b23ddc84b94b29d8b165c35986bb28cd3786340916a8f3f15e41b9948c8f1351f40cd947d0bfa1e7c36290d122b60efc6f082550f1244f25d9c5bd12911e26a3e85fd0f3e2ecc1df86c521a2378412a87890fda1a042bc836b032e0a8c1c48a43076615a26f0d47d0bfa2ecc9c88197215e42746f08ec4878b0f143cd509da6e617f49c88197215e02a42408681070e526c180909c976751f40cd879f0d8a51f42fe90d10c8a2ecc97e851d298e12c4a5d82550ad615bc25d8a430d4611147e291188a7b14f42b554c780160dcca6154c5a8b211daa61d2fd0b2e197432b865128cd2ece5d994bf833651f25d9c68728fa01643cf8bb3223249d419a9275007215e434086c50bfa4a6ca5f84b1035a51ac8ea93d505461854816934ca89f523c00c4bb38d0e51f402c879f22320e3c2fe86c50c8a40b493a80390af20e44a5f814117664f528bdc0c7278d44560ed821d22291e7e3cf85bd11ad42be87f8bd90b2d3b163638013149937863c4868322f634fe1c08f1095cf16f45944a4da89e18ea520c57d03662902495c665095e12944958d3f15551e7e343947d215e1e7c3c485fd0fda4d443408579070e0dac0cb82a322720e242698f1f0a8e3dcc460889d07863b12522c5790d021c147e28c03017225c667d882c8c2f1ac4663837e835f1a0430b81af0b5525b66f08ae685e70bcc52684a5148924ce4b884af12d924ae499892aa9833d542438bc48f3f2f442be857b0ca219741b191fb0f1217f4788819f033645ec93681cf24ba0eec3cf901923523d54a608109017549b61fd864114e649b292ec065205a49728bdc2b526e602a48bd54c1891e134a413c82702e62312a5fcb5322b152f60b3880ea9774dcca5cc0c91e2152de0ed821d0c8942be8579118985f0db461793d8a96b3c442bd87fca9671c143fe54af8c8249241fd54318afa5162928c52d165145ee1578fa70559457e2bd9430a233174c92850af8d0e51f42fe868124ea15e401c90af09ae48d488c92fd253606b406a870529194466a3e9275296242bc343947d24ea00e42bc868100b20db41ae84cf14de4a6c25881ad01aa0a8c00b87050a8e300c7e280b91ee637dc6b18db30242174c40c50af8d0e51f48579275007215e42fe8391223252b497e844324f605041e892af0d624f3c4fb8645008a331c31d81ad22bd44661c890af24ea0db426c8f771fde1a949e7870513ee152a857d275007215e434085fd22f6446497e929b035a52348578392a23352bc88c54b1807226baa57d275007215e4340836d06ba133c537929b035a035400b870518064dca8bdc6c724ea00e42bc85fd072245eca5692fd08864abc9e783011eea1912a56c38f06ed45ee93a836d09b23ddc8bd90970e0945ee93a803906ba12c42bc86810d8e17f47e28f9d09da1254157917b27cd514ea2988b2a9570b8417188e6a953209444a804f1081529e3528ef8a42f1b14a3585ff242e4f52a52c95d05ba27e2551c5090a162a8a4fdc95f05ba27eaa37d02523d14d761ab8f8092a317dc9ae47818f0251bc16f82e512a1528e00a800f034128be4d082dd145d2cd62e48b34a943467420a949c95bf143c56f4b358b7a2cd2082c51b020a4422a4fc5bd114d2a262e485d315114276133909ca93b111428b9309a61202ac27d50e1a1c2) (q (ReplayFast.packedGroup 6 0x45ec5ec49c38d8a456c1df90db083a496c5b149918cbe09ac136878692db0f0c08785d306161a1c2938bd10cae15ec65789fc908b4dbc56f8ab8821f174c08783c30bfa505c080921703da1b148ad90db083a2ecc2b4849f1089043e08785d30786264424f85d3021e04044de926912d92706a558ecd121126f65aa9395263d26462fe935925fa50c46744921938a11da087c921021d1e264a48d3915dd043e08781010ba62cd45d98ae70a1a1e244b6410f9242043a48dc9e1095e2732087c101021e246c4b64975822642e24b6cbb3108b25b4172884492db4a941858e0c926709dca1f492f8bda25d23c4c789125700c492e49218202527a249c2e512b50f0e0808b34821f1b1c2e985ff23aa18ec86d8417166a0d8c81683fa8203174c0808d730616174c08781010a4a1a1c0e183c3093e49b4067892108e6124c97c49219a0206446894617819e36a430ac2810abf0da41ab908a87870c2c080810f0a4a174c06793190b524d441e192290386157c96485c924cd0f0e08781010ba60d8498f8f5506b3033c60c4101821e174c18583c30bfa47ec1c3927506b20f4c08083bf0396420430b8bf882030f0c2e9927506b2043c8fd8101153a27fc78844e7958a143c57643c38c2a040408785d307862bec287946c87870f0c27347958f2a270c28789c88f2b142c28489c08d5729642848a4a8c2b040466c850915f5040608781010a421b14185947d0bfa0dfc8ad91132102495c35e44e78d8a17fca358a0123aa3c3c30a84c11c761a8c2a891128787496c36285ff28d6475478785a724ad0dae8d4908b05010406080836b021e070c18584e712660f0c55d82f30fb60b8411d941d25822f0a31ec9911a322592273c10106d6043c0e185d306161a1c273927506b227f2273d229141619c42af92c882030dac08781c30ba60c2c24984e70bfa0e1c93a949b06b206440cb8f1123520402273c10f0386139c2afd47f05ba28b2273c36b2452174c5058acf0f29124e03b807500f20c3c24943c3947a33621b5c36b0ba647ec08781c32902043c0e1836b0ba647ec5058cd915f612bc5f6436b8bfe043c2e9830b0d8e50448ea86151e1e0dac83e838325590dae0e582f683db07b4497850f124907b62889408821f043c27f85d303da4d441b585ff06c24c7c20183bd20ca0e0c7aa871d088a3064068908b00ca2e3c91c41ed83da043c27f85d306160f0c2fe91fb070e49d448d86c5077e434471d830d279e430a1e1c10f2732144457d41ed8ba6043c0f6935120d20dae6b985c924d507b6363810f09fe174c185868703da17241b585fd070e49d486189b319b64f3c83e82f686d70dac7a8851312590dae288850f124107b636385ff282247547bf861504a6157c929410f8ba60c2c343947d0bfa49d41b58359032e42bc845810f03da0f0c3c043c585c64b0a0f6c5d328fa47ec952830b021e2aec2d4838726a217f41e286c5077e38ec0f692c8878b16a434389bd259220e44b6823b12550f0e3ef80ab150907b624f856928ae1542087c5d328fa0e1c93a85fd032e0d1c9a8830b0902526c93c8389021e07b457c82e505ba24020f6c6ab0b521a343f891bb0f2e453c49790771435043ea3e85d326a247ec93a834706d60d641c383d30bfa1204a4d830b032e1b1c31e83890c7649e484590af0d0e1994970827f0082043c5f183bf0c2e08c40f6849f0f9615a42958b8f08724a94a318f0b07862aba0f6c30b09ce23b44978901126e07b41e2914e89cf2774423889d1176219427388c097c7134c78f85290e0a2f8a087c5b7021e487427e52e1832e17f42e98481211642bc140804105ee2e4a4eec9b7138e27444ee80f525c14b0e17088ec905f20bc42652c185d6242c2578a2a97db19c496485eb17d92f0e48584af13c926f634389bd0ce2509496447bd97861ef43ef527f806a005a93dd27b050128b62e48a2ca4f301ec0ed9278a4f73f1ca15455f8bfe4f549a6855f1dc949e617e8bce959f0e2456750698d8e17fc8ea941116ba148c1b0931f04a618548348403001e0192505c30b141549ce51d8513121149b698f8c2d1ea928f62578afa941717244f549c58192530a4bac9c512ea28f45ce8a0aa2fb149406792b7258211ca2e9c5d3111545aea4e8c1a92d71fc4543891927f625aa88cc60716b94276521856aa0b707f431f4f35815630aa773c75106593b36172895c93fb0af4851496192c20b6c170895892c3258416e89fc9d8b180c7bf4de1a65e0c3a6b7c5ef202925a62f485ef12d12aee0cb9275007215e433f8abb072235bc18393cf0cc6113c7e84d6f8d4a49d401c85790cfe35ba6d9c5110a12250a273c26309cd35e603d82fd178518f6840863d036135be40091ec9ac71b148ea4c9d85b60b844aa4bed94ba26745168b9d839a3b9a571c6c509b12b868cb85aa95770e3c8454ab58152510a552c4751bea147426b4aa386ba500a52fcc0301a526162de87ac910b00c401a814c8fcf0cd494d47ad8bd222123cfc5cf0b7a297a3c4c5fd17a20d8c2bd926c8dc715ec2238f648acf18145df445ba4322e7222acaa31576143c570445388a62b8c2858aa488a71424977438da7d222a2185c78928fa0c2c22a851d071a1b8ca0b84c708a50e36a3e87890616115422d851d071a1acc13392c31f890e36a3e85790d024d3c97e94c70b2e) (ReplayFast.packedGroup 6 0x13c4344237821e1a1c15e813b033619c423082370786139e4b288330bde21c21e1c461120e238448189910bde2bbc3c082810fbe0c660cf8916846f4d444de819f238601b487a8d1b0e72257a09dc10f0d0e016408785fd0d0e0af4230813b182e2fe209dc687057a043c11b86170bfa066c1f9867108c23a442698389238643d409d42379546428a09dc95708aa24ba087c6710d0e0af4230897d0d121fc43ac810f063208dc09d886114b904ee23086710d121fec3b987f10e4a09a442f94a70fbe00d405e80f1233e2f3c174813b15ca210209dc9c112122574939813b14750c6608784610ce21a1c4be86890fe21e5c15e8601046e1b14130831911fa0f0c27f851f290e4e5a1e1c6010d7a0c1ca148c0c8633217c55d80bd0a2a0c6211bc46112fa043c11b42618a3a34dc5c28ba7182508de34382bd10e63742087c4610ce21a1c4be86890fe21d6415e8bb3046e2f0c13084e7182e0f0c2308bf91df2179c9cb85bd173a043c287897289cf2f0c23086710d121fc43cb826910be0fcca5387df017a179c085896d202a260c8b0898e84c3118433886890fe21d640e18860846f25f423086871766098411b82bd060e50a473a44ad8376392a11bc687057a066442f8193018a08dc147cc55095a2bf211bc687057a217c05e82690ce21a243f88797051e08dc18ccaed22c22c5a147c85f017a22942738f791165098623086710d0e1a243fd87730fde1d4c3f887c9057a1494067898d1b524be442f8473228a09841a383b928522abc653828f03760c625e1c0cf1aa236a25d9c97d14b92e9e1dc82f6974314348624b859a6e196417b8477215a4472599c5070a0a2492438cb3310e12186420916910c12cd655c8d8693c317bc9fd491d93c22472298c6590a61272633089c88a7b145429e4a938af2457a3e7c21f0f9d170634385c0858f0b6c16344e58a4e1392544ca8915252c560428b84958b02545624adb8b022b6a581c16723892a8e2bd8aa282b719940ad418f8596063a150c2a126152bee1678f7095f31a948f643178d5a0c5a577c50922092b9e28c8ba695bf029c7f345318cba14c2567c09328891c660ab871889c714142714ac99faa3db2562c15727ad2b062f58873904a483c4394abb8d8a4a3a55cd389266603aa559c67125712abe16d934910c1215e42b82e305b6205242bc81705be215a4eac3c512cb2444172896484f7198413d89d4955b52741e9807d18725282528cf1f1d21291e1a6834b111929164a090ac90db12ac43649e3a0360c624e7c9e30a12273a51ec27f1be928b6351844b2641283e4a28507162d282e576850916492826922932093f729442808507128527e6283908e92771404286893a93ab4a5c4e4c26b28b240348454985941e1404508494186d20d5ca2c8ee922511e7e23090c48ba711c423c844728b11186a3e819b139229142e7830b0ba651f43cf89c90d0e2614230890d071225045234461930a173c4e48461038628c44cfc2dd134926162e789c91086272423087d585ca252a3cfd47d0336272423087d506161a1c15e947d0ba6173c85183830f3e0b844cf47d58b9e1f52314cba10c5125662908bad015605224aad0ed05a523ee4ac88fb05ca25524acc2dd05be239a47ec98511f60b8c4fc48e992b223f416e88e892b30b7c1728958930b0b6c16f8908926b4c9c4614921926a144c55644618b9e1182082c0750209172606484471e2111864e485d30616282c2e489fb0712275423045c98ce21186505892108c214944e485d3019e17248da899906c239e22e4c5d313922484230898514161494067931928b628b450492c92346140451e836118321722505c92108c2174c4dfc3672589261623089210ba60c2c343890d898e3fd44df44619392118450545c98b922c52230c9c90ba624348fd8461071a114c4c292c91392174c185838913a926e6442825f83fa097a230c30b13922c6c2e9890d23f615e44908687130a067c4ff8461057a0a040cb80c5215e1acc4dc894125922a16564850f15e5118649086c9150a127c2304a8592420c2c2e98a47121b27244864a478a42291c5df87ed076a496c8e78704948f065c0cf819b0a4247ec542814715420e245234aa181720cfc7884a85870646a2523c521175a051c034820100ee01d403c925b221e1544a198af7061d24865238a851392174c1b38197033e3ba4856892106162a7425e89d5093e2614964492189fe248c3018920953b0d9c23a8bef0af65162542c9c91052291c4c289c90ba622a4486851123e60e2445b49859392174c542819b13092a168fd8a4b833625da523c9c9141528f62e48ac0945b17245814a0b8b92233a504c5c9164527fe1c1908a9283250445b49fd8c0630ba4fdc30b13d216bc4f649e18a02247a4eac66f0ce227524eec8250a2622524e6c4bd181d272e5e78c490619044608889cb09f2198484649cb822213ea086c01300162b3495e81d3021a02024e4d4bf0201038613b844f01c2043405d495793f60b8416d8956925f24bc96449c59a6633dc67e8d96938717f41b18bd123aa40b42bd864092db2acc550850515b116f6509850f14110f0e64e94a4821f272c4c19169148d0406080810f078617f44e185d3021e0f0c4e2896d254a447c2fe83f302020c2ca4f8e0d0b7a28ba4e2c5fd0a4a4d641b394c70cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc363827f04fa00d4069915524f6134459b87050bfa2e4c31d4b0b92262a2456c888a95fb1c5494c85a3198e2e0a565cacb19152bbe01a8f410cc61dac2bd81a09597389c1d18e2a9407280c70983a31c2d25a60438ff0927f084410c8c9a922742f41bd42fd8d920bf4783421da1023eb41944137a12e2b2c0cb893f033604dc2c989130d0e128c26a8461043a25a4722421d8312076c10e8a3292d31c5476385dd066a4a6476c49418bba3b62489c93f0d0e13542518705056a250452741379596066c0cf893f0d0e128c23084d50e0a2bbc2d48969213625dc0368d2b15b2244c7488bd304fe359409b881892d324fc565819f15de16a40cd86870946118426a8ad912d12bbe49f868709aa128c382937304ce034c00980af1f8a0e5a572c013001e034a565c93f0d0e128c26a846115964e4401c8ad90b812b2e49f8687094613542308acb056a17044028ad999a63aec1d18ece959724fc34384a309aa11847484abf99f62b2c40c881d0692206a4b4c46112d12aee64b8c8b18ca2dec65c496b84d20a8a4b4c9690cca25ac3444ab380fe088c82e4aaf83e6492a2b6c1a104b200540c380790ada4172543c2670d020aac18082670d024382541cb83002d29a61178de094bb2a0c7578a869477007400d80da940731f464349fd811a05ea4fcc9f907460ebc69149f99a520ea469049e3999232642ee8cd6938724fc23588dc937b182494383fa931f09fc23b91eb0ca619741cb898d87264a6c03f8faa930710642b5497d9db6391c2ee8ec8921324244be83af074232a24beccb1074639fa45cc46d0b7b0d6c2de44a79192129c45c49739d1a3a042ee8e3892df18a476c8e630c563b3a3b7c07f0edd25b68d68a988edf01e486f446b85763cbc15d90f30ede1b0c15d896f0d4a09a442f82fd08ca11ac776896d03fe0cba4b6c7df12da0faa4b7c965125a0e62497c92f165925b638a8f9109e9259615d82670cfa0bfc18087e521c1257e32f857f0b02255ea2c8280927f24fc46e4941a6e650b43408c02927f0aec87990e50caa0a0401a80d300260e5a49cc60d11ad24be5858b1e925b01fc81b491f850200d479449118b420aba438c367033e4d3c35d827f10e124267458cab075239ea483c2bb1e5d23d619788f50655144e28585050a2624e2472c36d0a46180c95b8403006237d40ca806500f20f647b448b3895622ca471c8e30a26141447248e391c6141c4b744fba8a22b64283892c89871114261833709f5240e2838505123d238660d8cdd1831227e4e8851111e522469ca83f8899f133c70c4871832e37d2437c4290be6408c85a91cd0c6a4e2c10781571fe521b68968c8090d317bc86248618a2a4fd2420c517282920f65878507127d20ee71f914e906f142c501476586da30623abcf21025e42d213ac27503aa1ce616c8c4907d51c965518f108c2f484c0c989408b933a9c78845bd93920a02261c44517e24672130c36d2589043e42a84610ce21d5c130810f10f20f1442385ef211e22b4288882c821f09843ab8671021e118443c868b0ff61dcc2de85c9115a211c17085ef272e140c261901b15c9130e26188c08b9319c4230868b0fe21d643438839038645a442d45bd8b7a09863ab8671021e127c23086650e72098442083c50d161fc43f985c919da4a949cb8765157e49a22e4c67108c21a2c3f883c5093e19942e4861724ee27f439245c988c20f1424f8fa106ce20dc2f7939709fe11c42e48c0a906f127c614867108c21a2c3f883c50cca204441d883d24ee12a42838837107e4e5c77c92a29083098439c87570ce2043c2308833102e25942f7849f108233b473288689083127c436886706ce30a44fc886e84c3098439c4827a2ba234a3b2c76524ee141c448476590424cf440d475783361ce698888d28e4b223c255887a8c2f207c25588188b7b519408745618bd6227a087c10f10a9139e2f79304878715d42f587e0846f15e4a0f410f846e043c34382bd078621e40cd82570ec90f0e08788da84c31a1c15e82559b520d7c851423788c22acc469413b83260daa087c4610ce21a243fd87730d0e0af4087813b0336095411b826105c60f0c423823b13c50f0e2fe86a51a6e0c62130c4610ce21a243f887590d8a0f0c17085ef22d24e5c27f826112010f0e0cd88ec84c31a94861423784aa08dc34382bd021e066c23086710d121fc413083c309b2185c6e743c38ce21a243f8866505c649dc3fc87c30d0e0af41e185ef27f6232a1e1c83f106e20d40b993310a1a0db42958561212e37341d18c7484c304ec12a810f0336118433886890ff61dcc408938d2151095634382bd021e04ec0cd84610ce2244412a83c3106621ac2f7935484ab118434382bd021e04ec0cd82550bfa09821e1c7810633065c134885f06323d6a12ac67109ce244211bc687057a043c09d819b0bfa188c23086710d121fc4332839d1d2208dc1e185530d8a0efc2608e8b21a238ec5398b3504aa1d5c6e88083013632c40a98d1b24fa1bb4378872f0f2605dca44843687871a1c15e86710d121fc46e883c30b7a185e0b9883f114617bc53445bd9286207440885091add0f0e34382bd26a2470c87a8826846f1a1c15e8461021e3a441ce813b033617f411b86c5077e13048688e3b14e6095459a87571386026c6e88cb11a36054c00d81751066) (ReplayFast.packedGroup 6 0x149429084d1026e06c44838058836340cc35d86c7294625c209bd097036204dc1b986c708d609fc13c8a6d08d2118c54385fd06da1d848618c452522475c00c938501752a1e09b81b1057629b426b846b00720dcc363903323320bb49808d6328d6495c8414a6d88d600e40d8827f06e61b1c09b8a6d08e61964223930121860de2536c13708d60dcc36386bb0a4629b41af897094db40cc8cc446b86e606c409b827f08d6147423b844714d911ae0d8827f06e61b1c15d813709ae450c235847894db0e4c20c91e694d71964223803926020de24b9d29100323ffc7d892268c6f01e48c44373911604dc0d88373002a065c13f8187030218dc4d5852312e611cc3298a5da536293a4b9c1370c6e25cc0d8463783620aec1b9819714a609fc09b863708f22b6428e84a686e70dcc44549c399a207040df8e61212238ba213c88710f610a44404373826e06c42138373007209fc77489c308e6148c40349c3826e06c4213897385764eac26b437386e611844e14373884e04dc0d8835f06e651642ca8ee906da0aec24589732366129c17d8ece92e706c415d813709ae11a45df49579b220e8c6c747b198ce0a24647442783620aec09b827f1832109c005800f033e294c31b847508f22a2c52e463783620aec09b82b509ae14744c7456da13a0962213cee9154906c684b81b0884b396c15442fb884a231c2138892848f4394797865508da0a020d8c1b105f604dc123851d0d921f9c9dc846d12ae0a0432d90c288cf4a6431f42fb826e0bec01c8ab3036218dc09b824705f600e4364821d1736068423381870f62294c2458f410d0a15b46dc463785f604dc9b980c90c6e1d861af8f108c6f06c417d9393150e293a17dc137048e147436481b114da032420082fb1dbe111c7888edf0ca61b2434e851d163d0bee09b8637048e14745368465099206c4364840104fa087458f819705f624245f9848b177e164475942fb8362091c36482fb026e147458f93390af2165c35986631212168c3b091b912e6313c2308a6a85f7076c0ef807700f601fc17d4b1f94a6122c5df86090e2a0fea31bc137048e1474536846503621b2413e86370dc60ca41cc807f00f209646dc43299f4e415c19446e38af23f1435985968c6f528c9c98a87072d1006816832e848f091c09b86c70802135c2538705260206c431b80391566466231bc247026e1b1c20084d703622c7c31b80d124ea0bb40d094a3030e4a6c329847108d71aec4b844019e5e091c0d8813721ca1954328828108da4564a5190f3072d091e2358137048e100431b80391566129c1e04637963e2cd406881970dc62262200c13708d610042538b4700722acc20093dc894f129c31b4b47968e11ac0d88137163e03445d381970af22e125d3c137163e03445cec2ed1b712d1e0d8813712be2d1c01c856d1567065c1af88988adb06841768015156615b25a3c1370362257c2358b1f01a22d1c0cb8b859dd23d925a3c1a105da00545a3856c92af00e42368b9a88d7135c123c46b026d06c609b82470362066c3d88a8909163b840ff8fd31f4e36e2123c1b10332064c0cd8137048e226419b8b3509ae255c15c81ff16f7470c6dc42478362066c09b8b85048e2dea59ac90715122cd24abc4d712ae193c8724b85826e066c0d881ff20ae331c4ab8b7b920e2a245278b359852297659a863714ba151c76b495789ae4394776865519fd06c638a81b09133422c4ab41b196f606c2212c425085a22625bdc199026e2dec922828096f706640c9819b100e0d6ca2c4a6da1ba11da3f3c909111506c60d89093036206640c98137048e3ba484a847088031b0c6cc42479402135a0d8c193033604dc12781ff048e40b48798a5309163b842008a6d26e60a040d886550cbe1f9a536c1ff0332066c23783ff100d100609b90f309ae294c816840118a229b459acad9094f48d42534b1fa1ba11d2200c52308012c3e2e0888896173a2c73f83e31a352bf657e8c89074e389257ec3ad073e3212415c8291056206c213900a947704847ed4813905220944158813103a19c48834a0185761b0c1974971a53218ea48acebb1d620ebc661486984960c7c0ed82d2905f00dc1bd4137a12e04da0c7c183222904de09b818f206626cc31f94a32531205648a8814878f35947228df919a634ac7188e6302fe04b451d8ffa831f063c15d84a309aa28049b981370622093c129831f205a092c29b9455179e0f1c005800f0072067c075888b0e2a0e5c1c983fb0b3201f455d811513f233eca54882f262220aa1e3c18f063e04dc1259455179e40b415d84a309aa280436383c70ade15a46388970878f063c09b824f0576135425186c7078e2c2c2fe881fa08618ea1e3c137049e28041298537031e09e436383c70bfa2bf431d43c7826e063c18f824b28aa2f3c1278a0104a614dc81682bb0946135436383110342528c7e381872536194c38a9299072618ec03e84190d76045427a8cfb1ee620ac40e881f078e208a40ac8890202206441a888905ca21a20c7ca01026e1b1c8aa832f0656217c140902d031e0b3432a90e509aa128c67d882b102a20440808ce0940304dc363827f006a09f49de91550656034c129927b00260c642fe8b0f163e2cd45008f6324ea0e5a59ac6c709aa43cc49690da963f1b1c19592dd0602135479c8568961f)) (q (ReplayFast.packedGroup 6 0x3eb40de86ea80db00e4489403d80da09fc13c82bb056a042401e819f032e180c60a909b067613647bb91c310ee28cc0618bf3075e06e2061cca1037a322a01ec10901be123c15d8201065a1b24036827f01be45bc26c88350212110c24f8279056a00f48d591c2807b04242218279007201b41ad8193002e09fc05d80a108ae0d1c15d832d0d8e294c35c82b508f60c442168b0f251617047c391a700b60b4c3cf81690232150c040820718b2316c651803d01860554385870f20021df439693ef02f610846c8479f972e053c98e8c5918b600f47ed812f02623d143cf88d08b8302841ed85c0885b32f46338ca5199a31ec3d88c791096214c216909e906b0424100832d0d920aec06f806d04fe45bc40ac03904f20684409c187284d170662c8c471692316a190ccbd18ce317c6298c7b0f622ec206fc2bb04020cb43638a530d9201b413f8279056a04246358f77111635946fc8813024204b46da8d2b1f0e28cc16990ef2386037c08a420180da042419082010a3e27d41d2c4870ad5080615a8fad064201b413f82bb040245bc26c8b5d07ee0dca123c1011115080615d806d021209fc6358f77056a3eb41008a531465080619091d4837338ac0dd8e5e829326bc080c24703720ec41d283ab198101b608481010d9209e415a832d0402067c0cb819b00da170419d8815173e3f3c7ad801302912056100819b0622042415d827904fe0404364832d056a3eb40cf806d0b82065c19d89b32132221c41a848d284e2f645bf80a1102a218462c8c4718b608dc01091fe90c3255c633481588c2205241ad46f0ad1205611b883485fb08dc48c4201856a0404364832d04fe042484c827905760dd417e8193033240cc5298b0f091608040dc848d091e1214a1392191706160c5c787d3177639044f183a31daa3b0c2ee8e4285fb09fc084810121320ad4364832d1f5a154c13c82bb1f8e48cc7ae8fcf0b82205424f88b914a618245df85150ac6486417e811d14d2218245cc6c9065a191435d863f013e2d5c2b5486192fa35d462c8c4718b63674a548b51103a4814410481582021b241968fc724660ad47d6827f0212426413c82bb10c220543ef8d791a3920561ba888b023a2afc6cd8c43074e0ec45c442379bd63162080c2bb046e13647bb82b50202470c40a819f033626cc23389af037120565448a3282030aec11b84d91eee1c1413c81090202067c1e3c197067715e42264101857608dc26c8f7704fe0ad409b903324663f1c1ba8f7709b21b1c1968fad1eba205455f8167022a0afc1e381010b96234211bc33b0336042413c819f00da170411b82b5238609fc1b948878c3225b45f98e6919ae06ec71a487b981e110c6f748358b7e251a2e0c6b11dcd0cee13f82790576042419d85c1032606644038a890916303c24694271706160a2e0ca890916110c8cc94a3181e1234a138f410b050cee0848279056a19fc19d93a5233226ac01c8fd1145a25ca19dc27f04f20424221833b08ed16f642a81a911ad15b60958c0e867719fc0958475292a00e419d413786ea04da226d195089a005a1b9cc59188e316c096882c861f356c6ab8d5484c3201c23a42478372080610083a7073e3332100ccc5075a3ad20d8c01306f505264968394826f06e41b94109a12e04dc084820102921b0c15d81b109a2149c2b590f31f2506c645c8da8829304dc10082bb048e0524849852113722eb20a4c201057204dc0658201048e0aec5fb90930442148436181b104be05240b38ff903fe0c3c085856c848f04dc10082bb021213441238da88403042409b826109ae14848498bf709aa033c6d49381029a051c01c90e7115e22e41004261821204dc26a85bd04c204dc08484d50b7a135c0678525175a0ad40d88a53091622bc1fb898e8b7b04dc08484d5019e135c5d686c90a4a16f4962819b033e01a42ca856b00ea01e462285508b7b04dc08484d5019e149426b8bad0d9206c4529848b0b7a26d48cc45bd819e149460c8e79110a42740344109920e04dc2e08835021216f41ae90a28b7b170401c8137106a042440280cf0b79042609b8ff504fe0ad409b88350a4e17042538f3f10f61c940cb81470212151c7b989c31dad21ee01c89130072149c1ad84731f02194c32e818114b920d609b85c10f7e45f4a5847bf88c60dd44d580cf289a11ca3b0c5791481170609b8de7094611ae0dc888a88cf21ec4438889110248fc41a43738b821efa0dcc91503720e841d18cd28373332c1d48ece836304dc36381b106e6119c15d81b90bfa095487292f70c9e30720dcc1b1026e0dcc23382bb007243cc23584d106ea0dec8498bf70e42005419b8cc712ca06e2235c4630576033c45c82812332196ca004467826e135426b80cf175a01640198467019e14940a386c726023cfc95a81a088cf033c292814700b24e948cc918d1fc64db21b9c90706e5118e292852706e90dce0d886c7026e0dcc02c8463019e29ac2394463826e01640d886c709460dd43828b5e86e706c409b85250a4e01641ba41b1826e06c41b98463057643cc6d48f9124b61342231c715026e135426b80cf23d62e0473c8bad110a26241c943738fce04dc0d8890700b21b1c18882b504fe3404251870522ca3f1ca5180eb11162b641cb83931fea2454233859900f2070c1d4831f0a6e40fc55d41b1826e) (q (ReplayFast.packedGroup 6 0x48c245830b11d6073447f41dd80321c0c3a890810085045601e810921f2092c0ee819302121a0c133939126e600f408a85df06ba247c51b411584960454084868304ce4dcc221852301920c820eec10904964e449b9803d03b9092e08a82610bfe21dc08a803d0496309c1968281205a0d12196c24b04c2093c08a85ff0d8e4a24613832d07f50d1608d83fa8497098412786c7068a00f408483911eea2dd41c5828104960caa130c03d074a2dec1a2803d04c204241a2803d006a09f41e38370874b0d1401e83a504c30a0408d8260874b04541a2838b184e40b401a83a507f50f560cd8804874b0cd4402839503364ac21c5c345022a00f4084867f205a00d413e838b03362d34208438b84fa19fc93d827d1e2e2bbc33180a909b22a4a1b8ca5309b23ddc7484345822a00f408483450502046c8b6434582120d1461385231d5a0344064872506e20e5400b80790326462435b876e86e3148c1ad83f90d6e181c4de832e868b0e3c4af89c9283d0c867a08aef1fa2198c3b58607068a0fe208ac1150572042408a868304ce4e449b9803d17060c841b891e909b2297c48f8f3086e3042401e811526e64e44190835d8d060c961338a5f123e2442190c2670d062e0c221821781921daa08ac03d021243e408a4137924623a45e941158642045401e8217064a0d7442f8281207e309c08d813703364ac478e890917e646e21aec321064a045410b803501a604dc0cd801325620e5219dcbf31d210c9610b8115007a0cec140826d04d60c9219dc109067615e401a827d032e113219dc217022a04de26c8f77026d085e01e821702120344064833b17b209f42218f1106be509c7b2433b822a294c19080d101920cec01e8109184e0d740f98193002e0e2c78e91b886bb4ac4a518394867700f410b810901a2032413e944a864b042426c8f77026e0e3c0cf8016864300f41938fad1b71085e140811b0fcd045608a803d21f2042208ac03d0212085c127811526e64e440eec2670d06077426c891f24f62a4c52f41dd8d06099c22180c915dd0456363803d0656077403e8115042e093c01e8f3704d209ee18c927a849705bc26c937a83bb00f4363832b042e092c1298081022a1b1c084816f02ce4864a0385292186222c1ba81dc822b085c08486c7007a045403e832b1e6e217c01a841308320e2c128889907d63d8208ac03d022a0a0408d887b0211046e01c9244822b00f4363832b0192034410b803d049e092c129808116ea4204084844300d605bc190811502361f9a08ad37b093a4c844458f49066a09ec73e8325022a1d6a192c84d0352225a190c16702de46741ea421184320844724427b95fa2b2a10bc6c7007a0cba08ac3a7075a39ea036c019077a1c7202eca53091500f601e82b50d463d5400c831f0dfe1a9402e8a69209d017618f8c36807b00f4084805d00da085c36485270add01b602e803d0a4e3ab415d82b5021201b48bb8325022a0db41ae837109b23ddc84581970676470c519885908c218a446c41158c06149c96284d904fe051c5cf811480db017401e8527057604240368b7d111609341fb9181019e032c402424d8402077626c810080db00f402e82bb0212077403684d920de110c5ed827b1e7e3f1c4098b7080db077402e803d02123e0c13f8f3f00d9077615d805d007a149c7568a530212080426c8f7719a6398c13f8f3f0a4e221417681dc822b2a4c2cb40c38186496a02ec11500ba00f40848279033e164ca138f83135d045602e803d0212045445782790b223fd492d84830912198a08ac03d00ba045496282bb09b23ddc0cd810108cd045615d805880bb093401e811508c60dd4067814d00ba201a126d199022b00f415d8109022a080426c82178a421b241d2420188862de208ac03d057604247c18ff51eee11aa01ec03d063e045481a8018822b00f41928109022a080410b87250c060dc40cb826d0676066c1964217822a00f419282bb042e093477d860716ba1362126c217040220540844217807a04541008321063e0c9415d82b513ea0fb40f18607049a3c8c6968b5d16563ddc8408ecf1bf23aa46698d2b1c623b1c67a81550036085c9ad43ed84020454084827f007231ac489432187de0fb2100c115007a0c941008ec5205a3d541fd4201822a00f419282bb04023bec3038b5d04c313641234201822a00f419282bb0212091c13f902d294645bc1fd851f0ad614e479e41719d8e2504722411b88da3d8a08ac11503360454100803d064a042413c819f032e0cec2469427170616441ca914104c10456100803d064a04541ba84690d7a07fc8cc41158402127c01e831f04620aec15a810904f209fc8169081022a078c0c98199049e34b4445848d091e509c5c1832110c2005c4fc80a11056160c0f1847b07224cfc90c814f01b21c4c818828b061e04b41f34115807a0ad4840902d04fe09e4084831f0402127c11882bb1f8e528c445848d090a123c24394271e82046c5298861105641045e7885502e22a4408a4171938a0a2467c411b8b060c7c1928391171e48644348f750c7605c435d811a840300f419281090402091c13c819f032e066c2ca833b065b0cd442c839504c318ec9584201821209fc12383750072110c13041b9955e2f3a06fc2e5009e4962061c5410a7e3dd201ec2b5007a122c37f86b1065a) (ReplayFast.packedGroup 6 0x38ec5398550939309cc4e449d994862762508d39504a1280e0e48efe902b032440a49df8d02277a4a8c66712a123fe47f868123ed27fe13389ff1f1a064c4f5475d983e192c3ae49ff84ce3f1c4fcd2a71f4e1f94156807b01d127d61338f8d0196031417692a693d727ac8538dad254d27ae15682ab19e2444216ad2370d060b5248ec2732625240e597850915e9223672d888d021103364b28f8106de033423c434b94720de423a431d86960c72084c5170211144e29183f88497144c1254109888a0422125c91d1206092a4f1c9970a12261a4efd23b01524a9a4ecd01d2311274e35192709393113c9b543fd83aa0ff24e2c07b00fa18824e1c2f9239126f69ae93d093774e5480c43658a4e017c1b249b982d21542478c8f1115926ae1b08de6932b3fac195498f8bfe1b1c7b749898d0e33ca4bec7f90f861fdc370886e92e7197486a411b8bf2046a4a3c2bd1095158623089470ac125c62fc879e9223147c488496d8bd63c12406c7751019251e3388854914b229498889c6914b11844a3885491072254452834911052476289891c8987145c26149038a02240a29ec6c90a792596223921e92c7301461841e5a94e07924afd0671acd184604a861092b31604a3d49578a56508a4a3c5752305250611e85fa927742342a7434b869e0d2c53b4931841e2b72494c6a3088a4aba493cbd92921248e0718a3680ab022c02a491b8a2e044c2614919917612ac44549158cca1d8c3f892df0d11244e03f8f989223131c2b748ff9ebe48ac82c88fe921f45ac60d8c29066e2ab2480c52122110b5613782f91ebe3dac16a48ffa3ea0aa247ac5151bd122360b6919c894b2234252888e91e312bc46548eb90a6253a474c6c5281914ee364853a892723a424989008f3f1e7c84748e985ba0b7c476476982c21da222ec45d143523960df8e0a91a3200444348b98b8a4572459c5fd077d0df6400837c913301d475147b18f6232f2434c2e3244908961128a63044a21a241ac5f51069225e7ad848d1de1221e7a08b8a90fb146c921487b8326066413c82a28593098c16e82c890ef05343d780752395097e018825e8ea343143a8908e90d308f44b1484d909a249c21f892888d730a42358c1a90cf067c4ff47d38cbe1f4a429d0752482167241ecdfb107a1f1a426c43d087624c2425c19903262262220c82b1376277c47889d90882274a3b2c76511c91e1e0cb8bd90f0d20f63a9855c906b08f47e4482b927620f240ac0d12895204e475850d132904e628381388633106482841ef863207ba30ac4bd0886185423a44279e86266a17dc2fb084d109601780d285ab109416a480789a629423f3c8b311050fb606480d1002e20041f6479f8c8e046a3b7d2fb178d1d6e6d98dc88ea319b4338891a8e1714245114703944e142450b46df8a1e2842190c4c72771093e127832112c51b3e613825123d240947c846299eb612341f54321849e0c822efc5ff0b830d849bb448d80f6076c6244489973e30ac0b582d4853b423414e8c2a85b70b6c241c50f24a911ae1ab945888d3147473c4467997a3a741d18ea4885b11cc5fe86532645108643e8f0d11051006572882e87df4f249759308849b034412643ed81a24dd21e3c3a9075e3a6a1d2caf10a062c721c5c07f24150dc619d850922050d763519148868b347c75283e31d390bae5158a5905d6279219dd1e515e50c8617188ea86330c641908aea865b4e5c4f5404f92022834027895a86430d241a68ac286330d2c1a68aa685ff1ae434e42618cce19a4452425589ee13f435d92491eb1093e17282e1121d09367748a4484971434558421d8cf229d20eed1d310cd046e33386de822b42dc58b410994f213da061cb2f164214b4586405d93de1a2a01ed097021200f402e811b022a1484364909317ee0c0417f80c30d663fe404d80810a7e496a08dc05d007a042408a8bf702363fb42a0925a823701740848115007a030e84988af03fe424c0618bf704423fd412c809b24b62eb44ac8483091209f45774115807a042487c888b0236045209dc19303320daa08dc05d007a04241268039066a04ea08ac05d007a042408a811b21f2016208dc03d021243e408d41a584fa198a08dc05d007a045485180130e4a003c02e803d04aa04247bb84d9071e052419d411580ba00f408a82810196033c08490f909b2222c4028100822b195413e93b500ba00f408490e5049a222a02ec03d02120454867811b00ba069401e811b022a0424867824a80bb066c819805c834b00f408d86a3022a1b242008f5503b9046e08a86c9007a0cbc08d81150d9200f408482610d06099c9c8937314be247c15785a120ad046e08a86c9007a0cbc08a86c9034a08740cf8109007a093c190832b1df2046c1e3832d06323cda196c03d0502067c08481150642034c009807d0729046e01e824f0212045478b819f21021b24195865504d2422c564892d2432046c1c7888b240216f4501426d84da039a10ec1a5049e045477c9199007a1f9a0d2c1150d9200f410e8db9007a04540d2819b0d923bec0ff8ee106ea1f9a0d2c1150d9200f419781a5007a217c08a86c911e9069608a803d021209f401a92b1064249ec84d83c71ec60692190c6c904c1069688d81a501a5098625d93b8822b00f417b811484971a945eb86f50d62100436793af0dae)))) (q (q (ReplayFast.packedGroup 6 0xdc43659177266e052c3a78a0a86e319f413382b7157a38da162c6d925ba0b121b2ca2b0a12286a162c2c50616240a162d11f02961d6c27f82c51206282c47884e6858b17fc02c8aa310362f441b2857d151646a49034263a23e0dc416282630d021b643ad814b03c60ad41338f8d0c9221fc4fa437186e20b12131c2630ac20b145058371a3f600f2162c371058a098c3438b3d0db21aa450588f10ac21f8415a82670ae221fc40343718eb61b643518a26858b13fc36c86a3195e4cdc36c84ff0d4632bc1b882630296173c2e687e30fe61a3c9df88a684c7240c2ce86d90d46052c27f82c5057643cc22a8263195e114c11e874684c70aec879845522a6052c353884513fe15cc79587950f8e098c33a874121122acc287843b15550b1627f86d90d463bb430182bb13fe16743ad90f3238613fc36c86a31dda180c8a98ab90e42052c35486ad039a1b7c50f89cf0aea098c30c83711b12357c16246df82961d3c27f86d90d463bb43018a0a8b3b1b64351875b0296078c27f8a251dda1b7c0e187210c061c0c38582bb13fe285487989ad22ba1f1c3db859d13611b7e3ad814b03c6070c36f4a258296078c3ad81c3143128562e28702936328542848a24935b26b428489b08e9f08f42e2874e94271b0c15d8c3321c9278e23f92208e171c2c509414ba23e1b643ad89e30332018c0a581930eb60a3c4f14a19943214245144a07a3f6016241bc9d10a12279236fc8370dbe281a41bc509106d2ace84488a2943f2ba42848b22930b287c4c2465b8cb6193c15b87fd05ed17d600c948f1f460bda173c5f520260b9c77f4ab185d22b32556d2db0d792a9e17c8f5f056a2abc19349ff856e19f48a990f313fd2a9633c869894bf09a452f4aa18036008462f4a95881210347614a93913a236c21488ca952313c49be4a8f8cba197c05d44e390c2138c630859b18d1138e1d783a91b1910fe21f84e285232d2c14844318c4e10c2545cbd928052a1e39590030e5a403c053871101f611ec540c4db0a8d23fe17c82b511fd29e6274854694eb45cc7998f4c94db1a9481a8019007a0c1a534d0970915263601e810e87cb1ab41f245cd8bea17324b6c5790cf22632339ca7d0ce62a2454a8a8f153615cc4b64a5d856e01b241ac5cf106929466538e11037e39d2523c8f111b9276e63b81bf1b79105e2fe86c50c76105c895915911d244e24c9c03d0579260e6518983038206fc7044983993e06f4641488587ba43f41998be4908717f435f90da90431adc7fe47c1876a1fb21f9cdc3037a36f2190c99302e625720f2c4610ac21a0406787c10a4a16144108fc71bc621dc35283f303861adc19081e49043033c2b08267032629b40cc8ee9068e4ca424f83b90916198c2b888428f8317fc34387c10d4611148178bdb021e2214957835b079e0e0c5c088208f831f04442c65d0ae251c48bc849f22fe0d1c421cf030d1d20861ad838f19c51f06410884310421f042b048438bfe2f6c358848b1eae1912410c5ff0886111c94185611dd206b47aa931f2535045608a8b0490370d8c02c469f860e006231bc4c719d514e624f88f10a72145460344d1892e12447a044678cf61a7a231c40707ba1faa224c09907f510b600f803f27da02346df40eb81d603b4005807500810bf607c82fd1065080e03d820285fb090411d884281f308f407c420380ea0972036c03d00da1a941838715003101b601e82bd00da080c2bc8448848f2a840a3420384fe00f415e82fd00da080c33c8279048e00e423181a105da061c4ed4247a78e19742244203807a0af4036867904f2407c84b820309a2091a101c03d057a01b413f82fd0892119c60e865d0a4219e41018a690859080e30482030299119e32e86790a424634216c885135107fe0ff8256878f119c1e38cb7074232d217ec03d057a01b433c842d0d2e112432e85790afe0bf431b803906f244644d4463784fe00f415e806d085a112432e85791bde0bf2224c2790cf2276c7d5807f0e4d0bf621684d104f2425c01e82bd0d2e09fc03686790e4e2e0c94c807f00f201f47d5844913b6147c28a8613244e1efc31b8c2b01e2206c17e463789a2145428f803d197e04648508636903708dc426881b104a291c54088208c6f0c1c80d8cf91036209440b881d24622042224c9830e4d10b613f803d057a01b433c82790d321ae431b842d14ba11cc0c0803908922a0a31bc03d057a01b433c86990d721adc13c90970c6e222c80f81008c6f09e433c819b0fda067c5bf87150c6e1c9a4edc663067e4a6a14ec29d0ad11efe03f89da80db00f452890970d4a0c1c036446384f200e40c984630d2e1a549238d1488c7118c3df80cd248e1a4c5a64a6d8a4a39e2535c1bd194129465278a5094d31b0477d41b1801606c252fc2d30442272a528c03d057a294452f4a639c4232ec0df8eaa94bf425c1234a5d88ea11e432986b90d31296603a8ba294a31a5413c83e884e7002c1398b4c8ffb010406a8fa5055506767c68035032e06743fe4a41967a122a51ccbe72162081251bc30b044928ce6e28df31bfe18ac6e34a278a4e3ab24f5c67d04ce3e340cb89ea944719f44ff4923a0b2429c169457b8962005c6bf91d71391067632e86570af6248a0cac195033a005a491c6830962248c00b4a17964e364248ec6831239138e29684e28aa3) (ReplayFast.packedGroup 6 0x264683809d1c0e020c5a7805303b20f7c19b8e1489cf05540a98e1106870a846bb41858132341c03786550cc22f7c0108d47015a4d0a059cdbb00de385c03a803b016635dc0a991cf1c32156c27386ed0de21cbc3c991b70a1e38541628d07030a0d0a162c12d0589143e70b84070a650d0e03782cb00f20d0c89d80ad016e136c6a380efa53e367a059c06f00e201d4059826701dd0766037807703c6079c700818500724acc0ec445389b6143a0d5c06f0cbe1954330807703c6079c36f407180de385c23d80711c2606ac64093ed0dce1bb437890010e5e1e4c24384991c3235dc35587111c22367c0af80b708a636ea287c3c91c29114e2ad91b708c6047c8ec8e14835701c4709847b00de0b2c70b808300ea027404c8e071a0e36ec1f18487093238646bb855b02a6114c47c8d471c3e06ac37b86f9201e1cbc38887b91b3e047c5d141ab80de195470b8b111732047c09181e303ce367c7008afb233501c623d8e170a1e01c42038e15239e126470c8d7703560aa42be8e11066a01bc165809d005a0ed419392b30bc515f62be8dba8dbf257c700457d9902385c2ad84e70dce1bb4800872f0fba1c448db80a11612367a273cc81059649f427341ab9c2e143c24c8d77239e38642058e1f1c3a11ec16580830dbe32043558dbb0e36403c2ad87a70e5a12dc8b1830b0355143e28784871c31143e2be850f0dbf01bc0168335256612c47d7450f8afa320428784991aed143e70b8dbb0ab60ba423d82cb01062f740a986ab0e36403c3c987a70e5a464421784b502f628842f9850f1ded1aae6dd815308f601bc1658e1701064bfc3ee8711050600046cf8fd9062214222bec57d1b7518be13e8d468afb38443178c810afa0ee470c457d8c5e320404e8e07062a08340aa857d1a0e385c2ad89688c5f05542be8d0708f601bc1658e170106006c2438e190ab61424a2e86e70dda40043be872f26360bbc8df91b701ba367c08f8d7705a22ea22bece170132026c6408e071b76121c0478e188a13156c7dc945c811f0554567808e89cf1aac683406f845201bc6dd4455880e3852037c57d1902006c2738e1900de0b2c70b855b28ba1ba437686f120621cbc3c991bf1b3e1424709845507b60f7c36f44558596385c041807522e2014c2178d47080e1152284c57d1902139c70c801b0596517437887930dd240c470b855b00de01d41f18b1108c645c428442c5858a351a2bec4e71c3201bc1658e17010601d404c8d071b76156c3178e1307c615f408f812d0246351c6cf82c507d6385426d8407101a0f222bec0991a0e385c3178e1307c6139c70c8dbb0ab6027470382cb01062c4437e87930afa10da317c09d1c0e01bc1658e1700f22f7c19a83b523d20e4c2488e1d171e18bc381470b87d6367a381c63f15311b966cf86dfa766385236cc57d1c2d139e27382298452341a355c09b1b71139e03c806f1c3a473c70984870596385c04183e30d56381c04e8c8109ce10c470f86d9272a385488590fc8863102c21846d99c26385c1f1806f0596020c5ef8b8f28723854203842f0aa63a82355c06f1c2e012c5ef80791c3a121c16582310c5e1aac1db809e8d573e443938a990b4618fa037ce171c3601bc353c5591b7519261ed83df0b9f486470a457d8c5e3872273c4e70f1d08fe3f4823f0f1d139e165823fa08a49f2114c09b013236e2037ce1b09ce08fc70a833d00de341c04d8e07041e082470f8e01288e016c114406f9c36385c20482cb00de1bdc37e90450f2615f4703809d0b9d01be70d84e7047e385419e806f190202747038dbb041e082470f8e01288e0f6c7aa91710a32351c9e4818324fd01be11f8e1500de385c20482cb0106192437386f10f661e4c21783db1e36136c29a46758246367a324c2cb24f908fe70b8409059614cc3c7878d208a1dfc818823f1c0e026c04e8d070b9f49f4640423f9c2e2f7c106820f0412384470f8e010b9e341c1ef81830cea384c01c8de51902192411f8dba8ceb0f2458884db09c2047c5818d9e8c9301e419a83b5002e0e547a4859f1805173e70081f91eb914ce1658e17010610bc1ef8d07013614cc70344e79c2e386c20484e71a0e026c703857d1b76385c2cec7190f1515f616585331c2d139e2738dba8a6750f470e44e79c2e386c20484e708f61c641658e1701061b9c3c5842f07c60f7c7098e150e2a0ed49d68c8089cf386c0ab8e1708120b2c041877d0a661e2c26d842f07b60f7c27342cb9c2e0b2c70c83ab87563872284cd4708ab0b1470a42cb873a385c03c8bdf1c3a0ebc1d08c811c26027404c802d066a2ed48e78e071a0e36ec1ca847b090a386c317855902ae1424106820f0412384470f8e010b3e2e3c16592af08a9142670b840901061b7429983db07be136c273cf1b1c2911561068faf1c21114e0968b6526890ec6051880886cb0ec470e42c5823e048c6cf80ab2099098e1148e00847f45c46a3423b914605cc40e41cd9f5a4b2c7d3408f8f161ca4047855b02f609048c8414b88a608fc0a581cd058a08ec372423f847e1d6c0a581e303860b141418263021e447c4c28703143217fc9bf423f8eb6052c0f181c306ca0b140a58453047e4faa229c2630d550dc635f90e8858b20dc16286d904c6052c0f1875b03861aac1b2814b04761d6c88f81e303861a8c1318257039a)) (q (ReplayFast.packedGroup 6 0x1424373831104721c62119c1570f1e1e442ce90450e5e49f44fe8d07046a08268168e0683bb2ebc3884185830a06ae0ec8c80830b04941a3804500760eea0a1c7ff10b9049670b800304c606ac7098dbb012a01141ce93ed0de21e4c0a18175024a386c2ac939c824b121c09282ca82eb000c1ed83e30266341a092c17915ca121c269812511624e3c8798b72824b05e424381531c264fb437887930dda1cbc04a849f008a0e740a580bd000605d40c28d071f7604cc092819b07b6228c4fe88c3086e0b8c2f88be8830b121c0918d9f083205a42a7412582e605e470993ed0dde1b6c04a849f029602f4001802f1f7604cc069891703c6066c1ed80af1b3e3e1c1198125205a38045f48e070c5a08241224175a7da1ba43b386e700e6400400f8045073a05e405e800317ba20744118b6d1a0e00bc09980d3122e0f6c0508d9f01ae03ec33b81851ef5050e0d58e1327da1bc43c986ed0e5e1b9c0399001007636ec04a8045073a05e405e800317be047c5b68d07027a050c6cf815102ee156470d8487156a134c6bb84530e224edc0ba88a921fa3dea0d5c3b3008b36ec1a18045007a077440c41858eea0ccc1e4835306a21b342ba843d22c20994326404580060b1499d8c81085a0614709811f1c2e01145b68d06808b06ac08f800317be00bc09e81431b3e114c0a88a99008a05d604a80031902007c9f681750dce1bb4188872f02ee108c3be8239840e08e412e8e0688a742ec612442d858a05e426c4343858a061470981ab1c2d0b1670c81791eee38640bc8b370d0e38640c28e1308f6385c1cf82c519024fb43768777052212da166c5fd24be1afc20e90e921b507865108e16830b00dc0bc8bdf100a06146cf82a10022028405680a91aee07842bc9195180619e453784ce83c3056419a8c27072e0e548f488591c2a11ec03f8e1b0e221384389900301fe0afc0f090f6854300dc8558804830b05e401b880501560cd4851803701a505e670b81851c3205e415082cd11010b4623d847d0726106470d42cd9c2e06141488e1884534fb437887930dda1ddc25a846308f608a2162c00326750a86001839f075a384c64080370089083699d8c8082f338740c28e191c2e08341508367058a0ed40bc82911186232418588a482f33cb40bc831914210b2e55a8d76858b0614233820d05420d9c70e8e191c2e0e246dd855b118623142d788c88543386470b8e1318523c6c70a83dd11260a462ad8dba841b06145aa8c2d02f1061670b8457000611b42328e13041a12f40c283db0466098e7ef8c80846706ac5ef8091003e4fb437486f10ece1e4c1a883310666385470e93950862387c5c985a30ed508a638a8e14841b385c2368e1303cf222c0d5c00307461e946404185830a11b47098e17000612f444783e31a0e033c09941859c2e11ec0d5818483b3000c7ef41ab899611b47098e1d03560f742e741ab88c2226a0c2c46d1c26385c22b80030f4a1c546408e150746007c9f683dd0666453437441798a8e3dcc70d40b7800650d2059c3af1c3902760458d0500a502661f186f70f1e0a2c2ed81e303ce098c70f408380060102037c3e30ef5015e1db854b0007000c114404d82ae1564204820927a61844397824102f5000e0018e1b1b76385c2ac84090596020c037842f0f1a1e2c3c890310e5e0134562805300361c6464081cb1c0e08cc02b404d8132351c6dd804d00ea047c091870a80df385c1f1806f1c25026670b80031c3636ec2ac84090596020c010812d00e2384c037929500a501be0268e1700f20f6c1ef91391c29013603784db0132367c0268dbb024218ba04cc06f009a047c52c404d809a36ea038c3e3252a2c42026c0031c36055c70b8559010605dc0018e1b02ae385c2ac84090e52008e3d98534800701bc1658e17010601c46dd84e70006384c0268c81085a007c37386e90dda01cc818872f0046367c04c8b1102ea05dc68385530136226470384db062a03ec70880a70685026604c82288047000c70982cb009a320421686e70eea008c0378e1700ea02dc08b91d908a502660018e1305960134640842d0dce1dd40118dbb00de385c03a8123058a367c70a80b7022e136c1e4404d804636ec03780750132341c05980031c26385c04c8d07004601bc0388dbb09ce2c443798073009a0a841668a431aee36dc6cf404d9c2e026468380031c262c4437c872f013a381c03780711b76139c0418c3b1c21008e0018e1300de01c46dd84e70596385c041811f0046013404e80991c0e341c69d83e316223e3c37c86fd0e5e1e4c2ed8e1f05223844193831502f228d42ad83b71c3101360118d9f023e000c709806f00e236ec27382cb1c2e020c640842d003e2db437386ed02ea341c039872f013605dc7038553062a226470884db054203ec0538d768047047c0018e131c2e008c6408b6d0451008e08f80031c2601bc0388dbb09ce0b2c70b8083013a02647038d0700460f8c58881ab0df21bec37e872f0db61e4c2ed8e1f0522384418a820d02f20914211804c8007000c8e78e188167048c5d18d9e800702cc64080991a0e0274703806f00e236ec27382cb1c2e020c03a855b030a047c09182c51b3e38540d58d45080e015415f82d100061d147004185816632040ec83350309076670b8dbb00de01c42738a210e5640c42ad80b31902) (q (ReplayFast.packedGroup 6 0x3ec11c402d9c2e02cc0a1808b0002351c01083b7090e123c70d8d770266028c38990311f7e2c4402980c11c260f6c22b802d135d050e05986231c2e022c0008d470042012c1db87151c2a0f7c20380530de61bf43ba87930866050c8e78dbb0ab2386a0a1c553076e1c5470a8e171c260fec1e484db0a8e386c296888e8167385c0008d47004232045b68e130166023c1ef8e1501fb03f41d987148167385c0598c80826700046a3847b091e4fcc6bb412780060fc486683370276064207ec3b301f9048e70d81231b7503f623d80011a8e01249ef848f1c3635dc0b080fd1e8e1bb493e83b91901048e0008d47025a156407d4049873a000c0248133024501261ce80031c36050c024812682870e7419b871502863c6c26d84eb1c2e11ec0008d470812053c6bb86a70ed1053e1ce8001091e05e45fe802d06ed050e1ce871508f6000c1ed83f11a0e050c6bb804902f1050e0008d4702c203f4389903122e236ea093cc8102660e7438a847b0002351c00e8d9f02860f6c1f88e1702f2341c0458d77024e07740294143866e3c6c8ce8b5282670e749ef83651c3104960498c3a81071c241bf404d80060134a1a804d066a154c70b80011a8e320400e809101060e4c03e84051c3a0ebc688808481b30f6c1ef83770066341a041ce17190202440008d47003a154c001839d076600fc70e86ed0de21cbc3c98083010a101420580811c3e088c6dc4085800610d4a1e86271c0e0c4c70f40838aa615a402bc0011a8e05b40b48d771b76367c09087b8809b154c70b80011a8e384c0268057029e020c64093ed01221bb439780850812386c0b48dbb1b3e04840bb40859c3a385c64093ed0de21e4c2a980731c2a02441d187eb086a50f41ed86231c0e021478d408380fa000c5c84057809a384c2a98e170002351c0018dbb012a015c64093ed00e61b9c3768e150e5e104c9ca8081040e020c0768d770f7204846cf80550e32386a041c7cf1b7101ce9f6860f08c5015620c82c2809b384c70c80011a8e116470e8f4f08c222aa017c3bb045100060008083009a01cc709802f1aee02a470b817501b246846408055084a341a06cc51d08e230a42b4816d234900be70b81d9190200bc0558d9f00e6384c5ef812527da102c3738e1f20022e4c23d8710805f01cc709804d1c32000c017839d074e0832017c0d91b3e06ac6dd80731c26013404180010aa6000c05686ed0e5e46fc683802f1f7604cc06989651095036606c804d0ad2000206cc073009a020c0008ba51dbe50aa056c01f28b901ce03980ad190101ce70b80d91a0e01cc3248054810b14f41014055809a38641d6927d0de21e4c376872f010a020c0008553085e10242038e1b1c2a476402a8d9e81b3020c056902d1b7102b601b800309bd01ce19a804d1c32020c00085530006028405480ab1aee367c0ac80731a0e04cc70b809905a2036438d8793015a048e0248c80815b020c70b80030266013470c80010aa602441d6823481330fc470a840700062f7c1ce83b51902387404882350f161df4103814315a501ce0548d770156367c19a80010aa602641da8c811c3a385c03981231b7502660548d770156367c0ac80a1009a3864000855305a20364807872d00ab46fc6dd404d80022f7c02680550132384c01b846d066a0a844029335015a147c30191df280a15e48ca40999c2e079c02ac055000600040418fdf19020134683801b010a154c1ce83b3007e385c70e8e130de241140ba8793013210c421b8e071c3e188c3a54055809a341c0018fdf1902078c70b8055073a0ecc82f83e31c25015602a8e151c2e000c0008fdf19021c549ef84bb1c3610240928e13006e0f5202ace1703c6000c0008fdf19020134683801b0aa602cc02a404d8002000c0418fbb1fbe32045ef902d03f206147038e011c3631e470b8dbb016601320c2c5630aca26d2092c0830002154c0ba93ed0c1e1faa041c0010aa6047c0928d07005e04f46dd8d9f02a206147098e17012a05dc396904527da020c64041858006061411cd435190106160928d071b7604f46cf81510002154c08f8e17012a05dc39887930076061411c823587b60fc422a842e830b02cc70b41258002047c2a981251c2607646408dbb1c2e03ec1ce83ad066a38648518b3081f7021493e80fb0dda386c3978dae82f3385c64083ad091e3862039c159003602141d7808f24fa0f6c1ef86e70de238540398793276e136c89c8755080a387c3138434824b047c001826316da385a047d27d010a2da2022c2070101000670b81251c320a440018fdf1c2e36ec11a8e1b030a384c01b81251c323204000804502f2341a022c0031f7604cc1f88e15080e40b40fc90f71c0e2d5c0478e108003320470b8dbb046a386c0c28e13024a3864022839d023e03ec683813d1b3e05445108001150e35da07dc095003649f437486ed20621cbc0299007237e0f6c3724001823e320411a8e1b024a386470b8045073a04f46cf815114421cb439590452006517400080fb09b63d2a11ac1251c32385c022839d000615542048235023e3f7c64080911b764d8c3968731208a1e4c93e842f1a0e0f6c11cc25f1b7108d611a8dba82f305e448b8675104508d60ab8e17012a10240928e190aaa06147098045073a000c7ef8c8104661fa4217862307b64334683801b24fa) (ReplayFast.packedGroup 6 0x35dc0298e1f041e08547038e0100aa462c311811f086640a40bb4053866a216420d92990cfe167c5b784950b61013610380231c2e156404a81570006013470380530c46015470f8045201e1cb47eb817a808b00046a3803f1c26009c0224055840e0124683803f1c2600cc0018bdf043608547088e01209207d41fb83f50646096a029c0011a8e028c01f8e130046385c2ac8095000e3854206815708661e3c3c8900f0e5e4d1406b936502f611ec1418e1906220bbc5da838b1c2101360008d47007e384c01380231c2e156404a80071c2a10340ab89311c3e1b64219878f201e01169a2847b28e900fe01380491a0e008c70b8559000e3854039886c804f008c70b8559012a001c70a840d0002351c1ce80271c26009419983dd00e610bc640878f076e1de49b08e18804f0e740248d070046385c2ac81570002351c00183b51902009c04c90d6805b0f845a84027803a517482391b68047001c70a8023080e385a011c0231c32009c1b28c810092014c6834027804e387c0168e1102aa008c70c8e1b0002351c001803f19020074046945d009a1bb498d872f23a2019c02b403f8002351c70d80271c3e000c0168e11008a015498d91d102d2367c09080a502aa008c70c8e1700921784683803f1c25015670d80271c3e10740168e1102aa008c70c80011a8e000c3be872900aa04846cf81690102088c703831502f6019e2ad8e1680ab05543be872903c1009e01380491a0d009e0118e19004e0d9402a404d9f825172013c0271c2600b4708821b0046386470b8155000602542ad93c512a61e4c08f8235219900fe1da912c804f001c70a80231c3200b47088155043600fc64080011a8e009c0298d07010e0f849f890d2804f008c70c802d1c22009c022c0951c2d009e0038e1502aa086c01f8c81066600046a38459004a40845dc87790e520d441ed83e11a0e009c5d5811f024a381c82485dd1c0100fe1d3808d1f8202b2016c0231c32386c0038e150002351c0018e17009202542ad8d0716ae387c0168c81003a01cc1d6945d1f52384c378862b0f26381c11a825e805b386c0248d07083200b2011c0231c3500b60038003169605bc7f290f68047001c70a91cf1c260ccc70b809507ba008c1ce83b7190238749f691570de21e4c2e290fc8047000424391cf08320e4c19f802321aa0132011c48708320e4c19f8f93000e00b4011802fa8e6151a016c48709ad008e35c90e8800f00046a38dbb0046001c68340239b7600bc70d81570046385c6dd802f1c361564204809507b600fc7098067023e00b402286e70f164fb421780559902014e1ce912c805b008c70b8dbb005e386c2ac8409012a0f6c01680530e2a10bc1db8233190100be6dd802d0002351c9ef8055073a0edc6cf8c81253e136c01740679b76025470d806f0ab205da02ac48702d20152011cdbb007e384c0008d470006385c04a808500fa101420a8e1b00de055c2ac8177023e04845d580671b3e320400593ed0046045a042c02d010a121c0428dbb005a00046a380531e361c5489784db076e367c94f8c80810b36ec70b8095007e384c0018e1b0812055c2ac806f02ee047c5d580671902003c9f683d100471b9c26d802280df00fc709802d0e5a1ca4822804527da32041db871480a70e7438a4045805a400424381331c3500b60008d47005a367c02281211b7501160298d0700de0fc40228e1280df014c6838031007e384c0298d070006019c08f80459b7600046a38e19005a367c05281510bc2385a01fc053024e341a016c02d2866386a016ce171c3200046a38555005a36ec0ab809502ee1cb480793651aee059404a855502ae05dc39483bd000600fc0228718805b014c68383bd1c2e00b40138e190aaa10240008d470006047c5d583db07e2384c0128459073e01bc217878f201e1de43d1936506a20d5425c8d77066215842098ba9093612c4a41406f9c2e014c683811f012e0822016cc81012200b2029c0011a8e001c6dd40498002351c003c12d000d00be20c8f52805b386470a80011a8e320470b83ad0aaa00fc0168e1308b200ba01fc4131c2900b670c8e170aaa32041d684090002351c00e803f0de21e4c21783db2272136c6408e191c2e0eb40008d47003a00fc373900126ca35dc01686f10f26155420480851c3900b60008d4702ca03bc6dd400780de36e403780011a8e01240518d77000e00b402981e301160e740bc833525620e4a045c06f1902001c0008d47009202946cf8e170042023c1ed83df1c2a0cdc548812280a732040008d470092028c6bb80a51b3e05940508007005a012c860839d02f20cd41cb83931f6e1a043df91271f8635c2024c0070002351c0108053009201bc640870d24f901be05b800680a7014c00380011a8e008470b8e191c2a0f7c03780b7190101be1d6808e80a7385c04580011a8e00840298c8100de3854404900680df03f400340538772001e70b80011a8e00847098b110dee1c3c003839f00a5001e70b8e1316221bdc38780011a8e008400380539c3202fc0008d47014602946bb91471b3d001e58886f70e1e022c22c88f7000e01ba016ce17011600046a38021005a38640298e13073e1164588806f0dee001c6724053805a38643118e170002351c01080531c2a0f7c20383ab0139014e024802d1c32385c0018dbb0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x2de2568ca6816702dc05992e30d8a070c28c80d901fa1b1c13492cd00ca01dc3de40fd816e146407e40d9816e146406c80fd80624b3206cc269016e02cc9718b6701b202cc97186c5038602dc5b380fb079e005c09286a301fa09a413d818717924c1c1694125816e02cc97185190d8e17fc3518445183203ec093812504de49942dd8513079a0f3c2e3945901fa4b34863863e824f02cc05b80fb0bfe1722092d2e30d8a02dc22286bf0d8e3e5405981c30d4609a493281a10f7a3d0403b80650bbe049410e8a88824b043c0e1824f1676049452b924c824b043c127826924ca467c926915d05a6204c3e882e91bd902de05992e30d8e1a8c05b844506da0d6c1b78361256603ec09291970b76237c8cf87bd179e01fc117905c824b02dc1b7835b06c24acc091c6a30d9d03f60eb926e81f700444ba40d989e61f7a05bc03904d2146497186c50bfe02cc36380b701b2112c07d8bb7022628b42a181c30b8e03f48c441118e4a0dea07ec5ff247229d207dc44b0a8a0f3c8c292b320aa1a0c61540d983863a8401c806522e60f341e79185172a4af205bc51924364b8c36380b70896150c27a80d926d2112c13486a3001a28b42e3863f14be061c85240d98166063a05bd2e30d7e03640ad86c5029602cc0e186c7016e118412793530ebe1f349a9815b02960d1c01c94a3233e2b34174858d1336498452d40b7a5c61b141a380b303861b1c35f80392946467c56682e902b6052c05b80fb0fb61a3c3f887c922ba2704473895d06420c6a07dc5ef0296498407d82f324462c4c4e040fba11e498491140b7849e4d4c2139261016d036628c921b0e49035e0c194b68183493443940b794b6295c7a140b381ae030428c80b700b6044405980d9049252645e740d9818202dc0fe80d881df299c59781731299036685f80b281af03040fc80b6818303041e780b309e23d849b340c1816650e41e783cd09e21a8c28c8011001609dc9fe908d05b23f94124805b259a4aa436386c527f22e540a0868301c6272404f8593110e09fc06a923c816702cc28c84f508a202dc030921b16ed02de2ff91728167146490d83cf188102c64e3842913e102b6230848a814b185c0c9824c8113021c0448dc6813b11848134099880601949088512811f17f48ac83411499020e93a85f5076a020a045c65d0b2611da042d3590ec23e32039ca710d1d01be8a58a5e80cf425c13f8a6f1cfa29f405e8a9b0296459c3f887971ef229da02bd1c300050156a5887ec80a707cc52f404d856a008c4034049973e4e9c29784f680470e2401182f7033901164ab89a315fd008e69f83b5004500fe4f98dca805b3afc69883e11d95008e06a8023123a0e2401580070082072c03a8077002600440cd908b03b644f431f802d021e35741128e52805b0a0419380ab2325008e1db844f0026004406a83890056001c016868301c612c43c282b30f52004c01584b1056a09fc23a819b017646140e5863f039e0fec4bb827f0056010405089f7020e008c18581ed11ae2754546402d870a113c0098011071200ac003802d093202a405881cb0ad2010415e847503363ae44d980770c32076c01f8a4702e100b61c28389000e00b42fe90db0d8e0af2016c19b0712113c01680a10022001c13f8a9d008a008e6ae8b410c32073c0e5802312de2362011c0231ad6365475f8dff1daa34c40a9812d0bc10116009844f093a00ac845827f017646140b4861908c2043c4f781cf03960fec4bb8045175a07b44168f19108d01164bb8461089e47e443e89330a7225bc09b402d80220e2401580070ca2339c24b91590b2e500c2b486190d76181490c827f26060534020807703b600fc0168d5d0cca05c441c942f131217ec41c823d071900b66b58ecb1b2a3afc76d8dff1a623b640b08557005900fe2308b41004716e446c4007898a0bd435c867b000e008ca058c3d007e2e7a019cc8b14d6334a011c033004600fc17a86c3203500ce019803f898a2f52019c00707020bd4361867b098a09a42448f150939008e61184c505ea0e247aa80070cf630c43618467034e0adc18380330336008c12b83b52386260a019c2b7060e18640a5803314924c345e58dd51bbe1754401887480670adc18386190bd200cc19d9103050e18343348857244a2982019d38d1bbd008e23382b70d721adc2cb827f273e3cc2003c19f03360bd435b8c23098a119c33d86c30d620e042488a050b2e197c26884990712069c13f82b725ce001c01191f9002e506c0198933060d00ce12b8acd271a406c013c3f31bb9008e0b48a8f002d001e0ed8f5d03be01ec9fe91f8800736ec000c0231c2e156404a80491a0e00fc7098003008a0f6c866811f006601a401380071c2a00046a3833501b20de422b8525028e01346bb92ab003a21b2026c0b1032901160118e170ab202540038e15081a055c0008d47009a1c6481090d312a61b74394900f2056047c0908131025e05ec6cf80491a0e00fc7098003165600cc70b8095000e3854011840d02ae14ac0008d4717ba0cd40298d77014641c49b2804508f6386470f8bb50c56189403e8e071e262e5c8c58ab080a7000c0248d07007e384c019806503c602c48fa8ba9002e4ffc15f82cf02fa0744700404d8092341c01f8e130066009c0118e170ab202540038e15081a055c0018207009a) (ReplayFast.packedGroup 6 0x20444198173107d053e11d886a826b0b842fc8749026a4d020a4c0591379050e185868a828311147cb890e826f1a8c7da934682670ad416a4131856e288a02ad27507660152094c4431e820fb2066c5250199049e2818128824b004c1f7411d833e1e1a08bc4cd0079042e15b85ad01ff069c03640fd977a036e35c907e81b309e4a1340558bfa036493a896d06be015206ccaa312d9023e611808e81a717b42f240cb86da148c77494c480cf0d845aa90ad098e2444410844505263eea00dc0050036042c134931710c6032c06786a5007a09fc3ef819317ea04ec14d8067039a045a00dc035007a006c08788dc8037001400d80fb01a609a43528ed10b761b3a00dc1e3000a3b4426d911d013609a415f827f0336064c5298cb100363e1c0e98d1b01b2516400b882f122e247c0508da71b0e056407f87230df22c2c14540d9800a447404d801301b6274c0d98db8803709fc13486a5179e0b640558017039a36e2002c27f007a09a400288df223a0362002d11d013636e400d8005030600d413486a512461a0481e94590649006e0028183006a026c08f80cf018a0dac07e80670035045e04d82690d4a00f49ab923b1afe128c26a8e4f07823a440cd8a3680cf060c88e809b1b7209a43528923054a0a9c9878a9680370a0c0c18035223a09a4352801b12461a049878fd1055a128c26a8067059e36946e78cad1b0a154c89f401ba6ae35fc00d40fda23a036e01e826911be036604d8db88037128c26a92ce800b00d488e809b04d200f462482d90e721ed405580cf000a006c06c88df1b71036604d86a5296a2e7200dc4a309aa0bf47274005823e2f3c04d82bf007a066c8808a5306ea38f47288cb11a36374473f8b15003607bc37b8ffb1b72043c8078005054a0a0c6b68d86813709a401e870904ae080c04d885f03fa07cc0cd82d914be294c06c80db07d64e041ba8e7f1212108206dc85f006a064c05582690d4a042c4e986cf2855036642f826905b202ac0c98035051e50ac5738738813700f412b87bf040609a44c980d900ee026c07e82d305b20a6414b819b04fe07fc06d9181022e2d6c00992090c820ffc29181b0822f06640c9827f04d21a9414d917310f624cc4f140db807a095c0f1826904061efc4c980d9013603f40cd8a5305a60a5c141827f142e1c240cc819305320b6435282fb175a04742348125002e045c06d89d311ea19ca092ca17002624cc1e8889d061e349c4eb402d9ad634c46ff8d95005a0a1208ec6a5274a0a3207ec03d0369036e007814925b2135206cd48512a9023e35f836323f6023a06bcc8d1ccd02163838eac81070324068878680b3016426588dc80b3016446d846101064d6406b84bd010a09fc095808a8107020c46940d7821e1b1c04184bd11a64d441b3808e8107127c1e1406b86c2148c26384bd0996033c1768fc711c245fc9e09175023a051a02cc4c7119612f445d8461093e19bc34487f70dc20164035808308c2127c44e812b11ae17341b0876f0c0e211a041c059127101ae230866f0d121fdc37089392045016624f84610cde1a243fc87c30fee1b843f88783098e12f403585f30a164f0c8e6852b1ee60164128935f17a60ef442381eb17c1016621483db08c2188c24f88d312a2158418b805910f101ae24f84610cde1a243f887c9104e47ec44e4059898e232c44e88db093e0c2c34787f70dc20c442f993c300b208c417c82b5064d0166185868f0fe21994285886526e2142c4be404f8bfa23a42fe804f01b201ac02c87170992015202cc04f0bfa069c03586c5103d013e06c804f0bfa020c230848b00d600f408782670336016419c8fc50bfa1b1435e80d70c8901662458eea809f01ac02c804f01b2036c28e91e681b700f40cd8569093e226c45f8979049e22244558349249d035e5b18612810701ac2fe86c5284101ae31180d9009e0e7445980830d8a444c2b484cd033601ac46e846103963a2c6588dd11a3608fc74a40838336013c362856b09fe1ad42fe8569099a127c88988b31ae6456c06c8083057a2d8c13392751f8a065c1a38439112e035c23092a5113a20b48f7887881af1e044bc8c1f15e9020e2fe804f0ad2133406c8d7311661b1488984c10ad613fc03586b522b60c7c15a8417045a26440418aaf05a6237424f839d0c4611842d486890fe21e5c06b8d2f1a52347c6818d0d1a162a543f4809502c643ac3c540d788c2127c06b83b324e9035e04789c50d0a164c08c86631b3a3d9c40e408391660c7c027839d0c46035c13f808281af036402788b30d8a444c2b484cd04fe01ac06d93a91299020e2308aaf1a8635a46b08d4b1aa6084c308404f8336020c02785511165013e07e8083009e41ac4e280d914f6290c5ab801901ae158c38b88dc81af17f45df404f810617f436286450aa21b142fe81250c8a184c20e80d901ae148491985630a3a118404182531eea2d5c0b482d728ca34ac878804e824b03640418a7b0bfa1b14092812702de00645df412794863ce2092c5fd0d8a020c2a88644810703642fe86c514f6020c29f90da810719fc93a85790a8203642fe86c51e72191404d80830712049484c92fd1301049601c94ac81fb17f48ad40d99dca03f40d392ed01b20b3207ec6c501fa016440d8a0720da023a07ecee50bfa1b1447483cb205a191206cd2dd00d9)) (q (ReplayFast.packedGroup 6 0x3ba42328179033e29cc31f8a5310c200c40af8089005a0bf410d93831a9d06368d782670332123c24282b3031a0e449568194831b309c1ca801900fe06320ccd09702010656133848f284e16849f3417d889a15e40d040438b320a0c352871d026e4ab402186eb052e1bfc36a820b032a17647ee904f02fa05fc117861d25ca1bd20cac6a5297a413a0c8d0971211063e1c58b9483170c1c53f806e830b527460c417ba5e61e820b4c16925ad05e60cc8ee8829305240dd81c11c6105264728e6280031b0c19781cb206643cc15c80010d860cbc0a4873b000606fc30c8cb311aa189c65541498e76000c2cd81bf0c3232ca000d0f305721b0c197873b1ba200040a48177835221520a4d0f311ad04d60fd919e80f701ec18087e50551024e0cc81930291022604980891a05042e08583708267199c8ee411f8ab63a2208bc117120d01ae13488de80bf1a1c08f806b0ac20c2c09a85f903c605e43f887c90386017a08fc11f105901ae2fc81e300d61584934830b0f3e2754099849280d701ac46b813503ca04d42fc858514e205dc1a38fcb02f31a3c24f8f8328c105de2c28135019e14940f18c191f8e070c43b406b8bf2418202fc5250b0a033c0a6858f00be0d1c6f3806b289104d60bb856103c616149b982b527224e4c8cf8f5f04ce05e42fc81e3026a41844ef8a2e82f3052c2fc81e30b0a1584185868302ee4dcc15a9393017a270c09a82dd10b61a3c3f087f10c961e5c22e41778ac204d40f181758c7a070c4ea41358616052c4b8411f823e158418582e50bf2078c2c2879f0296141c2868267026a00f49b982b5272605dc0ba8f0482ef052c27f856120c20c2c323868b0fe21f242c78347238e277c594413585ca17e42b0830b0f3e141c0a59061294604d434581758cd6378c46041358a1a052c2fc87f10ff61f243b985890ae204d4482817514a904d609a90a882eb499449441298d4a1a7a08cce2d1c4a0ea4644403f860e00fa063c389032604641ab94590c2a110c2af8367018e016c443867b057a40cc0c9811906ae0d9c06384430abe221c33d84bd148a2cf424b8045808a232a08cc9cd04fe0e0442540c7897a016c3528b550d461ad48e3929100320c1c483892d1f420e2490083b523c2290202dc4430d06099c0cd805b16aa12f406383570232195c351949507ae00641c486831f4e1eec01c868301c605bc14b87fc8233099c0cd805b018e1a0c221838911a1031e3418443238e1ad41c48381110d024e04680931949016e221868304ce066c02d8129018e44841a08886818f2a24534405b833205dc0bd805b04fe247202dc26702ea44843418179223205ec0bb80e30566181c291891d1dba031c09490990fa6059c02d8113101e1b2c303905b1471016e0b386071eaa04641ff805b07225212063c0c71e7d05ee0ba8267289505e6221826702ea3f34341819b06f205e410b847682f3110c13381751f9a1a0c10b817504ce110c7e6819b06f215b20bbc17504ce1684890417581e61ad43518283088611ec1c783911eaa4ab40ba911b08ee11c48de9063091e425c80486d50e3a0bdc38385d9052a1034053944f0dd6331c0fc8c930dfe401481c417588861ad4931819b06f21a8c7aa86571096064c7f485f504fe018c2bd41739d7a3b4c1d18cd482df1a8c7aa82f71f9e0062094c4bf02de04a41b6835f06ce05cc35886a30e3e2a949488019052e3e6a0b9c12902de099c2c99120825305cc1338bbd097e110c9e586830cb604a20b9c16f097e099c34184430d721ad4237880105ea00e41a5416f897e4a7435c8f8a82db21cc2e2930c82d30ff40e14165838609ea0b1c1630b6616e44674163919a171446a4141836e01fc0c5411b8b660712066ca4f020102962c3889c813b518404e849f28ca046c28e80cd22fa066c0cb819f25aa09f43148492813b127ca32811b009e1474052809d08c2050448c88db1dbe480c7d080290bd219743308447211e16a458c8871292e277a08dc8d3014b046ca329461014a246208dc575013a1184423811b02c6211c48c946528c2147431185610b0a0b8443c86c91222182431c945f0925058ea3085750bd611840b18bc11e09058ea328d7312310336a328919093e30a41b388d3093e30a41ab8c1b019a130c0558347006e111435184610ac24d24258847f0f9a1fdc5ac40cda8ca127c6168918813b5194066849f26f202720a0c8d306ce2462066c0cd02d223042828141093e0274230888f0cde059481340cd8282127c04e8165093e058c04e814102d21e7444584ab0ac203344b286a9224a22d4a388681283105a60a0849f02c602740b4879d22fa1f9a0b4c141093e02748be88c10a0a22520b2c3471bcd05063e58505094a050427f868728a6128c301836323f622420a0cbeb0f31027604e882d0a0e230204ec919093e05043379465185230b41a38367013a27720a0c49f028224dc2888ad482831a8c60d8445185230b40a0834706ae0d9c48d876b0cd60274490416382c627ec0b1849f0d0e129c0a58c29068e111460d86a3185a0d5c1b38141123649ac3b5866b0139058e0a5849f26f248d40a58163093e052c45e85051356224a0b1c49f0d0e142c28084b3095229f44478c2d23e1056e4fd8461236217bc86282e502b3250c49b852d127903fe15b932d01fd055e4f5813082ab) (q (ReplayFast.packedGroup 6 0x65c0cf84d31e3e0a8c2a38f731dad00de027819b000a003c15a825723f6067c0cb82670af21a0400d87f10616199417e8c09006e00e44ea89770ec500e61338fc5000a003c13f8521048d00de15188a0805b006c012c7f1003f19943b1401b86161a3c04e81430cda235c1c4800480332c9402f8996802b180c95d400f8af200649d1801b17ae165c35b90e90d664564007830b23f61a0400f83832432169c012802d053e0054788402d8d6e0caa012c22503fe38dc72685dd1ca5007e2bc80190b2e1acc340922d07063c4200dc579003245649d18681250a006c15285ab070e4eea00dc5790032165c34093a304de1f7c35982af035a0a0401a85488033003c1858018801f003c2d383870af2006c1d983b722b2007a00dc00f182e1a042bc85a7245a2b4400d8599076a32c41ce800f0b4e000c1418595070e305c2bc801f035e2f246dc8e3d10ba190c68d87330dce49f200fcdb90f9e187200dc00f0b4e0e0c1c385790d0245641dd802b09624eec155400f801e1a042bc85ab23f6486400d80198766006200dc57927463dac8dc40199e5a237200acc030501003e011800f0c1615e48fd83870706169c0018e8b013a0e742c28e9107660edc2cb8e7f1962179c1e9801f01223a14442868f0fee1b840dd8632801f15e48fd86810b560e1c1c1809d1d220ecc9d18f6b07a646e2004c0c513f100164458005002a00640128335001e3fa400d8008804b0cd40078fe9003646bc1a38267007a002c012907b149e1c5494c807912260acc15685a123560adc60182a3291a10e41bd84a309aa066c5eb853702e218fc4b7830b25420e944b08c1f15e100960078335235e099c01e802500fe244c1c88f08804b0cd40078fe900363e740058267072a15e40d8805b02f9006e8d78267007a0bdc09b82b312260e541c9847b00850066002800f066a46bc133803d004a006c07180b520f61c5433189130031006e7f4801b092a05bc85240258cae15c432e8005168a00540078335235e0d1c133803d004a41ec52787152532396c00d807f122646ac2bc84fd2876002c0548bfb03624e941a582b7093e135ca3587bf14a63f1c880802d00e61fc43e4858b11fa283c98e90c4805b0adc46e4025800a00540718657066a00268d78008802b00140c380111fd20cd48d78267002a006c24a816f0cc5006e83d807d01d100560068335235e099c01e801b072a0e4c0d6847b055e0acc0218015260d006e008800f066a46bc133803d0826244c00c84ed05650056008800d066a099c1ca8393289614c41bd400f8d4a0cd48d78267002a006c007848d1eb603ec05c81070cc6164c68e401b8036106c352833504ce2b6c1cb8025030e4482012c011001a044454f401b801a1a9419a8395072609c42218fef06f5005619a91af003601e41ca83930326016c3528267001e005451f827280370cd48d7801b00fa0c1490a810d03aa003a00dc335004a1a948d7826700360b6401682810336064c01c828d03620de405c805b0696198c24f84d70ae23be452988dd263a1f84469402d84ce0b6419a803701562dda012c2b725a2066c09d884b0801006e0e98081066a46bc13381d5001e005400586a5066a066c7c3813511a206c41bc83910a46477a00ac6a502f2066c139400f8d4a00261338fd0800b001400a801304ce0cfc007833d0012006423f83411afe0e6403f81b300fa0ac403c854b170619f408084d509ae147451e4009800a003c01e804712120cf41988013002a099c14c8295052e2e0c35287010daa1bac7f18cc713ee405c2ec86ff0dea029c0bf827f209e1b4c5ab80250dae4014383800902422b7a002d09703320644016803d056e46bc133800500ea01e44fb839507261a942428487284e09c45c78a3f00361364100805b102a306468e905480370a5401e89f7093e0a5c15b911b0da2026c00d8a530ae2027c01888dd263a005c3e98c5b18b21f84499810709f6209409790c4800b00b401e8097290a106c20c8405060606640c88297052a0adc1338283023211ec1c880dd11ae138c0ae84d900b6048c539863f000a16fc04a415d89c61a9401e85bf012a006c31f86130d8a463c35e409582ba323c0b98c5f19ae058405182192072025463d415d875e0e8c04881731c523afc6ac816104324e0a08cd1af072e135426b929b15b651644b940dd8232106c20c8413050611ec1c888d709c6057406e8eb50b363ada0aecccf0b36333206ec2bf075205cc76a8ec30bba390c1678db1014e44d4871815c812f06640c8802d052e0a5415b8267007a0a0c48983950726166423d8485090e025c02190a5171e28fc08c822702be03746c883a918c503760c683a901ba05840b9418d807a333449f8c9514a605fc31f8fdd216631b206ec3a91c86190c39b8f4701b9057e75a81bf1981025e0cc803d005a244c1c98487090a11ec1ca859903220a5c14a82b704ce0a0c0af94270dc62e3c1138097031a3084110918f04ba016c571863a831b18fc5298e5d198a06ec714409787460e844308c8f19aa05842048cd704223264321817f20963f745b08c6f012e42cc652415f8e020e84245402d831a461c080818d072601f438a801903220adc8d784d509ae00b4626911112e500b60c882b7031a13541c984050e2a00648c38397253246bc133803d05060acc8d581ad078e) (ReplayFast.packedGroup 6 0x314042913d0c7e097c0a64037804a00fc00c819b033e017c0348037023a02540628742806f007c0a581c3021e006c3f8866512ee18f43b14025807e017c00f83631f1e3ecc02f836323f600640a5819b0386043c00d87f10cca406431e8763254604744dd94c10775007e01f804f003e180c28f80bd2546009402f91fb06c63c9c8868f8f009600dc08782fd0036029c3f8874921f6037453240378a3e22bc92d8f9f1f664a040a34025817a007c01f803700c2009201bc9d500be067c0324025807e013c05e92a3003e00dc01284610036011c8fd898c806f118401b87f100361a2c338889e806f4a8c0248d39130e00dc5794049a54623b44a58037847a16d40598788803f00fc0cd801f00c600fc027846108b600dc03882fd0092029e4d285b5134101c628a86a30d922efc15a859527ee0ca46dc825f16162272024c01f00c6017c22d803f006e2c640cb80c3254a006c3f8804f0cca01c402480cf158d01c65328a851c05012601f804f05fa007c00d87f10e92037c031805f08b600dc04e839d032e030c95287f70dc2154c23085cd0c6a0cec215841f07ca012417080dc809307c40388914803f018c087805f016a00fc0318515021e1a8c0cb8567033e017c2db80cb0d92013c2308687013a16a402486890fe21d640538013003e041490c838315ee1a1454182791329007e01f804f00c61454351810f0ace032c2d48197033e017c0248461013a1a243f88759014e2efc2c892a50d0e07b400f849312d60e0c34240a78b6e067c9528f11211621f407d812503da124ca1b908701e226944f882c91461018e01f819b00c6029c423406380c6043c7fa805f0982496c521841913722402053c063007e013c05382dd05c203a45329137146103a605382e100c6006c3fb86e108c208f42e6860b01ba44dc92d8bd714f60ad48dc40dd80361fdc39e8461038e03cc01f819f032e099c2da808514c1029e01f8063254a00b400c88a080c74a9446080a7166600b44608b33014e00fc952804f08c2018c332908f0ce22c6c4798941138d018e03188e3211d029e01f804f08c21ab424989d500be067c0cb80cb0d4a23fc13480a71eb61a2c07887f10f5603741c480e905ca211a074c8c1109a3bd449240dd908e0b944a4894b019f183441a40cb807e017c230851d282a504c263809d1d05019636486030a3e3b141b18f2700ca15ac03a906d13b1030e263846a817b066c01f40b5870214ea01fc03f11a502ce8fd805e8133025c4c640918296020c1b38df4810b05f401b406789ea2302031c671129d018600a805e807f158400d87f10f920c2c8ae402f98e6230200cc9bf00bd005600c8bcd0996241c01791e3002a0d845aa8c35019e40ec88b84470ca6258c01f80610d6e1a6201fc0bd1182018c01f8159022a24bc296938d0cce17c409c8a1c807f0c1c80d803e80c70c1c1758f73007f4e346ed402f8032132c81d852316aa37642a34019802a019c46e8561012200bc00c88c106c2148c5aa85a9007e021449a882b00c61a343f887ab0132181c1fc83bd1dc62c1204cc5a9126a1a343f8882b0cca23ec4cc8762810b065c0cf8aa3019500fe048803f0336025a01fc5df039e00645aa80670a8e005446e85610122148c01f80630109019e03386b71221019e1b090ad0cb2131c4b28091002a0c244a380668123005448689bf0a460d840678477087211e424f801516aa0064460806311ba158477787f10f562c949748ef280c7030c2b08114805f00bc048836116d6148c2018063038502460178015121900be00a802f0c0623742b088d280c30344291945904ea0262017c02f11b900fe0488440805f00542b088d306c21a9400a8b5523f61d9434294b904d244c42894019985a131c1b08c19002a2d5403080190bbe02cc06c8b87206600fa00cc019185a131c01791fb00c22cec05a899901ba2cbc074850d129903a6333874d0f8a22e45a140dd929a0b944d34019805e47ec05a8999185a131c030849f002a11842b080190d5a03744a2401988c2266400c8ba11289037619682e51339036661c8108816b00bc1c183611832064ca2c406186c20d6201fc10f057a00fa017cc2d098e148c5aa802e802b005430380b5002a181c2e08061039e148c1b08e7901b2345c23840d98192099c232928108fd00be222939504a210640174015802a0164616401586c2005402c83ba802b0d8429181cf002a0fec82994a307b102d61b0852316aa2242056c65d09dd02a628c88c0814f27bc0be85a8813f0c7444540398b5a00e2036c00500d9026e1a6888a812f17f48fd8363154624ac41094ae812b02b4861406780ce18da048c283021d023e3b981328103470c71140738d321a8433d8a5c80bf00f4002810e80bb14b43578be90242436202ad2dd00aa017492f841d1085015602e8055090e1c5a02ec0730d7e17f40408963057645440cf811d1426194c32a80130502428c48b805f00b9020601e8073a5ba01cc0cd8a730d7e17f4040927521b50206039819b1c763fdc53993cf01022d8c92f40818d7e015438b857901b243a2039c5fd0d7e191202ac0550e2d017e12a91fd09f900fe077803e80bb013c4b1808f0a51011e00d805c8087347c68481bf189500e636081a714ba43a2019c149006500de01b800510e2003a01bc0370af21a04185868704ce)))) (q (q (ReplayFast.packedGroup 6 0x26c864401b803200f4002806b04d21a9442f803500e619ec2338b830d36509c242876b0d7e061c0558c2b0406006a039c01904d2217c01a803d000a01ac0398679073201e42a5806f1b7101ce3528b8307d21c9c94c807d1e6a2b8202fcfb318b500b600c86b90d32149403980c9120e147433c805f0a460054058802d20a201fc03c841b04b64e345408a33116e036446340b180321ae434c86530d42149403980c90a3a241c00a867904ae01b44b1948b01a60104a20938d1466371c0588b3881b314b45498df080e7006435c807300321aec35c86450d32194ca458f5700321ae434c8679002a1aec31d841b20a1034e00c890705f903260cd80c88163171405840c98d720324068caa5003103260b1801500be14745408044805b006434c86790059019e00f8066818f4944583405b84da1222023c269008d005600a8018808f31249d882d8802b034c33d84bf120e011c22180fd01a2016c00a80c7017a26a202dc0c9097e011c33d80fd0886036419a805b1061032606480d981b64a72064c4bf008e19ec07e8391071e110c06480d1120e4a4c18393cf1411034e07e93cd0cf612fc48380470886034406480bd17b2069202dc07d1fc24caa023c0470032258c00240478d06016c221826701a603444d4827f008e0bda069c68300b6110c0029319139a1ad498a40cf9f6636e2066c269211a2e32065c0ab2761031604f88828187045c00c40bda43204a2042c873010a4c32033c05f00cd02d61b481a08167007c02f8472816316cc59f40ad815a27b42e289e6815b16e42d989e8814f0e8c445409d875e222a04cc5bf1115025e2e5888a812b0e8444540918752222a045c5d1111502162e1888a8107136c2a6407b89f22302038c4fd118101a627488c080cb044c460406388a22302030c51b1181017e28b88c080bb1454460404f88962302023c64f008d01363c286590159012e4b180188093153c839854c808f00ac3fe403f8a02049c02e40379caa36842708e56805b0334445401980322372012cdab1d56138474f4023978a230200fc4451181006e8458017050236e405590851855006601f801b005a006402f82b5001d0066012803f003200b400d8aa7004600b4012801b003e00fc02f82b526e62104446807b01b1008e0168025003e00fc4fd8037017a017c0118c111631008e0168025003600fc02f82b526e60054024935900461d8201bc02d154e006a016c03f033600fc0128019007e00944c68015005a27bc1b3801f0d0e00dc023824b00924564041808b025633a2024c46112ee124c847404786ce1a8c42081851832065c13e94590d0a44c201bc02d007e00944c68687006e210407d92650d0a09a44934037807e00944c68367033e065c1348ee90c52524a016c03f004a263400f846126be0e2404e802d006e056c2a380591dad00de1b38059185100b601f8019004b00fc0cd8047005a007c0e1805f006e00943ea89a4806f011c01692a3003e070c01f8037029611848fd8389013a1a3c86287f10ff21e5c3e1804912f6265c4c388ed0eae262a024c2e5128648fc4924047806e011c2f4805f00920e2404e4049807e00dc230801f00be47ec024814b00360c4434790c50fee1fe416e82df0dc21f0c4bd886f132d01262308a2b12b6286c11e84af15ae48fc44591fb1419011e0238025804a007c0a5846100922c6c0304049807e00dc2bc8025003e26345e892a50712052c230809d2189011e01b801f029600fc230805f0712027434787f10f2e011c16e89a5130e20ec4c540479462286c41d8a1c806f009400f814b003600fc2308049008e00dc05e804b0f5a013201bc0470092009400f801b007e066c4f7804b009e00dc4d2404f88c2013a030d2a3211d013e4f7814b0bde00dc3a882dd1461012e4c68099131e2f42023c049004a007c0a5801b007e11848e1804b0bfa40cc363848117ae013c02385ef0ea20b744db819f035201a470281e91a15011e230814b12b625ec2f687510aee011c3f787530fe21f5c332937111da0d7446080d3058215744a7404f9342052c23085ef009b28bc3a8404b8296118433280470fe2292c3b1819b009628ac16e89968097118402387f70dc227bc517803708c2267c0258a30809300fc0cd80488097214c05886308093009400f814b005a070c23080470fe219940258461008e1fcc0e180488097252c59689e1134901264f78665006e268477e8948806f033c475402d803e070c00d8025007e17f44c680991f0a012429440258036007c01f84610d0e013402f401b821e006c3f8801f007e1184332819b033e065c01285e70d7617f42ca81ff00960bf4728827f0ec637d40a54025821e00fc0cd801f004a13fc01b92a502ea00b2025c03f0336007c0ba403789fe066c02f810f00361fc43328527012e4a8c4ea8762804b00fc0cd805f021e006c3f88687003e19940128037002a025c0a586cb22461e049518762806f009401f8197033e066c02f801f006e02444ea819b021e4a94016404981f6047201bc687021e1b2c4bb86bd22461a8c3c0824b005900960878267007e065c0cf819b003e070c0128037260603547d992d3029a01d44fb801304fe0ac201bc01f004a00fc0cd81c30d0e00dc03c89f700921b2c1ae8aac809300dc012810f04ce00fc0cb819f0336017c230811d0916) (q (ReplayFast.packedGroup 6 0x11c2004c00900dd016e004805a817b002405e4039801205d200cc0390031042e085801880ab015400c4131a41a006207fc0ff003104be00482fc825700247fb4007800e0062094c0090f7d03e600480f8824f0024101412580121ef2091c00914bd0486004838a823f00244ea411d8012215a08cc0091581045e0048872822b002480d41138012242a088d4010031043e9638018821b00249c64109801229fa082c5ad0031040e4bf80188203308c00c40fd8e42006207dd22f003103de9a5801881df0bd400c40e98e6a0062072cf890031038e79d801881c3133400c40df898a006206ec6990031036e360801881b31a5400c40d38d260062067c67d0031032633d8018818f19e400c40c58d7e0062061c009060d030600488168177002443c40b78012095a059c697003102c62648018815f00640048f3b00fe01e43df841b192102b600c82f5063102ae10f800f1f55022e004816c811300249ed40858032060c352867b000e2e0c1c4858315f101ae004800f00d5020e00481b480f700240078289062a212202ec0191bb215a4066805c809b01b40264071802a014a036c019002a132c029c06d00010136059804984fe0002023c1a7003100d69768018801f006415b80008013006415d8000800b354c0e08c5c8007022c04b88ce80030064001800102ae00640008005001206049688035001e0e0c00b400f8032000400492d101aa0bdc13380af2355002600c80030002099c33e82af055605ac8888f8c8007006400087d90009000600c8003009a3eac000940f14fe062c06740018002235a001c04d00123eac04140018012000401e8599009a06dc00180ad0012425c653859910b2014a000c0190fb200642cc804d00021fd4007841b0c3d003e00c8001120e01342cc81b700060024023800f031e02b2007c0190b3200049ca8907009a00240078fb70c36368c7368e7309c201c403d865305fd003e0448001009a16640db8003001202142cd800f1ce2360c23e8e72801f006402681b700064e54483804707160c341cd8167067e01c474a8049001d02166c48e9708fa3a4a000c04d0b3206dc00080ab008e33bc04240ab8006002473b859b016e0212000c04d0b3206dc00480010107020c00140018b3202ec0268599000102260268599036e022405880ab0003187ca20838b0032000412c8a00815702ac05dc019009a132c3108019187e1954023838b125a00040b240b18006002404140ab803201340048047120e1fd430f8b01071610740554089809a16640db8009008e022405880bb19de39da05dc0030b3602de004804719de39d2058c0190012011c483818f156e2c02044c04d0b3206dc023808516020224058811f1d1d02c62ab85591d0d02266e9804d0b3206dc0448002815739cc8ed8e70810b16649ca800307660edc04280aa815b39dc2cd8e748157000c6e980898b363742042c0850b3606fc6594085808e3a5473f8e8519623a2c039845e809b0134042403d807a0044183408580ee002473a80830006087c72581c11f66329a041ce75034606f452881cb1c9501ce76088ca80df21e4027c24111b5013603b8fad1f6608846dc40498352031a004c01900121b0c865400fa51a2792004c01905d2013c33e8267000a0aac156800925e206b426592d1123e00d41c1836a80130064027826705d219f415682ab003241640048005008e04c400a8d35098a038c07286b70d621ae4a16905703021f94968807f006a3df48d4804d040a44cc09e80488013006400282670cfa003c3ec896325a2002448f4057a3f6470a027d01b00320ba402386a523822f3c42f8269002202ac0c18035002e013c265942b027a04fc08185a5026a3fe43488b82809f006442f803505d22f3c0c191c10156004402790ff17b24afc350404f80320ba40278bcf03721fd40c491c1057e119c7968fb70c32015c9f28e511d323a1420780f71ba1015e00c82e92382119c7db8f2d179e06e43fa8189015a000c0de8d7a809f217c5e78183238202ac01a833d002d011e00c8f25008e030c02780112035011e061804f008e0c1c42f801900221334134804f0d820a742b740539cd6029c7374047809e011c0e58ca700a639bc04e8e7480a73c9400c404f92ce0062023c04f0336011a027c04f0032014c792911c80a7006405b803900ad013e00c80470d82303477d82810cc21954808869d099a0dd40628e6a808f006472582fd0216470c00181bd1ce9006e2c190410b3e07dc31d4011803200f413486a5003601b433d8b83002231040298f1100de2e3c2428f8904ae013c0d380150296425c002806b05fa26641308c5b0386011c4ea8a0302a901be01e800504d21ef403b806f0c7e006403681a7038600540a59097000a00f40358c5b13aa02140604053803209a4352801b00da19ec5c180111e22310423d9097000a00f4244806b072a450403f8405071629cc31f89cb05fa3e1c0b18e0f1cb2360462d808918ad004600c801b04fe01b40d3909704d2001401e848900d6113c05d8107002201e40378d488023006400d806d0cf6004413486a51706002c57c827f01c2001401e8489089e02ec03281a7072a020c5c7857902fa127424f8073007a00140294073803200f403681a704d20014244844f0176041c03280150296425c035863f18b602140a78873087a) (ReplayFast.packedGroup 6 0x340a54035801a0982018c01309c900be00681128057004c9c3402780263c3a012c01301dd008e006837480430034554401f801a274200ec00d15d900660068af2802f003450d4013818a000a005c00d0006127c59b80c901c9001e02a8002800b175c09b4003801a003c0018b9f0082470408a8005000e260c0248127016e022407681fd008e052c0a28cf9023a20a409c808f1049001e00680030082003c5cf91c1022a073c84b93a101d6051467c8007008e04744148139104a052c047400581aa00340058003021e03fc0a580ab001e01045cf91c110ca045400290ef0336039c13080a1263a00246d08c9f1b864f8400e808d02a228ea005c0ab0006043c0078041173e470408a812f18024e6c04a90ef030203b4073800b02f9000e00180d50006003c03580c3022a137404a91c30302004c018801f002e16842264017801a003c0358115018602ac0cd82612386060498e8fab00fe006406390ef012a13740c4854f004244045c191ab2432005c05c8023004a01cc01b81c119750086006814b001e045408e87630eda04e405d886920f2231a00fc031001e3eac03b8181238602543d782ed02fa015c0294013801a003c001806b022a030c05591c30032052c0028865002604bc6be8bff193e370c68780a302a60074043812d017e3f6c38793e10dee0142009c00d001e01ac08a80c30156470c00c814b1f5601fc063804921de025426e8189040a42840cd931d0d6e181c0a6826106fa0474048876301de48643b6854f02722e5c67c4003801e004c00180290229000e00981cb00260224007812b0006058c2de8e228007012400980b703c6003c09581fd0086000c6a98d8b1bba2a84178812d0761000e00980b7009207f400c8089001e04ac093812900060e242a780a713b6022c030814c80270124010801104d2007c17491c1179e009c7c3802b001601940838085002a20b411b8fb300f203340098019119601cc08683b7076a34f46fb40138042007c1748bcf04d20044015800b010a470403280271f0e041c41682371f6601e406680b900261a940b18887006a036402e80728057008400f82e9179e009c7c380110056197432880ff008a058c025802f0e8603bc54080730069012e1748bcf03061a9409e80ff004e3e1c134882d046e3ecc9a19131021a11241f3889c808b194407f865d0d4a15fc620934303860dca015c021003e0ba45e780271f0e4704008802b005e2eb43a1814d01de29e4039803502c632341db80d0806b399c7198d9300f637f2015c021003e0ba45e780271f0e060c8e0826900221a9441682371f6600ac03a8079010a04d400b93b11a82018c098866302c6034c06c8c3300ba01a40224027801a0ba45e78183039247041348011001e066c0cf812f004e19446928977006a43fc092859700ee1aec7d987af029a08dc00a81ed023e03044088669048500d60258064804f004400391c101e22f3c07f85a5002a047c013806500e64a8c3574027830609a43528a82803f0084008800f004e048401a80c70712007c2bc93bb0b55007e00c800f024209a449d810900be007c02688cb021a002445d802f0a5a399a026c08b191a01cc0174035806a058c46b800f02ee00247074035801e009c05d810900be007c01080110336013401a81c3021901360cd87af046e01345d685a4809b00340978015078a204441481ed0cd20b9a013c02104d200440078983179e3ecc0158077010a009c026819b0249013605d8163009e3962013c9830056073c5e780110032016402d919f076a10441a2889c8043003c08a80c31306009c0e79097009a00641c4805900b6354c6c58d1f1cb2028c010812d010e03e4405405b9306073c013808b028a05340308a7900e6395c0de8e2080b3031c84b800f10ce47ec3e080bd070e2e0c35b80e2809b003c2de800f018604547118e0902c6066c097404b801a22b405d889d108e19a41708f008083003c02d401f801e007a014c00f005100b60d480808053020c091401f82123eca002c049000a353200ac8ad001b003400f801501d2014a00fc01f0052425c02c802d008202d2014c01500a6012c0208029001a005402c802d01ba11c49e58473019e0d5c828807d024205a40658059001a03740678121238200a2025c01500964e54033404b883200a400a826912750106006865300da0372014c00f0082012c00a85530051012e03880410186045402c8dd68083007c46540299502013200fc00d0a3a02c42b7400d803e01c4059800d00de005400780c5025201e409986b10002012c06d8093008a022c02f401f80e21ae4059800d00de00a403c80410776007c05ac04908e5003635c86b101a602cc09f8959016a00341358663003e012423c401f802a036c00f8a81018a02dc038804b076a04bc176807301ad02d6038804b0d7202cc05a85d2827f01c41c186b90166064c0bc947882071aec081401b80d6031409885810afe18fc00d8122815f0cd405740018282000207fc0ff000104f6146800081b3036400040d381a60002059c0b3000100f6007803c8277323466a40a780e6298a04ac2790001024609d8091012a029c65e4091996e0244752413b9d3632d404e8e9c827320a483c80c080b705ac02d80c2826f0184088412b824e04aa071c3b701c504ce20c806f805a00541cd88ef088e))) (q (ReplayFast.packedGroup 4 0x424f80450202234c46b85b30f62213c250801e803331dc0008019002d006e00b800f00022e7c02091c1022a31dc00cc55b196d002646b800f02ee320c095800918fd005e000849f119600160058045008e15a2000c00f0016001c00080030176037c45d80150876234c002860b01f622742fb834f19be1e6c3e68dfb11ae006c16d8864800b001c00580010006215405d80e11196037c45d80150876234c01b85eb0aea004c44e843f09060b8c01c80051059004e00380bb002a234c01a85ff01ee08c49f18865008600c4054803f105900060058705008a000c08080e5019e0004019801307750046080804502424142005c00b001b188c001400b817600f484b800b0006015401180910022003c08a400b801a000c008800f021617fc5368027022a015400a86690022002c01b811d002e045c08c809b012e1d7200bc00b006e00f484b8ddd100631dc04e87712649003600688d711b60044007811500aa234c2ff803d0022425c00784dd004e219441688550e7e0b1c42380f501520442006c8d7005a006402a8011001e00bc00e801f002e008400685f7107900b646b80030022003c08a8055004600f404c802d01363a72016c099007a003c016800f10a1004e00980ae808f004c056400d801a027a022c01301a1010e0099122806f) (q (ReplayFast.packedGroup 3 0x40028003020a00dc022849f004a22ec2f58013001305ec44e4005800e234a000c00711a602ec005800d0002235c2d9800f11b6215400480050c0206a40158dc11c6203840864009801e215439f88468003003400088db000b002c24f8101000a232c00a84a11175000646b85b30ae60004079800b11b6005408080fd014a22ea000c001093e011400780090006470c00d40098022000424f8045001e08ac17480088023002c00780c304d2005c2a981210002127c022822b0022040449d8c5b0aae04ea008c00b001e000424f8019002204aa00cc001093e0114007873b00320454014801b8016001c00d8017001e) (ReplayFast.packedGroup 2 0x1600140008105119500060048007001a001446b8001001e2c944f28fbd0352046a000c0030016040c1df81cb00010026002800b0002232c08181cb077d00160018005001600440808015001222ea008c001039603da006c03b0003002c00081051196003c42a800b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36242 : (runProg 6 (evenMask 217) (s36242,get4 s36242 0) p36242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h99 h104 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s36242 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1118,(R (R Z5531 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1975,Z6500,Z1975,Z1975⟩,⟨(R u126 Z2813 126),(R Z7568 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4842 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5684,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2212,(R Z6808 u28 28),Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R (R Z7754 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z626,(R (R Z4978 u63 63) u127 127),Z626,Z626⟩,⟨Z1585,(R (R Z5801 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u62 Z2351 62),(R Z6942 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3384⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5270,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u99 Z1793 99),Z6092,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z2548 121),(R Z7246 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4743 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R (R Z5565 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6588,Z2035,Z2035⟩,⟨(R (R Z2877 u117 117) u127 127),Z7602,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R (R Z4860 u12 12) u76 76),Z387,Z387⟩,⟨Z1379,Z5711,Z1379,Z1379⟩,⟨Z2243,Z6835,Z2243,Z2243⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7787 u104 104),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z653,Z5006,Z653,Z653⟩,⟨Z1639,(R (R Z5837 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u126 Z2390 126),(R Z7011 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z5306 u63 63) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1830,(R Z6196 u28 28),Z1830,Z1830⟩,⟨(R u99 Z2655 99),Z7344,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4778 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1200 20),Z5608,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2099 57),Z6713,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2928 u104 104),(R Z7665 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1449,Z5740,Z1449,Z1449⟩,⟨Z2273,(R Z6858 u104 104),Z2273,Z2273⟩,⟨(R u126 Z3302 126),(R Z7833 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z687,Z5039,Z687,Z687⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5868 u63 63) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2434,(R Z7079 u80 80),Z2434,Z2434⟩,Z3519⟩,⟨⟨(R u20 Z989 20),Z5454,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u53 Z1877 53),(R Z6288 u116 116),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2677,(R (R Z7421 u80 80) u116 116),Z2677,Z2677⟩,Z3761⟩⟩,⟨⟨⟨Z292,(R (R Z4820 u12 12) u76 76),Z292,Z292⟩,⟨Z1235,(R (R Z5646 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2162,Z6751,Z2162,Z2162⟩,⟨(R u121 Z2963 121),Z7727,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z532,Z4924,Z532,Z532⟩,⟨(R u62 Z1515 62),Z5769,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,Z3335⟩,⟨⟨(R u7 Z723 7),Z5244,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z6012 u104 104),Z1749,Z1749⟩,⟨(R Z2480 u64 64),(R (R Z7165 u104 104) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3603⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z5489,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1931,Z6416,Z1931,Z1931⟩,⟨(R (R u53 Z2740 53) u61 61),(R (R Z7463 u80 80) u104 104),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3877,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1132 7),Z5536,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z6528 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2821 u117 117),Z7579,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4847 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z5693,Z1358,Z1358⟩,⟨Z2221,(R Z6813 u104 104),Z2221,Z2221⟩,⟨(R Z3092 u64 64),(R (R Z7760 u28 28) u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z632,Z4985,Z632,Z632⟩,⟨(R Z1602 u127 127),Z5814,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2360 62),Z6962,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3390⟩,⟨⟨(R u65 Z849 65),Z5278,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1799 99),(R Z6112 u80 80),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2582 u18 18),(R Z7256 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4748 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z5570,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6608,Z2044,Z2044⟩,⟨Z2885,(R Z7610 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4865 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5716 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2248,(R Z6840 u28 28),Z2248,Z2248⟩,⟨(R u62 Z3191 62),(R Z7792 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z658,Z5013,Z658,Z658⟩,⟨(R Z1654 u94 94),(R (R Z5846 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2396,(R (R Z7029 u104 104) u116 116),Z2396,Z2396⟩,Z3469⟩,⟨⟨(R u20 Z926 20),Z5419,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1834,Z6224,Z1834,Z1834⟩,⟨(R u99 Z2659 99),Z7366,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4800 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1212,Z5614,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z7687 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4887 u12 12) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1472 u61 61),(R (R Z5751 u63 63) u127 127),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2280,(R Z6872 u116 116),Z2280,Z2280⟩,⟨(R u126 Z3306 126),(R Z7840 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5050 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1723,Z5956,Z1723,Z1723⟩,⟨Z2449,(R Z7105 u116 116),Z2449,Z2449⟩,Z3528⟩,⟨⟨Z1023,Z5466,Z1023,Z1023⟩,⟨(R Z1893 u5 5),(R Z6308 u80 80),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u20 Z2681 20),(R Z7443 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3776⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4827 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5653,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2173,Z6763,Z2173,Z2173⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7732 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4934,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1553,Z5776,Z1553,Z1553⟩,⟨Z2325,Z6893,Z2325,Z2325⟩,Z3352⟩,⟨⟨(R u71 Z746 71),Z5255,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,Z6028,Z1753,Z1753⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7170 u116 116),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3613⟩,⟨⟨Z1084,Z5496,Z1084,Z1084⟩,⟨Z1948,(R Z6444 u116 116),Z1948,Z1948⟩,⟨(R u62 (R u53 Z2774 53) 62),(R Z7475 u80 80),(R u62 (R u53 Z2774 53) 62),(R u62 (R u53 Z2774 53) 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4734 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),Z5544,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R (R Z6552 u28 28) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u53 Z2837 53),(R Z7588 u28 28),(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4851 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1368,Z5699,Z1368,Z1368⟩,⟨(R u99 Z2226 99),Z6817,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3103,(R (R Z7764 u28 28) u116 116),Z3103,Z3103⟩⟩,⟨⟨Z641,(R (R Z4990 u63 63) u127 127),Z641,Z641⟩,⟨Z1606,Z5820,Z1606,Z1606⟩,⟨(R u62 Z2367 62),(R Z6990 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3422⟩,⟨⟨(R u65 Z856 65),(R (R Z5291 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1808 99),Z6148,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u82 Z2593 82),(R (R Z7285 u104 104) u116 116),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3692⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4770 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1182,(R (R Z5585 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2053,(R Z6668 u116 116),Z2053,Z2053⟩,⟨(R Z2899 u64 64),(R Z7628 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4869 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z5725,Z1392,Z1392⟩,⟨Z2256,(R (R Z6846 u28 28) u116 116),Z2256,Z2256⟩,⟨(R u126 Z3195 126),(R Z7808 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z665,Z5021,Z665,Z665⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,⟨Z2405,(R Z7036 u116 116),Z2405,Z2405⟩,Z3475⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5424,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1838,Z6244,Z1838,Z1838⟩,⟨Z2669,(R (R Z7390 u104 104) u116 116),Z2669,Z2669⟩,Z3739⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4807 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1224,Z5625,Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z6726 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4892 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1490,Z5758,Z1490,Z1490⟩,⟨(R Z2290 u76 76),Z6878,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3319,(R Z7845 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),Z5222,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z5972 u80 80),Z1734,Z1734⟩,⟨(R Z2453 u127 127),Z7141,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3550⟩,⟨⟨(R Z1044 u5 5),(R (R Z5472 u63 63) u127 127),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1919 u69 69),(R (R Z6332 u80 80) u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u20 Z2685 20),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4831 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5665,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u122 122),(R Z6780 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3022 57),(R Z7737 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨Z1574,Z5786,Z1574,Z1574⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,Z3359⟩,⟨⟨(R Z754 u80 80),Z5261,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1757,(R Z6044 u80 80),Z1757,Z1757⟩,⟨Z2507,(R Z7193 u80 80),Z2507,Z2507⟩,Z3618⟩,⟨⟨(R Z1102 u18 18),(R (R Z5507 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1957,Z6460,Z1957,Z1957⟩,⟨(R u62 Z2783 62),(R (R Z7480 u80 80) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4739 u12 12) u76 76),Z35,Z35⟩,⟨(R u7 Z1148 7),Z5549,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6568 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7593 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4856 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1374,(R (R Z5706 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u99 Z2233 99),(R Z6827 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7768 u28 28) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5001 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5829,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6997 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3428⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5300,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6176 u80 80),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2613,(R Z7298 u80 80),Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4774 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1191,Z5601,Z1191,Z1191⟩,⟨Z2083,(R Z6688 u104 104),Z2083,Z2083⟩,⟨Z2913,(R (R Z7647 u28 28) u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4874 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5732,Z1427,Z1427⟩,⟨(R Z2268 u12 12),Z6852,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3202 126),Z7812,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z675,Z5029,Z675,Z675⟩,⟨(R u65 Z1694 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,(R Z7069 u80 80),Z2428,Z2428⟩,Z3505⟩,⟨⟨(R Z969 u67 67),Z5431,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1859,Z6260,Z1859,Z1859⟩,⟨(R u20 Z2673 20),(R Z7412 u80 80),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3757⟩⟩,⟨⟨⟨Z288,(R (R Z4815 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1231 u84 84),(R (R Z5637 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2151,Z6735,Z2151,Z2151⟩,⟨(R u121 Z2959 121),(R Z7703 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4901 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1498 u94 94),Z5762,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2294 u76 76),Z6884,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3323,(R Z7851 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),Z5232,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5992 u28 28),Z1741,Z1741⟩,⟨Z2463,(R Z7150 u116 116),Z2463,Z2463⟩,Z3591⟩,⟨⟨(R Z1070 u69 69),Z5482,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6404,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u53 Z2729 53),(R Z7457 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5673,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2188 u122 122),(R (R Z6788 u80 80) u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7742 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z620 u5 5),Z4971,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1580,(R (R Z5795 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2345,Z6923,Z2345,Z2345⟩,Z3376⟩,⟨⟨Z782,Z5266,Z782,Z782⟩,⟨Z1761,(R Z6064 u28 28),Z1761,Z1761⟩,⟨(R u121 Z2535 121),Z7232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R u82 Z1108 82),Z5515,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1971 u104 104),(R Z6488 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2790 62),(R (R Z7484 u80 80) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1121 82),Z5532,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1976 u104 104),Z6512,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2815 126),Z7572,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R (R Z4843 u12 12) u76 76),Z334,Z334⟩,⟨Z1341,(R (R Z5686 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2216,Z6809,Z2216,Z2216⟩,⟨(R u121 Z3060 121),(R Z7755 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z628,Z4981,Z628,Z628⟩,⟨Z1590,Z5804,Z1590,Z1590⟩,⟨(R u62 Z2354 62),(R (R Z6944 u80 80) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3385⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5271,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u99 Z1794 99),Z6100,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2556 u117 117),(R Z7248 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4744 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),Z5566,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,Z6592,Z2038,Z2038⟩,⟨Z2878,(R Z7603 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4861 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z5712,Z1381,Z1381⟩,⟨Z2244,Z6836,Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7788 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z654,Z5009,Z654,Z654⟩,⟨Z1641,Z5840,Z1641,Z1641⟩,⟨(R u126 Z2391 126),(R Z7014 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3446⟩,⟨⟨Z917,Z5310,Z917,Z917⟩,⟨Z1831,Z6200,Z1831,Z1831⟩,⟨(R u99 Z2656 99),(R Z7353 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4781 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u20 Z1201 20),Z5609,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2112 121),Z6715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7680 u104 104) u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4883 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1461,Z5741,Z1461,Z1461⟩,⟨Z2274,Z6859,Z2274,Z2274⟩,⟨(R u126 Z3303 126),(R (R Z7835 u104 104) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z696,(R (R Z5041 u63 63) u127 127),Z696,Z696⟩,⟨(R u65 Z1703 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,(R (R Z7080 u80 80) u116 116),Z2438,Z2438⟩,Z3522⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5457,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u53 Z1879 53),Z6292,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2678,(R Z7435 u80 80),Z2678,Z2678⟩,Z3762⟩⟩,⟨⟨⟨Z293,(R (R Z4823 u12 12) u76 76),Z293,Z293⟩,⟨(R u57 Z1248 57),Z5650,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,(R Z6759 u104 104),Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7728 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z535,Z4926,Z535,Z535⟩,⟨(R u62 Z1516 62),Z5771,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2316 u61 61),Z6890,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3337⟩,⟨⟨(R u7 Z725 7),Z5245,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z6016,Z1750,Z1750⟩,⟨Z2481,Z7167,Z2481,Z2481⟩,Z3609⟩,⟨⟨Z1076,Z5491,Z1076,Z1076⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,⟨(R (R u53 Z2741 53) u61 61),(R Z7464 u80 80),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),Z5537,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6532,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z7584,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,Z5695,Z1359,Z1359⟩,⟨Z2222,Z6814,Z2222,Z2222⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z635,Z4986,Z635,Z635⟩,⟨(R Z1603 u127 127),(R (R Z5815 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2362 62),(R Z6969 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3412⟩,⟨⟨(R u65 Z851 65),(R (R Z5284 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1802 99),Z6120,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2584 u18 18),(R Z7263 u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3689⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4749 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1172 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2046,(R Z6656 u104 104),Z2046,Z2046⟩,⟨Z2888,(R Z7623 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4866 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5718,Z1389,Z1389⟩,⟨Z2250,(R (R Z6843 u28 28) u104 104),Z2250,Z2250⟩,⟨(R u62 Z3192 62),(R Z7794 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z660,Z5014,Z660,Z660⟩,⟨(R (R Z1655 u80 80) u94 94),Z5850,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2401,(R Z7032 u116 116),Z2401,Z2401⟩,Z3470⟩,⟨⟨(R Z943 u3 3),Z5420,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1835,(R Z6228 u116 116),Z1835,Z1835⟩,⟨(R Z2661 u116 116),(R Z7368 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨Z247,(R (R Z4801 u12 12) u76 76),Z247,Z247⟩,⟨Z1217,(R (R Z5616 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u121 Z2121 121),Z6722,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),(R Z7688 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1484,(R (R Z5752 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2282,(R Z6874 u104 104),Z2282,Z2282⟩,⟨(R Z3315 u127 127),(R Z7842 u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5055 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,Z5960,Z1724,Z1724⟩,⟨(R Z2450 u127 127),(R Z7116 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3530⟩,⟨⟨(R u53 Z1027 53),Z5467,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1898,(R Z6313 u80 80),Z1898,Z1898⟩,⟨(R u20 Z2682 20),(R (R Z7444 u28 28) u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3778⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4828 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5661,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2175,(R Z6764 u80 80),Z2175,Z2175⟩,⟨Z3018,(R Z7733 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4935,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1554,Z5777,Z1554,Z1554⟩,⟨Z2330,Z6895,Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u71 Z748 71),(R (R Z5257 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z6032,Z1754,Z1754⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7172 u116 116),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3614⟩,⟨⟨Z1090,(R (R Z5498 u63 63) u127 127),Z1090,Z1090⟩,⟨Z1949,Z6448,Z1949,Z1949⟩,⟨(R u62 (R u53 Z2777 53) 62),(R Z7476 u80 80),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4736 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),Z5545,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6556 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2850 u63 63),(R Z7589 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4852 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z5700,Z1369,Z1369⟩,⟨Z2228,Z6818,Z2228,Z2228⟩,⟨Z3104,(R Z7765 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z644,Z4991,Z644,Z644⟩,⟨Z1609,(R (R Z5822 u63 63) u127 127),Z1609,Z1609⟩,⟨(R u62 Z2368 62),(R Z6993 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3424⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5292,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6160,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u82 Z2596 82),(R Z7290 u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4771 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,(R (R Z5586 u63 63) u127 127),Z1184,Z1184⟩,⟨Z2054,Z6672,Z2054,Z2054⟩,⟨(R Z2900 u64 64),(R Z7630 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4870 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,Z5726,Z1393,Z1393⟩,⟨Z2259,(R Z6847 u28 28),Z2259,Z2259⟩,⟨(R u126 Z3197 126),(R Z7809 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z666,Z5022,Z666,Z666⟩,⟨(R u1 Z1666 1),Z5855,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z7055,Z2423,Z2423⟩,Z3498⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5426,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1846 99),Z6248,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u20 Z2670 20),Z7392,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3750⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4810 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1228,(R (R Z5631 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u121 Z2128 121),(R Z6729 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7696 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1495 u94 94),Z5759,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2291 u76 76),(R Z6879 u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3320,(R (R Z7846 u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z710 7),Z5227,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5980,Z1735,Z1735⟩,⟨Z2454,(R Z7143 u116 116),Z2454,Z2454⟩,Z3572⟩,⟨⟨Z1051,Z5475,Z1051,Z1051⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6340 u80 80),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u20 Z2686 20),(R (R Z7452 u28 28) u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4832 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1277 121),Z5667,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u122 122),(R Z6782 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3032 57),(R Z7738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z606,(R (R Z4965 u63 63) u127 127),Z606,Z606⟩,⟨(R Z1577 u63 63),(R (R Z5787 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2339,(R Z6899 u116 116),Z2339,Z2339⟩,Z3372⟩,⟨⟨Z774,Z5262,Z774,Z774⟩,⟨Z1758,Z6052,Z1758,Z1758⟩,⟨(R u57 Z2509 57),(R Z7198 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R u82 Z1103 82),(R (R Z5508 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1960,Z6472,Z1960,Z1960⟩,⟨(R u62 Z2786 62),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4740 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6572,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7594 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4857 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R (R Z5707 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u99 Z2235 99),Z6828,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7771 u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z650 u69 69),Z5002,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5831 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3430⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5301,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6184,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2620,(R Z7303 u80 80),Z2620,Z2620⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R (R Z4775 u12 12) u76 76),Z141,Z141⟩,⟨(R u20 Z1193 20),Z5602,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2086 57),(R Z6704 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7648 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z436,(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),Z436,Z436⟩,⟨(R u90 Z1433 90),Z5733,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2269,Z6853,Z2269,Z2269⟩,⟨(R u126 Z3207 126),(R Z7813 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z677,Z5030,Z677,Z677⟩,⟨(R u65 Z1695 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,(R Z7073 u80 80),Z2429,Z2429⟩,Z3509⟩,⟨⟨(R u20 Z976 20),Z5437,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6272,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2674,(R (R Z7413 u28 28) u80 80),Z2674,Z2674⟩,Z3758⟩⟩,⟨⟨⟨Z289,(R (R Z4816 u12 12) u76 76),Z289,Z289⟩,⟨Z1232,Z5641,Z1232,Z1232⟩,⟨Z2157,Z6737,Z2157,Z2157⟩,⟨(R u121 Z2960 121),Z7708,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u62 Z1504 62),Z5765,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3326,(R Z7852 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5234 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5996,Z1743,Z1743⟩,⟨Z2472,(R Z7158 u104 104),Z2472,Z2472⟩,Z3594⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5485,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R Z7458 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4838 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),Z5678,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,(R (R Z6791 u80 80) u116 116),Z2189,Z2189⟩,⟨(R u121 Z3047 121),(R (R Z7743 u28 28) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z621 u5 5),Z4973,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1581,Z5796,Z1581,Z1581⟩,⟨Z2346,Z6928,Z2346,Z2346⟩,Z3378⟩,⟨⟨(R Z783 u12 12),(R (R Z5267 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,Z6068,Z1762,Z1762⟩,⟨(R u121 Z2541 121),(R Z7238 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩,⟨⟨(R u82 Z1109 82),Z5516,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1972 u104 104),Z6492,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2792 62),(R Z7485 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1126 u94 94),Z5534,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z6516 u104 104),Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R Z7576 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4844 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,Z5691,Z1352,Z1352⟩,⟨(R u99 Z2217 99),Z6810,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3069 u127 127),(R (R Z7757 u28 28) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z629,Z4983,Z629,Z629⟩,⟨Z1591,(R (R Z5806 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u62 Z2356 62),Z6960,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3386⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5274,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u99 Z1796 99),Z6104,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2560,(R Z7253 u28 28),Z2560,Z2560⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4745 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),Z5567,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R Z6596 u116 116),Z2041,Z2041⟩,⟨Z2881,(R Z7607 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4862 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z5714,Z1384,Z1384⟩,⟨Z2245,(R Z6837 u116 116),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7789 u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z655,(R (R Z5011 u63 63) u127 127),Z655,Z655⟩,⟨Z1650,(R (R Z5842 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u126 Z2393 126),Z7023,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3452⟩,⟨⟨(R u20 Z919 20),(R (R Z5311 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1832,Z6212,Z1832,Z1832⟩,⟨Z2657,(R Z7358 u28 28),Z2657,Z2657⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4782 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1206,Z5610,Z1206,Z1206⟩,⟨(R u121 Z2115 121),(R Z6716 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7683 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4884 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1469 u61 61),(R (R Z5742 u63 63) u127 127),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2276,(R Z6861 u116 116),Z2276,Z2276⟩,⟨(R u126 Z3304 126),Z7837,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5046 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z5930,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z7096,Z2440,Z2440⟩,Z3524⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z5459,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u53 Z1885 53),(R Z6300 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u20 Z2679 20),(R (R Z7439 u80 80) u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3763⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1250 57),(R (R Z5651 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2166,Z6760,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7729,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z538,Z4929,Z538,Z538⟩,⟨(R u62 Z1520 62),Z5772,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2318 u61 61),(R Z6891 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3341⟩,⟨⟨(R u71 Z742 71),(R (R Z5246 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,Z6020,Z1751,Z1751⟩,⟨Z2486,(R Z7168 u116 116),Z2486,Z2486⟩,Z3610⟩,⟨⟨Z1078,(R (R Z5493 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1939,(R Z6432 u104 104),Z1939,Z1939⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7465 u80 80),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z6536 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u53 Z2826 53),Z7585,(R u53 Z2826 53),(R u53 Z2826 53)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4849 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1360,Z5696,Z1360,Z1360⟩,⟨(R u99 Z2223 99),Z6815,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7762 u28 28) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z637,Z4988,Z637,Z637⟩,⟨(R Z1604 u127 127),(R (R Z5816 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2364 62),(R Z6980 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3413⟩,⟨⟨(R u65 Z853 65),Z5285,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1803 99),Z6124,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2585 u18 18),(R Z7267 u104 104),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,Z6660,Z2047,Z2047⟩,⟨Z2894,(R (R Z7625 u104 104) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,Z5719,Z1390,Z1390⟩,⟨Z2253,(R Z6844 u28 28),Z2253,Z2253⟩,⟨(R u62 Z3193 62),Z7804,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5851 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2402,Z7033,Z2402,Z2402⟩,Z3471⟩,⟨⟨Z958,Z5421,Z958,Z958⟩,⟨Z1836,Z6232,Z1836,Z1836⟩,⟨Z2667,(R Z7375 u116 116),Z2667,Z2667⟩,Z3737⟩⟩,⟨⟨⟨Z259,(R (R Z4802 u12 12) u76 76),Z259,Z259⟩,⟨Z1222,Z5618,Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z6723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7691 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z484,(R (R Z4889 u12 12) u76 76),Z484,Z484⟩,⟨Z1485,Z5754,Z1485,Z1485⟩,⟨Z2285,(R (R Z6876 u104 104) u116 116),Z2285,Z2285⟩,⟨Z3317,(R Z7843 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5056 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1726,Z5964,Z1726,Z1726⟩,⟨(R Z2451 u127 127),Z7119,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3531⟩,⟨⟨(R u53 Z1032 53),Z5468,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1899,(R Z6316 u80 80),Z1899,Z1899⟩,⟨Z2683,(R (R Z7445 u28 28) u80 80),Z2683,Z2683⟩,Z3780⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4829 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5662 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2177,(R Z6774 u104 104),Z2177,Z2177⟩,⟨(R u57 Z3020 57),(R Z7735 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4936 u63 63) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1555,(R (R Z5778 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2332,(R Z6896 u104 104),Z2332,Z2332⟩,Z3355⟩,⟨⟨(R u71 Z749 71),Z5258,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z6036,Z1755,Z1755⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7173 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3615⟩,⟨⟨(R Z1098 u18 18),Z5500,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1955,Z6452,Z1955,Z1955⟩,⟨(R u62 (R u53 Z2780 53) 62),(R (R Z7477 u80 80) u116 116),(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4737 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),Z5546,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z6560 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2857,(R Z7591 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4853 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R (R Z5701 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u99 Z2230 99),(R Z6824 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3107,(R (R Z7766 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z646 u69 69),Z4992,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1614,Z5825,Z1614,Z1614⟩,⟨(R u126 Z2377 126),(R Z6995 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3425⟩,⟨⟨(R u82 Z897 82),Z5296,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6168,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u82 Z2605 82),(R Z7292 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3707⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4772 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z1187 20),Z5587,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2055,(R Z6680 u104 104),Z2055,Z2055⟩,⟨(R Z2904 u64 64),(R Z7632 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4871 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),Z5729,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2264 u12 12),Z6848,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3198 126),(R (R Z7810 u104 104) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z667,Z5023,Z667,Z667⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5856 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2425 u63 63),Z7059,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3501⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5428,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1848 99),Z6252,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2671,(R Z7393 u116 116),Z2671,Z2671⟩,Z3754⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1229 u84 84),Z5633,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2131,Z6732,Z2131,Z2131⟩,⟨(R u121 Z2957 121),Z7699,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R (R Z4895 u12 12) u76 76),Z493,Z493⟩,⟨(R Z1496 u94 94),(R (R Z5760 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2292 u76 76),(R Z6881 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3321,(R (R Z7848 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),Z5229,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,Z5984,Z1738,Z1738⟩,⟨Z2459,Z7146,Z2459,Z2459⟩,Z3574⟩,⟨⟨Z1054,Z5478,Z1054,Z1054⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z6344 u80 80) u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u53 Z2722 53),(R Z7455 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4835 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z5670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u122 122),(R (R Z6783 u28 28) u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3033 57),(R (R Z7739 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4966,Z609,Z609⟩,⟨(R Z1578 u63 63),(R (R Z5788 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2342,Z6900,Z2342,Z2342⟩,Z3373⟩,⟨⟨(R Z779 u12 12),Z5263,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1759,Z6056,Z1759,Z1759⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7200 u80 80) u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3620⟩,⟨⟨Z1105,Z5509,Z1105,Z1105⟩,⟨Z1968,(R Z6476 u104 104),Z1968,Z1968⟩,⟨(R u62 Z2787 62),(R (R Z7482 u80 80) u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4741 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),(R (R Z5558 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7595 u28 28) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,Z5709,Z1376,Z1376⟩,⟨Z2238,(R Z6829 u28 28),Z2238,Z2238⟩,⟨(R Z3120 u122 122),(R Z7774 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z651 u69 69),Z5004,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5835,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z7005,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩,⟨⟨(R u82 Z909 82),(R (R Z5302 u63 63) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1818,Z6188,Z1818,Z1818⟩,⟨Z2635,(R (R Z7305 u80 80) u116 116),Z2635,Z2635⟩,Z3713⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4776 u12 12) u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z1195 20),Z5603,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2089 57),Z6708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2926 u116 116),(R (R Z7650 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z440,(R (R Z4876 u12 12) u76 76),Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),Z5735,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2270,(R Z6854 u116 116),Z2270,Z2270⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7815 u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z683,(R (R Z5035 u63 63) u127 127),Z683,Z683⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5866,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2431,(R (R Z7077 u80 80) u104 104),Z2431,Z2431⟩,Z3512⟩,⟨⟨(R u20 Z977 20),(R (R Z5442 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,(R Z6276 u104 104),Z1871,Z1871⟩,⟨(R u20 Z2675 20),(R Z7414 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3759⟩⟩,⟨⟨⟨Z290,(R (R Z4818 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1233 u84 84),(R (R Z5642 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2159,Z6739,Z2159,Z2159⟩,⟨(R u121 Z2961 121),(R Z7710 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u62 Z1509 62),(R (R Z5767 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2299,(R Z6886 u80 80),Z2299,Z2299⟩,Z3328⟩,⟨⟨(R u7 Z720 7),Z5241,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z6000,Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z7160,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3595⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z5487 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1925,(R Z6409 u28 28),Z1925,Z1925⟩,⟨(R u53 Z2735 53),(R (R Z7459 u80 80) u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4839 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5679 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2196,Z6806,Z2196,Z2196⟩,⟨(R u121 Z3048 121),(R Z7744 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z623 u5 5),Z4976,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1582,Z5799,Z1582,Z1582⟩,⟨Z2347,(R Z6933 u80 80),Z2347,Z2347⟩,Z3380⟩,⟨⟨Z811,Z5268,Z811,Z811⟩,⟨Z1763,Z6080,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z7239,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩,⟨⟨(R u82 Z1114 82),Z5518,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1973 u104 104),(R Z6496 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2809 126),(R (R Z7486 u80 80) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,Z5535,Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z6524,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z7578 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4846 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1353,(R (R Z5692 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u99 Z2220 99),Z6812,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3071,(R (R Z7759 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z631,Z4984,Z631,Z631⟩,⟨(R Z1601 u127 127),(R (R Z5810 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2358 62),(R Z6961 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3388⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5276 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u99 Z1797 99),Z6108,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2581,(R (R Z7255 u28 28) u116 116),Z2581,Z2581⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z5569,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z6600,Z2042,Z2042⟩,⟨Z2884,Z7608,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4863 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,Z5715,Z1387,Z1387⟩,⟨Z2247,(R Z6839 u28 28),Z2247,Z2247⟩,⟨(R u62 Z3189 62),Z7791,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z657,Z5012,Z657,Z657⟩,⟨(R (R Z1653 u80 80) u94 94),Z5844,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2394 126),(R Z7025 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨(R u20 Z922 20),(R (R Z5312 u63 63) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1833,(R Z6216 u104 104),Z1833,Z1833⟩,⟨(R u99 Z2658 99),(R (R Z7360 u28 28) u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1210,Z5611,Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z6718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),(R Z7685 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,(R (R Z4886 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1470 u61 61),(R (R Z5746 u63 63) u127 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2279,(R Z6869 u104 104),Z2279,Z2279⟩,⟨(R u126 Z3305 126),(R Z7838 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5049,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1712,Z5950,Z1712,Z1712⟩,⟨(R Z2448 u127 127),(R Z7097 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3527⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R Z5463 u63 63) u127 127),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u53 Z1888 53),(R Z6304 u80 80),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2680,(R (R Z7442 u80 80) u116 116),Z2680,Z2680⟩,Z3775⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4826 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5652 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2171,(R Z6762 u116 116),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7730 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4931,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1521 u26 26),(R (R Z5773 u63 63) u127 127),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2320 u61 61),Z6892,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3351⟩,⟨⟨(R u71 Z745 71),Z5250,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z6024 u116 116),Z1752,Z1752⟩,⟨(R Z2501 u104 104),Z7169,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3611⟩,⟨⟨Z1079,Z5494,Z1079,Z1079⟩,⟨Z1945,Z6440,Z1945,Z1945⟩,⟨Z2772,(R (R Z7466 u80 80) u116 116),Z2772,Z2772⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z5543,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z6548 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u53 Z2828 53),(R Z7586 u116 116),(R u53 Z2828 53),(R u53 Z2828 53)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4850 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R Z5697 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2224 99),(R Z6816 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7763 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z638,Z4989,Z638,Z638⟩,⟨(R Z1605 u127 127),Z5817,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2365 62),Z6983,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3415⟩,⟨⟨(R u65 Z854 65),Z5286,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1805 99),Z6136,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2586 u18 18),(R Z7270 u116 116),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4769 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z6664,Z2052,Z2052⟩,⟨Z2897,Z7627,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4868 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5724 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2254,(R Z6845 u28 28),Z2254,Z2254⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7806 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z664,(R (R Z5020 u63 63) u127 127),Z664,Z664⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5852 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2403,(R Z7034 u116 116),Z2403,Z2403⟩,Z3472⟩,⟨⟨Z961,Z5423,Z961,Z961⟩,⟨Z1837,(R Z6236 u80 80),Z1837,Z1837⟩,⟨Z2668,Z7384,Z2668,Z2668⟩,Z3738⟩⟩,⟨⟨⟨Z267,(R (R Z4804 u12 12) u76 76),Z267,Z267⟩,⟨Z1223,(R (R Z5624 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2954 121),(R Z7693 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4891 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1487,Z5755,Z1487,Z1487⟩,⟨Z2289,(R Z6877 u104 104),Z2289,Z2289⟩,⟨Z3318,(R (R Z7844 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R Z5221 u63 63) u127 127),Z705,Z705⟩,⟨Z1729,Z5968,Z1729,Z1729⟩,⟨(R Z2452 u127 127),(R Z7126 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3534⟩,⟨⟨(R u53 Z1038 53),Z5470,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1902,(R Z6328 u80 80),Z1902,Z1902⟩,⟨(R u20 Z2684 20),(R (R Z7449 u28 28) u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4830 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z5663,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R Z6777 u116 116),Z2180,Z2180⟩,⟨(R u57 Z3021 57),(R (R Z7736 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u67 67),Z4955,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1558,(R (R Z5782 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2334,Z6897,Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u71 Z751 71),Z5260,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,Z6040,Z1756,Z1756⟩,⟨(R (R Z2506 u80 80) u104 104),Z7179,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3616⟩,⟨⟨Z1100,(R (R Z5502 u63 63) u127 127),Z1100,Z1100⟩,⟨Z1956,(R Z6456 u28 28),Z1956,Z1956⟩,⟨(R u62 (R u53 Z2781 53) 62),(R (R Z7479 u80 80) u104 104),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4738 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1146 7),Z5548,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R Z6564 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,(R (R Z7592 u28 28) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4854 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5705,Z1373,Z1373⟩,⟨(R u99 Z2232 99),Z6825,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3116,(R Z7767 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z647 u69 69),Z4995,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1620,(R (R Z5827 u63 63) u127 127),Z1620,Z1620⟩,⟨(R u126 Z2380 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3427⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5297 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6172,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7294 u80 80),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4773 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1189 20),(R (R Z5597 u63 63) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2056,(R (R Z6684 u104 104) u116 116),Z2056,Z2056⟩,⟨Z2908,(R Z7633 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4873 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R (R Z5731 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2267 u12 12),(R Z6851 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3201 126),(R Z7811 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z669,(R (R Z5028 u63 63) u127 127),Z669,Z669⟩,⟨(R u65 Z1692 65),Z5860,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u63 63),Z7064,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3503⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5430 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1853 99),(R Z6256 u28 28),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2672,Z7394,Z2672,Z2672⟩,Z3756⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4813 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z1230 u84 84),Z5636,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2136,(R Z6733 u80 80),Z2136,Z2136⟩,⟨(R u121 Z2958 121),Z7702,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1497 u94 94),Z5761,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2293 u76 76),(R Z6883 u116 116),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3322,(R Z7849 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),Z5230,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z5988,Z1740,Z1740⟩,⟨Z2461,(R Z7147 u104 104),Z2461,Z2461⟩,Z3589⟩,⟨⟨Z1060,(R (R Z5480 u63 63) u127 127),Z1060,Z1060⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6348 u80 80),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u53 Z2723 53),(R (R Z7456 u80 80) u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4836 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R (R Z5671 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),(R Z6784 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3034 57),(R Z7740 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z618,Z4968,Z618,Z618⟩,⟨(R Z1579 u63 63),Z5793,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2344,Z6919,Z2344,Z2344⟩,Z3375⟩,⟨⟨(R Z780 u12 12),Z5265,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1760,Z6060,Z1760,Z1760⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7217 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3633⟩,⟨⟨Z1106,Z5513,Z1106,Z1106⟩,⟨Z1969,Z6484,Z1969,Z1969⟩,⟨(R u62 Z2789 62),(R Z7483 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4742 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),Z5559,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,(R Z6584 u104 104),Z2033,Z2033⟩,⟨(R Z2876 u127 127),(R Z7596 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4859 u12 12) u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1378,Z5710,Z1378,Z1378⟩,⟨Z2242,Z6830,Z2242,Z2242⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7785 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z652,Z5005,Z652,Z652⟩,⟨Z1637,(R (R Z5836 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u126 Z2388 126),(R Z7007 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5304,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1829,Z6192,Z1829,Z1829⟩,⟨(R u99 Z2651 99),(R Z7322 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4777 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1197,(R (R Z5607 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u57 Z2095 57),(R Z6712 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7654,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4881 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1447,(R (R Z5737 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2271,Z6857,Z2271,Z2271⟩,⟨(R u126 Z3301 126),(R Z7817 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z685,Z5036,Z685,Z685⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5867 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2432,(R Z7078 u80 80),Z2432,Z2432⟩,Z3515⟩,⟨⟨(R u20 Z980 20),(R (R Z5453 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1876,Z6284,Z1876,Z1876⟩,⟨(R u20 Z2676 20),(R (R Z7418 u80 80) u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3760⟩⟩,⟨⟨⟨Z291,(R (R Z4819 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1234 u84 84),Z5644,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2160,(R Z6746 u116 116),Z2160,Z2160⟩,⟨(R u121 Z2962 121),(R Z7723 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u3 3),Z4923,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u62 Z1510 62),Z5768,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2308,Z6888,Z2308,Z2308⟩,Z3333⟩,⟨⟨(R u7 Z722 7),Z5242,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6008,Z1746,Z1746⟩,⟨(R Z2477 u64 64),(R Z7164 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3599⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5488,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1928,(R Z6412 u28 28),Z1928,Z1928⟩,⟨(R u53 Z2738 53),(R Z7460 u80 80),(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4840 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5680,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2210 u35 35),Z6807,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u121 Z3058 121),(R (R Z7746 u28 28) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z625 u5 5),Z4977,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1584,Z5800,Z1584,Z1584⟩,⟨Z2348,(R Z6937 u80 80),Z2348,Z2348⟩,Z3382⟩,⟨⟨(R u1 Z823 1),Z5269,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R Z6084 u104 104),Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z7245,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨(R u82 Z1115 82),(R (R Z5520 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1974 u104 104),Z6497,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2812 126),(R (R Z7488 u80 80) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36242 ok36242)
