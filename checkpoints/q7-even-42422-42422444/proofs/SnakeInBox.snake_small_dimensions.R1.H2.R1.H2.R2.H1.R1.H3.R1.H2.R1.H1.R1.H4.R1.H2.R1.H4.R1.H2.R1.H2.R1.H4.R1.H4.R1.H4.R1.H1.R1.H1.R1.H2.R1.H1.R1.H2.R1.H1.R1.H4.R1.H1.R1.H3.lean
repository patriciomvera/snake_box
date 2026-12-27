import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 100063074762776) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 1008906379606097974) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062977070777794724) (lf 5903633724897170210836) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 1035927981061849222) (lf 6863008536317934354460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 8265123241897275113548) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941677) (lf 7305658333195195957270) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 917515) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 12214337590) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916741) (lf 8191020976244990836744) (lf 14295916741) (lf 14295916741)) (node (lf 1693419988264583272) (lf 7453232291282698944544) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261025489527668744) (lf 116557292945492) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816351084699) (lf 16643981424) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909938719) (lf 828744804203675660) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522841) (lf 999903582290165802) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 1117004865827602456) (lf 123705863954589) (lf 123705863954589)) (node (lf 1908935) (lf 918836586081779770) (lf 1908935) (lf 1908935)) (node (lf 131407143526599) (lf 7674566191972782178324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 196615) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 918820090991345692) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 116555749441620) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946257) (lf 1044936278686892054) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 855771899257683976) (lf 2040033) (lf 2040033)) (node (lf 1941725) (lf 936853186835775520) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 9060614230) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844126878) (lf 981879282807078956) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332555735073) (lf 8191048000041778364428) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 108864403341382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 1035951066443415576) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 954875276826345536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642343) (lf 909831588266197012) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253963) (lf 10469212171) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 9150503880653881835548) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 8486511200076538052698) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 8781587010278994346006) (lf 974947) (lf 974947))) (node (node (lf 83418980732527781374738436) (lf 100063074762759) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1396180759362191382) (lf 123158993305676) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999920078253867162) (lf 104465953783816) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 1044939578161299492) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 136348502524016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 9150539918246993887276) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 828755799320117260) (lf 17248821409) (lf 17248821409)) (node (lf 3195187) (lf 999913478834339920) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 125354795368476) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162629) (lf 119854284357696) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040681643) (lf 855771900197208086) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433735) (lf 13691314252) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 909815093511405600) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 8191147086930162090010) (lf 958549) (lf 958549))) (node (node (lf 84022336846697872777953286) (lf 9060401216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 917590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 6051198665889813790732) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 999903582021730342) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489035404) (lf 12482723864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543875) (lf 7527109351664846848054) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 882809989965053964) (lf 1859747) (lf 1859747)) (node (lf 3506497) (lf 1044957172092174430) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548869) (lf 3490125) (lf 548869) (lf 548869)) (node (lf 35736342749209) (lf 981886979388424216) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821735768159698950) (lf 102260353269818) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 7305586274501646270484) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8264961085922410414108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 9150566957436944203852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 828755799991205910) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 16644137080) (lf 14026940557) (lf 14026940557)) (node (lf 11879694480) (lf 119858981978166) (lf 11879694480) (lf 11879694480)) (node (lf 14295802005) (lf 828744803935240200) (lf 14295802005) (lf 14295802005)) (node (lf 16712130745) (lf 855780696961450016) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590831888008332066826) (lf 1008922873824018516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 819749697698054188) (lf 102816283967642) (lf 102816283967642)) (node (lf 105784551419033653416149022) (lf 7453160222693544607756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 999900284157935664) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 123156108132508) (lf 116555749425176) (lf 123156108132508) (lf 123156108132508)) (node (lf 1908933) (lf 8486457139288823463994) (lf 1908933) (lf 1908933)) (node (lf 135805726941351) (lf 855774099086278676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 94560952975371) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 1008892084880932892) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 9150611997831264501844) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 999903580947988502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 94565516541959) (lf 14161191059) (lf 14161191059)) (node (lf 12416606357) (lf 13690830912) (lf 12416606357) (lf 12416606357)) (node (lf 12765570287955625001034) (lf 8560009900915381501960) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 25636552798) (lf 8560226086891635212320) (lf 25636552798) (lf 25636552798))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 1286173) (lf 1286173)) (node (lf 175926223011888) (lf 94565516705836) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401323032608) (lf 828750301761896460) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 127556101013608) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 125351842578456) (lf 15235080355) (lf 15235080355)) (node (lf 13758980291) (lf 1035940071326974016) (lf 13758980291) (lf 13758980291)) (node (lf 1621361844068098150) (lf 7453367392674450538516) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 647199) (lf 837755301926486044) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 954848890426392604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078771728) (lf 1026940569324912730) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811059) (lf 7453205266386399789082) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 102258876825611) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 1044936277747367944) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8781442903887011250214) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682651) (lf 85766202163224) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 8265123224305089069100) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 8191120057635816423436) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 1071978769453793374) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 6715389547731715719196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 1117015860944044096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857723052202) (lf 8560009908611962896406) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695919) (lf 1138774) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 100067101294636) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 111063426048074) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 936853186433122330) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 7516717067) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 126458467762266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 828743704692031500) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 7674737338654227218470) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 704536) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 981884780365217846) (lf 14295867589) (lf 14295867589)) (node (lf 59930162274341) (lf 999903580276899852) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 8560289158177139441734) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 35736342732817) (lf 119852807749656) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035941177349128326) (lf 1035930175722225722) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 8559964871516177481748) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 7527109337371195686940) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 7305703369191469744150) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 94562295316491) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 12214730806) (lf 3959840803) (lf 3959840803)) (node (lf 47834326425623) (lf 7674521149379438624776) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712016057) (lf 8781442900588476366880) (lf 16712016057) (lf 16712016057))) (node (node (lf 102815008792731) (lf 116557293158484) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575917) (lf 8264979109117012951084) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926708908190) (lf 5903651734897633214476) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 891817191635730480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 126450683002904) (lf 2617548835) (lf 2617548835)) (node (lf 1712265) (lf 1116994970223034426) (lf 1712265) (lf 1712265)) (node (lf 9076870068535266394278) (lf 8191102047635353419796) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 5771558919) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 1116978477548437532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 1117012562409111638) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 8191237156723686408214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 100059853537291) (lf 12013756563) (lf 12013756563)) (node (lf 12349489300) (lf 15033172032) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287405265141786) (lf 7305658325498614562824) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 855775199671664676) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521691) (lf 119856096477274) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187618913386528) (lf 8043699245025388494892) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 17248821471) (lf 855774098549407756) (lf 17248821471) (lf 17248821471)) (node (lf 3309867) (lf 1071964475802632260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 981901273039798336) (lf 14698504387) (lf 14698504387)) (node (lf 16712016101) (lf 6125012669280108625942) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187975) (lf 11543085067) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 8265123215508996046876) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1035953266137808996) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 6494019610548032061466) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 102260353220619) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669463) (lf 125358553464916) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 7453367386077380771848) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 909828290939273254) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 981870486713761816) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021443) (lf 8412724198492798189612) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 7453277316283856453644) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 1044942878441013316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 7822194192156302082076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 8265096220299510841420) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 855774099220496406) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 15033171975) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 828739306377019400) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974903) (lf 8781587012478017601562) (lf 974903) (lf 974903))) (node (node (lf 819742003734659206) (lf 1008918473160097803) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 8781587019075087368230) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 15435874328) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 8265060179407863906358) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076771388835266596) (lf 8560181039900245147660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 136347495432216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277897) (lf 918836584336949306) (lf 13356277897) (lf 13356277897)) (node (lf 131407277777095) (lf 828750302298767380) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 9059893259) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 8264979100320919928860) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 1035940071998275660) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 891813891356016662) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 954857684640038923) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 116560715481146) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 828747002958528520) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 761917) (lf 999900283084193824) (lf 761917) (lf 761917))) (node (node (lf 120409073885339) (lf 123154362794070) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 9150422824656682041388) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610177917086) (lf 828747003226963980) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277089) (lf 1044939578966605872) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 1026940568519524376) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 1008908578629353530) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8560081965106489327636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 7516389387) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 8265060165114212745244) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 125351842578518) (lf 16040845519) (lf 16040845519)) (node (lf 13577312604388730732592) (lf 7674755344256643710998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46730922074131) (lf 100061329932299) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 16643981376) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 8560036922513145774088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 104465954013220) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521685) (lf 123152819290123) (lf 51129505521685) (lf 51129505521685)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 15101304993) (lf 7453232280287582666764) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 1044943977549987910) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 1315106069726666756) (lf 116558702215196) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 59928820162635) (lf 125351037157440) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960171) (lf 7674539171474529533974) (lf 16040960171) (lf 16040960171))) (node (node (lf 1302667) (lf 12483387450) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 9150566931048665137180) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 909808496441638932) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 8191120065332397817882) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 1116994971229945914) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 14630469718) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 8560226073697495678984) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 85769423388696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512599404548) (lf 1026915280557473836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892579) (lf 909828289194442764) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 1044946176975896650) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 8412490002516081475612) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 1008918473160179788) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 6494001593950499291158) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 15301959780) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 125355869110316) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879316) (lf 6493920521460625080328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130743) (lf 7674584212968361459744) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 112157702848519) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 15301738596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001951) (lf 8781316788803793485836) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 882809991978319914) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 918828887084204056) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1026920777310191670) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062977070778040516) (lf 8560199054298754662412) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 102258876825624) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 1026920778115612726) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 6124994653782087483412) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 1035927981531652230) (lf 819740898383806492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 8412697194487219961932) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 7674593214670058078230) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940489) (lf 1138800) (lf 9731940489) (lf 9731940489)) (node (lf 11879694508) (lf 112162400469046) (lf 11879694508) (lf 11879694508)) (node (lf 14295916693) (lf 8559955857719852957704) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583272) (lf 7674593220167616217120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 116554004594699) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 6863008545114027376684) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376087631) (lf 855766401967898636) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 104465954111536) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 981901273039798296) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630345) (lf 9150503897146556252218) (lf 1630345) (lf 1630345)) (node (lf 131407143526567) (lf 8191075026037589147668) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 1105944) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 954848888547180572) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1117009263874195540) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946225) (lf 1071957876451164182) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 1008900883859898412) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 16644833492) (lf 7305631303900850290696) (lf 16644833492) (lf 16644833492)) (node (lf 17181802716) (lf 999903581619077152) (lf 17181802716) (lf 17181802716))) (node (node (lf 8043618172539944263818) (lf 7516897291) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015575691422) (lf 1008900880973955116) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457348688) (lf 8559982881516640485388) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 111063426596938) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 123152819290136) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 112155958018112) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 936853186030469140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385035) (lf 10470121500) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 8043735265026314502172) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 1008926170815397978) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 6125039693076896153626) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 100064618741814) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091763) (lf 125358016593996) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 891813890416492552) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 10469212184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624729795) (lf 981879282807259180) (lf 13624729795) (lf 13624729795)) (node (lf 141302345375905) (lf 855777397084340236) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359031) (lf 1044949475108126800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 126454307012636) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 1026943867054456896) (lf 44535388872717) (lf 44535388872717)) (node (lf 15235375275) (lf 7305631311597431685142) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695879) (lf 14228185172) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 8486529180390187106332) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 101166210785318) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 909828290133966874) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 5771886603) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 16643981398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 6124985642184786214924) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 1044939578295517222) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 524312) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 7822257256844736544822) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 891817189219811340) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 1071978769856446558) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 53330676293663) (lf 1008908577555300376) (lf 53330676293663) (lf 53330676293663)) (node (lf 13893165251) (lf 981886979388473402) (lf 13893165251) (lf 13893165251)) (node (lf 56631493189671) (lf 7453160227091591118868) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 8486322014807327686684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 8412724216084984234060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 7305676347593705472022) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715081) (lf 819749699241558060) (lf 10805715081) (lf 10805715081)) (node (lf 11879678096) (lf 123157516910646) (lf 11879678096) (lf 11879678096)) (node (lf 121510330671253) (lf 855766401699463176) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018089) (lf 7674638256163890004000) (lf 17249018089) (lf 17249018089))) (node (node (lf 85232590957989897477251082) (lf 1026937272333533268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575931) (lf 837764092986343468) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195727) (lf 7674521151578461880332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 1044936280431722544) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 123156108132496) (lf 119852807929880) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613961) (lf 954865383100809274) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 828753600833699860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 102263641554968) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350157) (lf 1026906483658850332) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966989007) (lf 1026940568519524438) (lf 14966989007) (lf 14966989007)) (node (lf 62129722695761) (lf 1044939577221775382) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403111059) (lf 94565516541963) (lf 10403111059) (lf 10403111059)) (node (lf 12013838485) (lf 14227767360) (lf 12013838485) (lf 12013838485)) (node (lf 12765570287955625000986) (lf 6493992579054663139336) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 25636487262) (lf 8781587015776552484896) (lf 25636487262) (lf 25636487262))) (node (node (lf 18143888236565) (lf 1026940568519524363) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223011872) (lf 1116987273641459756) (lf 175926223011872) (lf 175926223011872)) (node (lf 15101321437) (lf 855771899526119436) (lf 15101321437) (lf 15101321437)) (node (lf 3326247) (lf 130854635896942) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 1117018059967332376) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 112157702848576) (lf 14698520779) (lf 14698520779)) (node (lf 136904835916005) (lf 7674728321559367811092) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647215) (lf 954848892238331932) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 981870486714236956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078755344) (lf 1035947768579670106) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 918836583665713163) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 14227783764) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 1071957875511640072) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 104465954029606) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 918820090991050776) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8412697176895033917484) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 8560054939110678544396) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 1071984267011932264) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 6862963500321660567580) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344827939107644646129676) (lf 125351842578496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 129757540335786) (lf 8781370837496880168982) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7600842271574581133446) (lf 14630838362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 102266124582956) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 114361960931408) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 1044939577490210842) (lf 8121147447) (lf 8121147447))) (node (node (lf 86871553228934) (lf 112155958018059) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 14630649946) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 855765302456254476) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 8191246172719034187814) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 14630469656) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 100063074844726) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280644) (lf 1044939576550686732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 8781650087062056714310) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3293521) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 125351036977176) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027382981) (lf 102262098100282) (lf 14027382981) (lf 14027382981)) (node (lf 128108608643271) (lf 855768601528057876) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 7822257242551085383708) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 8486529206778466173004) (lf 5436465227) (lf 5436465227)) (node (lf 7449927759) (lf 7674638250666331865110) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 918828887084204043) (lf 14027071633) (lf 14027071633)) (node (lf 11289668611578869858322) (lf 136351656640566) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 52232641372183) (lf 8191029983444245594120) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186360) (lf 104465953980448) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194837147) (lf 116555749425163) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575901) (lf 8412553061706957799468) (lf 4362575901) (lf 4362575901)) (node (lf 123160269373598) (lf 6125012663782550487052) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178785) (lf 909831590145245232) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 7516897304) (lf 2885984291) (lf 2885984291)) (node (lf 15638077577) (lf 8265123232001670463546) (lf 15638077577) (lf 15638077577)) (node (lf 8781695141208057757862) (lf 7453250299084138692628) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980976582794) (lf 9060401176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238057828838834188) (lf 7822338307344378200092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 1035951066443415638) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992464) (lf 7674737329858134196246) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 918834388602028086) (lf 14161240211) (lf 14161240211)) (node (lf 101167016476820) (lf 15301640256) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610379350171) (lf 7453232278088559411208) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 855777398694952996) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1117012563415990362) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8265060173910305767468) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 6272640659568023879692) (lf 15101321377) (lf 15101321377)) (node (lf 3391789) (lf 909835988728627270) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 1315075282931302404) (lf 102265050841116) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8043708269824413548682) (lf 1026937269984591936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093924) (lf 828747003898052630) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 11543863340) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 8412697168098940895260) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 1117018059967430756) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 828755800259641370) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 981886979388424203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 126458065109076) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 7674728314962298044424) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 936849888703545382) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 1008892084880637976) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 1008900882047959084) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 8781442889593360089100) (lf 1876195) (lf 1876195)) (node (lf 3506491) (lf 936857586895552582) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 774704903586414620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871749) (lf 8412670172889455689804) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194637) (lf 7305649325995941199894) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 11543429164) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 8781650062872800903194) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768341) (lf 1008918476045942860) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414163272303001642) (lf 15033303136) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 8560289140584953397286) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 917528) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 918834387058524214) (lf 15369543813) (lf 15369543813)) (node (lf 107598678076773038304034852) (lf 8781541968785162420236) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 112155958018072) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1712327) (lf 8043699252721969889338) (lf 1712327) (lf 1712327)) (node (lf 131407277777063) (lf 855771900062990356) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 1105931) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 8412553052910864777244) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 1117004865827897420) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 909828289865531414) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 94567060389932) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 12482953274) (lf 1466515) (lf 1466515)) (node (lf 1843413) (lf 6125039683181291503624) (lf 1843413) (lf 1843413)) (node (lf 1711431637323710524) (lf 1044936279357980704) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 120409073901723) (lf 123151745466379) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 918828887084367916) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 855768600991186956) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 8781541988576371720240) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 3422904355) (lf 119854284357656) (lf 3422904355) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 9150593969139103825978) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 104465953882132) (lf 1908841) (lf 1908841))) (node (node (lf 385041) (lf 9329049624) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 8412634117704157593628) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1117019159478976598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 8191264178321450680342) (lf 974965) (lf 974965))) (node (node (lf 46731190542357) (lf 1008906381149601846) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396146124410372118) (lf 116561923440716) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 882809991575666724) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477261) (lf 125351842578443) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 954857684774584364) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 8191102043237306908684) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 1071965575314260038) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 10469687324) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 1008926169741606976) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906463915) (lf 6125039690877872898070) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433739) (lf 1105984) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8412724189696705167388) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 909809595953266710) (lf 5839167571) (lf 5839167571)) (node (lf 135255098540210) (lf 8781415875692177211418) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47830836387863) (lf 112155286831115) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 15033172054) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 5534689831825006821388) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 882809991709884454) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084564) (lf 1116978477548142616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565911115702276) (lf 9150611975841031946284) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504007363) (lf 936849886958714892) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 999913479236993104) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 8486276978811053899804) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 1035940071327055948) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 828753600967917590) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 15436144742) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 126455380754476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308434414017740820) (lf 828743704423596040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781943) (lf 6494001599448057430048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261025489527685140) (lf 112159246647372) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911276715) (lf 136354743648356) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338127) (lf 6051207673089068548108) (lf 6510338127) (lf 6510338127)) (node (lf 3408153) (lf 891817191233077290) (lf 3408153) (lf 3408153))) (node (node (lf 12819095707) (lf 1008900880973791256) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1116992771199778870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070778040484) (lf 8781587004781436207116) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 918836583665713176) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 918836583665762362) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 6493929535256949604372) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 7527091322972686172188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 8486484170782192386124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 8191102048734865047574) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 16644104312) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 116560447045686) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 6124994647185017716744) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161204) (lf 8191102054232423186464) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738724379) (lf 981901276059746388) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454618) (lf 819749694476828716) (lf 104466155454618) (lf 104466155454618)) (node (lf 6376054863) (lf 7231799293808627335180) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 88521290514576) (lf 1008922871206674456) (lf 88521290514576) (lf 88521290514576)) (node (lf 1712325) (lf 954865381355978810) (lf 1712325) (lf 1712325)) (node (lf 127008828350631) (lf 8560009907512451268628) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 196619) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 85767678853148) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 8486484175180238897236) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 891817189890899990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 1026915279751708683) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 12483166266) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7674566185375712411656) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 1044939577892864032) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043618171440365453450) (lf 136348502523990) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 1026915279751872556) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457348640) (lf 8781343810401557757964) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 114361961480272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 1117015860944044056) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 981896874993221696) (lf 13893214411) (lf 13893214411)) (node (lf 13282196226605860044900) (lf 999903580813770772) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 647179) (lf 774704900767711243) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 8265096193911231774748) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 9150593986731289870426) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974899) (lf 6272613645666841002010) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 100063074762763) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 126457528238156) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 936849886690279432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 774704900767711256) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 94565516886060) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005126304) (lf 7305676342096147333132) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408183) (lf 1071971072872398928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 10469900316) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140365) (lf 1035951066443415616) (lf 51132727140365) (lf 51132727140365)) (node (lf 130857723248842) (lf 7674566193072293806102) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433759) (lf 14227767307) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1026906484464451612) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 104465416757296) (lf 5839151123) (lf 5839151123)) (node (lf 991351) (lf 936849887898239002) (lf 991351) (lf 991351))) (node (node (lf 84023517546408279781031942) (lf 119852807749643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 123159932829786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 6272559594774731063308) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 1071961176059789350) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 13690830872) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 8264979114614571089974) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971973) (lf 909831587729326092) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 1071984267414585448) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 102262098051096) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503777987) (lf 1008908577555349562) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 7674521155976508391444) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 819740901605031964) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 8486511192379956658252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897071) (lf 8781415873493153955862) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 7231799291609604079624) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956185273) (lf 8191147090228696973344) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124077) (lf 7527109346167288709164) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195679) (lf 8559964867118130970636) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 1071957878195994672) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 123156108116112) (lf 123151745466392) (lf 123156108116112) (lf 123156108116112)) (node (lf 15637979273) (lf 1008908577555529786) (lf 15637979273) (lf 15637979273)) (node (lf 135805189808295) (lf 855775198597922836) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 4295163915) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124849165) (lf 1035913683047809052) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730831) (lf 1035947767908483158) (lf 16040730831) (lf 16040730831)) (node (lf 62129722695729) (lf 7453367393773962166294) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 12416491669) (lf 704576) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287955624935450) (lf 828753600028393480) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018081) (lf 8781695102167609573408) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 1035947770123173978) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187618913386528) (lf 7822338316140471222316) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025212113) (lf 7453205258689818394636) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 891820490707484740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 136347495825432) (lf 15235113123) (lf 15235113123)) (node (lf 13893198019) (lf 1117004865827602496) (lf 13893198019) (lf 13893198019)) (node (lf 15638257893) (lf 8191246162823429537812) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590002182) (lf 85770967367708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 1008892084881113116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 1026943867859796064) (lf 14027448525) (lf 14027448525)) (node (lf 13651122103079349665842) (lf 7305658335394219212826) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670533) (lf 954865381221548043) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 936853185225162760) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 882806693175001126) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 954848888546885656) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 8486484153190006341676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806307) (lf 828759097855049740) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 891820491110137924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 774704902110019612) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323595) (lf 136347495825472) (lf 130306155323595) (lf 130306155323595)) (node (lf 130857051963562) (lf 6125057705276382412822) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187857) (lf 14630469643) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 11543248940) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 8191291202118238208026) (lf 974951) (lf 974951))) (node (node (lf 100065692762246) (lf 981896874993221643) (lf 100065692762246) (lf 100065692762246)) (node (lf 16711622839) (lf 136354072559706) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 7231790286609372577804) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 8191264187117543702566) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 15033171992) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 7822338321638029361206) (lf 13758931077) (lf 13758931077)) (node (lf 107598678076773038304280612) (lf 1071961174314958860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 8781695128555888640080) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 35736342700049) (lf 126450682822680) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630405) (lf 1116994970222854202) (lf 1630405) (lf 1630405)) (node (lf 128108608643239) (lf 6125039689778361270292) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550774955) (lf 837755298369716252) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 1026932872743518284) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 8560081966206000955414) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027202705) (lf 918828891312324652) (lf 14027202705) (lf 14027202705)) (node (lf 1499315) (lf 12482773050) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248672326) (lf 8559964864919107715080) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 893021) (lf 891813892027105312) (lf 893021) (lf 893021))) (node (node (lf 102814874558611) (lf 1117009264881107028) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 8486340038001930223660) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926708908190) (lf 6272586616372495335436) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 936853187909517360) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 136347495612440) (lf 2886000675) (lf 2886000675)) (node (lf 1908873) (lf 8412697184591615311930) (lf 1908873) (lf 1908873)) (node (lf 9076843046387410583718) (lf 855780696156143636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980775231620) (lf 5771558923) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307602444) (lf 918820091662532636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 123152819290198) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488510992432) (lf 8191246163922941165590) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11946721428) (lf 15435874368) (lf 11946721428) (lf 11946721428)) (node (lf 121510733373595) (lf 7674593206973476683784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 855780697229885476) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1026943867054456843) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8412634126500250615852) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 828753600296828940) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 936857586492899398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 10469507100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 119852807929920) (lf 1679437) (lf 1679437)) (node (lf 16040960227) (lf 7305604289999667413014) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8486484144393913319452) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 666609718516678668) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 855777398023864346) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1026922976333217803) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 14227996756) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321741) (lf 8191246156226359771144) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1026906483658555416) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021381) (lf 9150593961442522431532) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 104465953816588) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 1044943977952641094) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 7674584207470803320854) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 15033171979) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 119858310889516) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 7453115184498247565320) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 6125057710773940551712) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 1026932874555457612) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414163272303001626) (lf 136354475212896) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510338139) (lf 8191020978444014092300) (lf 6510338139) (lf 6510338139)) (node (lf 3277079) (lf 8781650069469870669862) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 16643981336) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 8043735279319965663286) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7674755338759085572108) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 1026932871938015256) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15638077639) (lf 8265060181606887161914) (lf 15638077639) (lf 15638077639)) (node (lf 135805324288199) (lf 7305631310497920057364) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136398098442) (lf 136348502523915) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 837755300114546716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1026937269984608340) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 936849887629803542) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 94563771711499) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (node (lf 16711950549) (lf 6493974564656153624584) (lf 16711950549) (lf 16711950549)) (node (lf 2105581) (lf 1071957877122252832) (lf 2105581) (lf 2105581))) (node (node (lf 120409073868947) (lf 125351037157387) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192430) (lf 954857684640202796) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690051105) (lf 7453178237092054122508) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195173) (lf 8560289146082511536176) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 1117012562409111576) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 1026922977138868282) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454243941) (lf 999900282278887444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 136348502523928) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 8486421093999130017820) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 136347495825494) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 8191291199919214952470) (lf 958547) (lf 958547))) (node (node (lf 46730922074117) (lf 1008906378532012043) (lf 46730922074117) (lf 46730922074117)) (node (lf 1396180759362289702) (lf 13690912844) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120410684874907) (lf 855780695350837256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 891817190830424100) (lf 3449251) (lf 3449251))) (node (node (lf 51129505521677) (lf 1117018060974129252) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 8043735273822407524396) (lf 13624713411) (lf 13624713411)) (node (lf 17248821457) (lf 8560036924712169029644) (lf 17248821457) (lf 17248821457)) (node (lf 3244337) (lf 1044946176573243466) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 119857237147676) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1026940568519524416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878283) (lf 6493974572352735019030) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695883) (lf 524299) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 765696606900404250) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 855780696558796826) (lf 991349) (lf 991349))) (node (node (lf 47832447000599) (lf 116557292929088) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 15301640278) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241755165) (lf 5682263784414951669772) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 891817190964641830) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084556) (lf 11543085080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931139) (lf 1116987273641852972) (lf 13758931139) (lf 13758931139)) (node (lf 15504007331) (lf 999900281742016524) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 1044949475510779984) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188963496839159814) (lf 3375485) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 819750800901554310) (lf 774704905331245084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 112157702930508) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941733) (lf 855775198732140566) (lf 1941733) (lf 1941733))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 11543642156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974726246480931749908) (lf 7453151213295266594824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136356019617974) (lf 828753601639006240) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1261021641035644936) (lf 112157702848523) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911276699) (lf 15435956326) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338079) (lf 6124994649384040972300) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 909831589742592042) (lf 3424537) (lf 3424537))) (node (node (lf 14966579355) (lf 1026915279751708696) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 8412697182392592056374) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 8781695091172493295628) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 102260353220632) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736550504854511622) (lf 954865381221597242) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029942616103) (lf 828744804740546580) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 981896876469731404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 8560036930209727168534) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 16643981323) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 12214517814) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832803989) (lf 6493929528659879837704) (lf 14832803989) (lf 14832803989)) (node (lf 17249018103) (lf 8781397864592202580000) (lf 17249018103) (lf 17249018103))) (node (node (lf 85231410240267290920763402) (lf 981901273039798283) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 819749695953223724) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376054815) (lf 7305586270103599759372) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 936849889374634032) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 1008894837821505680) (lf 1026937269984591896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027366537) (lf 8043735281518988918842) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941383) (lf 8781370836397368541204) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 1138712) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538124898317) (lf 981870486714056732) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448523) (lf 981901274516242516) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 936853186164686870) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 1026915282369413164) (lf 12013707411) (lf 12013707411)) (node (lf 12416606373) (lf 136351925076026) (lf 12416606373) (lf 12416606373)) (node (lf 52232909840411) (lf 8191075019440519381000) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636552814) (lf 1071961175657136160) (lf 25636552814) (lf 25636552814))) (node (node (lf 8043618172539877081226) (lf 1008926169741606923) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221944865) (lf 1035922479140831276) (lf 35738221944865) (lf 35738221944865)) (node (lf 1585320401457250336) (lf 6272613637970259607564) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 122058542874718) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 1035953265466703896) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1008918473160097856) (lf 120410282221763) (lf 120410282221763)) (node (lf 1621357445551800420) (lf 1044939577087557652) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 385055) (lf 819740903148535836) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 8486457122796149047324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 8486529214475047567450) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 811091) (lf 855771900465643546) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 1116992772206690358) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 13691125836) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 999900281473581064) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 855780697364103206) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 837755296490422296) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 1116987273641639980) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 1044957171689521246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 136349911810076) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162573) (lf 123152819290176) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723248810) (lf 8191075027137100775446) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695903) (lf 1106006) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1116978477548830748) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 12752191605) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 909831588668850202) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 123151745286155) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 125358956118106) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 6493920523659648335884) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7453376409769309945894) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 14227767320) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 100061330014262) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 936853185493598220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 8781587036667273412678) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 5771886616) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 1026922976333267002) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798918) (lf 8191029990041315360788) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 11745468587) (lf 837755296893321244) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 1008918474234003532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 828759098526138390) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940553) (lf 837764092583575563) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 7305586267904576503816) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018041) (lf 8560081971703559094304) (lf 17249018041) (lf 17249018041))) (node (node (lf 87421711769747) (lf 1035944471588290644) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124061) (lf 8043618180232095678508) (lf 4094124061) (lf 4094124061)) (node (lf 123160269373646) (lf 8781325796003048243212) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490077) (lf 882809992380973104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 125351037157400) (lf 1335331) (lf 1335331)) (node (lf 1908945) (lf 102262098280506) (lf 1908945) (lf 1908945)) (node (lf 9076870068535266394310) (lf 7305658332095684329492) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7526974222789667537028) (lf 116557292929048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 85769423683612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 119854284357718) (lf 13893198023) (lf 13893198023)) (node (lf 62129722499121) (lf 7674728322658879438870) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161207443) (lf 100064618348598) (lf 14161207443) (lf 14161207443)) (node (lf 12349489316) (lf 14630469696) (lf 12349489316) (lf 12349489316)) (node (lf 12765561280206010400794) (lf 7231871349203642138632) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249009888) (lf 828753601907441700) (lf 17249009888) (lf 17249009888))) (node (node (lf 33537319477275) (lf 119854284357643) (lf 33537319477275) (lf 33537319477275)) (node (lf 175926222913568) (lf 918828887755554860) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321425) (lf 8781370831999322030092) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 1044942878038360132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 94568469331996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698537163) (lf 116554004594752) (lf 14698537163) (lf 14698537163)) (node (lf 16712016103) (lf 7674755343157132083220) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 1026906483659030556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206735) (lf 1117015860944175200) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 8191102050933888303130) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 102263641784378) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 1044939576282251272) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 891813892429758502) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 85767678558232) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 981879284283686956) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 855780695619272716) (lf 6913024067) (lf 6913024067)) (node (lf 3440955) (lf 936856487383924804) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 7527046286976412385308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 14630871130) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 112161729380396) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 6124949611188743929864) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 8560226083593100328986) (lf 974935) (lf 974935))) (node (node (lf 100066162565254) (lf 981896878281670732) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644513974) (lf 125359358771296) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 8191291208715307974694) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 15301640216) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 8043699250522946633782) (lf 15369674949) (lf 15369674949)) (node (lf 107598678058756990325784612) (lf 7453376395475658784780) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 8781695136252470034526) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 7516717080) (lf 53330676293657) (lf 53330676293657)) (node (lf 15637995717) (lf 7822338323837052616762) (lf 15637995717) (lf 15637995717)) (node (lf 135805726957799) (lf 6493974571253223391252) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 8043618171436002656284) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 9150611993433217990732) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143398363182) (lf 104465953898518) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7674638256168252833928) (lf 954857688062918700) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532083) (lf 112162668904506) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 8781325793804024987656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 892989) (lf 936849888300892192) (lf 892989) (lf 892989))) (node (node (lf 120407060603027) (lf 119852807929867) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 837764096207568940) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269275294) (lf 6493947545257412608012) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244321) (lf 999903582692818992) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 1008926169741606936) (lf 3422871587) (lf 3422871587)) (node (lf 1044949476048404616) (lf 981886980865081402) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266164902) (lf 7453277320681902964756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 139275) (lf 123151744958475) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 8043699236229295472668) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1117015860944044118) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510795824) (lf 8560181045397803286550) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 100064618528822) (lf 1220629) (lf 1220629)) (node (lf 12349374612) (lf 917568) (lf 12349374612) (lf 12349374612)) (node (lf 122610245066955) (lf 8191102041038283653128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 8191147092427720228900) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477269) (lf 1026943869671735392) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033730115) (lf 918828889500385324) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 7305658327697637818380) (lf 15101305041) (lf 15101305041)) (node (lf 3506477) (lf 999907981276201030) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069256880132) (lf 112160655638556) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921925) (lf 123151745466432) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960203) (lf 7453178242589612261398) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695889) (lf 12482723851) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 981870488190664732) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1071933684980760588) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 7674611231267590848538) (lf 1859763) (lf 1859763))) (node (node (lf 47830433718291) (lf 102262098051083) (lf 47830433718291) (lf 47830433718291)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 7674755336560062316552) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 1044936279760633894) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1035913683047514136) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868503918561476612) (lf 8486529189186280128556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789603) (lf 882806691430170636) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 1071965575716913222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059360931) (lf 8264916049926136627228) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793849485) (lf 954875278705459276) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 8560027923010472411158) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 15301640203) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 123156845821996) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879364) (lf 7674476113383164837896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130791) (lf 6493992592248802672672) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 1035940073541779532) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414163272302936090) (lf 126459138850916) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510338135) (lf 8559955859918876213260) (lf 6510338135) (lf 6510338135)) (node (lf 3293463) (lf 855780697632538666) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 94562295316504) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 8412670160794827784246) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 8191264172823892541452) (lf 128108474179749) (lf 128108474179749)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 112157702848536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027382921) (lf 8486421110491804434490) (lf 14027382921) (lf 14027382921)) (node (lf 128108608413863) (lf 7453205263087864905748) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 85770966892568) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1035944469373567060) (lf 7449731147) (lf 7449731147)) (node (lf 62129856946281) (lf 999900282413105174) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 981879282806915083) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (node (lf 2040021) (lf 828750301493461000) (lf 2040021) (lf 2040021)) (node (lf 2105565) (lf 909831589071503392) (lf 2105565) (lf 2105565))) (node (node (lf 6862900449933387776138) (lf 126452897726550) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844192414) (lf 94563771875372) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332689952801) (lf 7674539165976971395084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 107764891713604) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 1026943867054456856) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500821782538) (lf 1116994970223247418) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66527500755045) (lf 882809990501924884) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 90119) (lf 10470088732) (lf 90119) (lf 90119)) (node (lf 130303739125901) (lf 918820093407363100) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 8412724223781565628506) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 8560226081394077073430) (lf 958515) (lf 958515))) (node (node (lf 10182728842672787832836) (lf 1035927978913873974) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1396180759362289686) (lf 119860458373196) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 999920078253867210) (lf 8560081958509419560968) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3482023) (lf 936853187104210980) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 1117019160485757030) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161584323) (lf 8412670155297269645356) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 8781397853597086302220) (lf 15101206689) (lf 15101206689)) (node (lf 3309873) (lf 1071967774337515594) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 123155772080156) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140421) (lf 1035947767908483136) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040878251) (lf 828750302432985110) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302663) (lf 1138752) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1008892085954936860) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 909811794976522266) (lf 5704933443) (lf 5704933443)) (node (lf 958565) (lf 7674638252865355120666) (lf 958565) (lf 958565))) (node (node (lf 47832447049751) (lf 116553870213131) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 15435874390) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 5903624713299868942348) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 936853187238428710) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 12214255640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295802051) (lf 837769590544482358) (lf 14295802051) (lf 14295802051)) (node (lf 1859779) (lf 1071957875780075532) (lf 1859779) (lf 1859779)) (node (lf 3473729) (lf 1071971073275052112) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 79174032212100) (lf 79174032212100)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1117004865827684428) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 7231871356900223533078) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 917511) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 136350985551916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308438262509764628) (lf 7674512142180183867400) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2039929) (lf 7305658338692754096160) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527685128) (lf 1117004866834595916) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 6272568601973985820684) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 936853187506864170) (lf 3490073) (lf 3490073))) (node (node (lf 12819095703) (lf 94565516541976) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 981884781841825846) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062975421309026468) (lf 5682272796012252938260) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p33642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1102861d0c30199428616c90a0a293045486447fd90f61ff2864c08f05be03aa3aec063019a1d7443c874700f2001c85147f3819a43240b14761819a1d743b0887910d21d1c3f98403001201e28a3c06f05c203aa8a2c59b0991450e4478724a283035c184513f8bc609a289ec03901351cde07c849b0e6d44ee24980630772101289cc063080944de07c84a10c121cda899d133019944d640584c6a2671d843a580788ecf1d9c066513180c605dc0b1512f81a6039418250298b3e40a2896c74b101d1cde0318736a2571d7406650a3a14609c2433c88110ce1b32893c063224d1ef63a587bca25303dc03ec06300f9449e01e8074a24b05dc07b82d5002143462cf899aa163018c01f80768f53167c264401180c6434441987a904de004400390b0a1a3018c3a7877721a1430e8618272a16f005c06690b70e69448e09183308f6320cc3d8512180da08040b547eb90d21faa3fcc7d70ff11cee39d80cc8ebf1d7c0665029819a1324814875ca23f00ec03180f7035601dc3b4c769027d44768758218a17b08f485e511b80c603bc04b807722331d2c3ab51178a96138c2b9852aa12f01bc84b511583f6444e17183a08513021c14450ff8dba43fa888c38b0751443e44787cd91021f323e4c06b009a1f22843c06b210d443640a87d70eb5442e083910985820c0286fc08b020e0b0486f510790de1f72882c25106691c0e381871b10da220443f510381a6037c86747058dba1c123a0c741103d425e1709096a20341542d250ff8dca1c0a87ec88f10572204415486f90e221ba3b2c765019943ee413883f112943e636e86e50e0b1c1426e854d10da13e440cc8811031421e08690ce8f970ea484387caa1ef1bbc2bb8728a1eb07ec1d250f38c7e4062878c30f06e9426e082909a8ed31da443d8748a1df12b407550ed89721652853c06d03fe429a3d7c28b019a42dc3d747ad90f21eb23d2c8690f4943ae3cb874b90d21d2a03fc10300fd43a603280cd21920592873c88d0f95439608985bf04551eee3d787bb05f51d5643d8754a13f427c17d50e391161ca280ec6dd211e222e38d901d111543868058842a1bf015405650d5810e019c11a90d505161e8c863c87b0f5d430e86387a48f43019c86a473b8eba21e43a947398ff2033439d87668e671e843d487330e721d1c3fb90c2a1bb1d840664737819a1d743b087330e6e1d1c3f990c3a18601e286dc8690fe543663d488330fed435e2588598a1ab08d413850d38772144c20450d180ea00140b047bb90f61eea867c04d00fd433604890cb894e03aa862d0c501991dce4348772a1931dcc863c8690ec143163b1904702c11efe39c87bea1870024202509b8116074484d476f90f21dba860c065007a03dc0bb90bf80ea4276066909d0e8d42f6176806f068e09f23c4c8590f1142b685687a0a17707ac0b050b990f21e823c2c87b0f091fbe43c87eea16f21ec3af50b58f26086a859c0fd0432033484e8792834702340d147a7824605a23bac77510b21e9a858c16100ea42be3b790ad90f21d1a3cac795215721ec3b450a98e721ea2853c34902d142960838304a1471ea406687390ec9069e04681a6a14308d413741a78256069a84fc0cd0f72427643c875ca137014c056509980de0bb484bc23d04f9218603782ed047a09fa39fc73f10c142563728727201a1c023e4c10b00fd0e7e04681a6873b0e7c072839c8e871d0c3e44249848e092436d47418e8221d2849c557041e1692848c0a1091d1d1643587451116423e37287288e7b21bc39e87dd0751423618a8330a0fb080c83e83a0a1171c641d55089848200d2843c7450fb142162d286e109b620ec40d84f8a10708fc02a8268a1031bc4394507f8fb21f0e44687c2a0fb03a42cb507b84060e8a83cc5a320ef20644408838a0eb1b7438250738ac61c8a838c15d067d206e438881a8eff1d043bf506f80b209a2836c82f107e1f4a835c8171053223441450698e7a1f1c19f50678ad20772411c88d1045419637a906382ba145a830c2e90539417e2b5868307ea121282ec67f0ac6112c242505b8e4a1acc445888d10bd416638090578b46415643788711075414e378833ca0a31b8426d84f6a09f01ac086807ea09b159c11445b5878616d2825c0d301ae1652824c7f5208f21643ba46138c26187436d5045862e0cba821c0dd01c600d2820c6710dbe17cc423c71b108e21c444142418482090c36d503f897203aa81ec12909e140ee2b3848aa07307dc2c85037821640d6035807ea067048c0a9422d8ace123a114c22d01a608a2818c6870e4540be0888308a05b1314815c7ef205321e440545bb85ca1a722dac091095e114a2d6c5c30b761c8a2c9c5b50b5a1c8a2c7c59301ce163a813c71b075221fc44087daa04b099c12f8034a04715bc39150218a52407e38d8829203b223443e501b848a0a7280cc6dd0e0617b480bc86d108b220442250158d0e159c39150138c563fda26ac1290266076a267c4cf09aa03aa808c6dd0dca18d431c863b0d121c0c807c727201b21ac805c88d1115402636e86e90e09401e09981a0a00b1b5436886350c5e0bbc13e50038dba1bac382500187260e545d44fff955e0e4453e4ffd89d213ac01a4ffb861e3fe61c583729fef091417382849feb152c2b98ff389c614a27f8c2f90cea0aba380c6dd0e01) (ReplayFast.packedGroup 6 0x2ba91fc7550fe148f61dc923b880a48e68a68078a44712d40f892230a72088c2c8504983ee044c8a9488980ca144c444904902c92206020806501e248dc440876f0ea548de0da8096a46b00fc919c0f900f148c62ec8664a45f15a40f0522d807e1014915d14d00ed48a602580aea44f07e4095819ea44b1a1c24652238a72401a910c6a50c0a1a5a90fc131062e067a90ec12503e207140cf521b84d20c64198521981ea0114231809aa36319f48d85217833e068c099853e8f770a8411987baa42b07d4115521383fe05aa908c2030b2d483e08a8304a2f717848bd520d8b5e482e2558596a41300c409381290822188631086270db5481e2928598a40b022c0ef52038ada1c8a900c12322410f1e1e383c50db516b684d81d1058616b2856d0ad04e116b62d6822888ff0b0c23f51ff89ba14a28fec573043547ee1189127215a09ba8fcc315065d47de08a8308a3eb12d420851f3892e20fa8f8c06d03fe03aa8f7c107061147b601c8076a3d700e4231807723d3446404c51e7840205c28f2c67f0cd5478e83f83a8a3c319fc81151df803a40d28eec5d30bf1476e2a58734a3b30b94182515b80da456a8ebc0e504494756171902ea3a70b6c86e51d18ad61c8a8e7c3a1239b0e8c8e5c31d0711472612882cca38f0b8c184515585c6080c8aa51c5840640fa8e1c69d2383176433551bf876a100a8dec69723771f5c3d5517d83fe01b48be51b98ab21c6a8dbc271002a10128dac4b9233946ce16a86070d4e1a5a81fc2f1207d46c62e9866aa35f176431a51ad83fe46ae091816aa35343ac10d51a788c602626fccdef0c1237e28d2c71106dd434e869875688fb035406983a083af04240eb847d015d468e1208268a3430024201519f8a26059285ac83f216944d641f9134a33b0bc434e519b877610428ccc3170711465e1a4919583fe05ba8c9c371030d46463a58078a31f013c81a518d876a101223fc47f0161462e34082c8a3131f8c38d518785e212dc07547bb85a61eec14551858ce221528c1c0b10ade076a8c0c80b098945fe33f8722a2c3211c2f85157825a0cc28a5c76f217544f61b8839aa2731d2c03e5137821211ec05851318e3644ae3f183aaa24b0f041df86daa23f015416284830161446e0f6883ea1b301dc85790baa1ab0bc41d150d38f3e094a867c04d2069430e43f883d0b450da60bb90ba86c30d843698368a1834364202473b81061cea851c0672145413603390c28e6f022439b500185aa44da39cc49b0e711cce03487329fff079c8604ff181f613123d4c4970f512236044914a911312748694887823a447a442c0832235220e2b7904c9103079c8b0487d80e2455a43dc1e7226121e60f3912490e3125489c4869810644f2431c2d921a901e6031807880f7018c03d407780c601da2f7c6df0bdd17c636f85f0830f02140c3426f80ce09ba04dc08301350a2e043828a831302140c4418d810a0632202c0690809025e0418096887b022421e440380d2100a204c0690811101e0348406831702140c5427580ce09d2138c06704e109ce033827282cb01940b2416380ca058a0b0c06502c110ee044843a887f022421f40998106026204ec083013913ee37084fa89ff1b8427f44fd8dc213f227cc6e109f11106044844089ef1b8427b485da0023ffa42dc3911fe117ce36f85f28bd71b7c2f545ed8dbe17b242cc06d219d209643888248f8f21c43e3477d90e21df242ac88110f9201644088048f6722043d9478d91021e32427c869109d1e7e434879e8ed721a43b5483f90f244aa398c8790e611fee43c88548fcb21e43fd47e38fca1f8a3eac7e50fa91e463f287908f031f943c0483d907e20f2417c83f105d209e41f8826903f20fc40f4809907e20223c7c83f0f1d2136431884c900f218c403484990c62122366c88d0d991f5e3eb885c90a71f5c42948358fae20d240ac7d710291fb63eb87ec906720cc42d4851906621423ccc8590f310c4e43d8312802f21ec00b47e990f61fa23cec87b0f391c6e444871a90ff221c38d487d90fe1c6a432c87d0e351f06442871a8e6b220c38d46cd90ca1b32189c7c10625005e39a80168e631cc400b407581ee018c03a50a180ce428285dc12100ca42ea830c08f20c1114e0488452816b022c05a40b1811602c2809c06f202509f6037827c850b01bc142428180de0a0213fc06f04fd0a0e0378282853b023c14e501b811e406a0b8c06d02e102be04580ae815b022c05640b3811602ca0b5c06d02d5401e0469006834302340d0419f811a067a0d2c08d03493fde0378ff6a2fb0bc4877511d8f2e086203ad11d00e91e9e03687a6a2f7177c01a5179824605b6036816ca2ef1cbc39147b590c61ed28bac1f302df01b40b7416980da07cc0b451738d0e0b228b8c687090945be2df8228a2db16e42e08722a2d707dc2d98226882301c420851698b6607dc2cb516781ae165a8b2c68105952f0e2bb8bc290031f5c400478390f21e0a8b1c08301e60aa40218096a2c3046c0b98160a2bf02340fe9154a2bb108c317515b83e603aa8acc23d04d11d8e2df8226819b1d8c066407f809601ac03f5037809e40da827c04f209d455e08a84a901d5455608a9153895603aa39dc73b0135454617283088edb04fc42c876ca29f1aa4263514d8fde1d1a39cc06301121ce489d514b8772)) (q (ReplayFast.packedGroup 6 0x18347e453ef80e201bc37b91aea7db038406f806f00da0d8437c8367063a0e829f5c3a927d31f8c44b53e78aca06640ed492f9276085c49753d7a7ae4192706c17702f238329f2c999042e25824c4c0e101a20c22180c2b7060125764578989042e25729f1c07100da01ac74c8d4302ee3c529f0c8a311ce057446a53df8d0a098c953832ea7bb01bc036831506cd4f6e036806b1d3a35140bb8f16a7b3174431a53d7904620da9eac74d0fea100c0048076a7a71984331862e8e671ccc13853d1a0fe0eaa9e7c6d50db2093a9e6c31d07094f2e0fc816aa79308c49e3c2dd04e14f162629191a322203a9e1c7eb0ffd4f0607380d704554efe34c85d90c5d4ef623a93bb877a114a9dcc2d701e643729dbc539073d4ed6124827ca76702b481180b0a763149c0c653af80ca07bc3b253ad87961b6a9d5c0d1019e0ef402d8034a75314ec2da53a780b614241fd53a583964aca9a5d34b0d2d4e8e10b93a1a4ca43fa9cfc81b0fb94e761119392a73701b40b5802901d54e66037827f005603aa9cbc86d108a17aa9cac6e70e014e4e2b485c4a72307d496e52b58aa64ad29c7c721271b07740ed805301614e2e225848ca6eb17449ba53899012212a9c3c71f0e3a111424553858636052419a53838a9615d429453818d0e02ac165537f87c20fcc01a40b580ae02d28e0c091011e47029bec2f30d6942b68568078a6f71b742ab924ca6f3205c41185169bff04ec6ff53778ab604ec95f53758c9a17e29b9c091011a15942a14d85a6e6362c22b8d84a6e7116c22e8eaea6e30b6441f536f82ba3a7a9b6c0dd01b2024404686d10b2e151a9b5c6d906614da696f85a4a6a7159c9a95367a0161c9a9a9c091011619fc9a95365903e13da9b1c55924994d862b7848aa6bf037406d8091011e1c7499549758cf625d29aec69d0cd94d6e3448726a6b321549abc86d21fd4d56048808f23614d4e268848a924f024404786772362249a997c08b011e1a1499753518116023c8b2534f811602342b6814f03bd4d367bb82a91b854d2e4198764a49b493439a5349854a0a846e7534781ba0364048808d0b2e150a9a2cdb105463cd29a1c735268321bc93a49758122023c33c8974a67f137427c533b812202342b0933a9bff37fc6ad81ad1c0141c637a9070a67b00a400d8152a677139c2a2533982aa0cfa99bc6110db54cd63e0873f0d654cce3e088490bd54cc616580db019e0c2291ec49b24794cbe13182cca65b037406d8091011e4cae8e18668a653222c39346b78f821cfc35b4975a36225d298fc6d7066941a632189029c37022c0468e139c36384a3a1c6eb0e85386e98f8e1b036636aa763d0691121384e7098ec68e870cfc83a874310ed4c9e2ba852aa64b00e403b911910d14c8e3a084f8a64306d40d58d9ea4ef49dc39a52a5a54a13da381c6dd0e05384e70981b51b354c7e0d581ad1ad54c76173824504fd4c6e1709314a633015c05853178496093436d5315847a09fa989c59701a6135a988c06704621cc2987c11106011fce09087f2a61b022424e883ea61708c4129530986aa05c2983c45708c63792982c107057202c2981c1fb06fe067a980c6ed0e4d4bfe08892fd83ea03aa239c56708e61c8a97dc11125f307dc075513f853e44fa97bc23f05394bd633892c0a02f190c2f990170e014bce1c883aaa5e3116c22b8d6ca5df0e4417c9026a5db1ad4975c73f10e548ae9158402a1fb43f429552e98cda19fc2295239822604146b94341892a48e4203433b86761b141a052e78072116c04c52e58a4e10ea0c3c1eb0242061a971c2e307454b8689684c6a5bf20f443f52dd811e0ba407552db8cfe199a96cc11b0242357296bc131073d4b56058868507f54b4e00b87488fe701943f952d180ba00d2967c5db259b1bec36d52cb85a608cc150828aa593128c302840485ff1aa417f52c783f204ac0b8430b86fe4182161c2c3020e02c2181c30b01aa0c0a962d003201a1ca2961c56f01560782603d00b0e492a4e5498393180d421638c9084a58317242f652bf89b613e295ec68b0e4d4ad626d92b4a57715dc87b92b98b4a4ade41e8894a56b43dc27c881b11214ace092819ea5630ba41d152af87160dda956c10909ad4aae3e0873f0d714aa608480b0a54f1b5c2ff52a5903e21fa951c72d0e454a862ba929f8a96169294ec19923314a6e40c88450bd61b1c27b52998ab20f4c23545318afe14c294bc4e70a194a561318334a5270c5c19a52918ac61b942e9844b0a7e199434485710e494a3e1fa85fea51b0c5c945c29507114a262b88540a50f174c33252858ac6112c29f52818aca4a02941c8390b454a060cc8540a4ff175c01a452d8aea14b293ec81f24f721d483a527989ba20b493bc81b09f149d63729074a4e70ba41d052718fd22032937c86d20e949b610b85a8a4d71304234c67308d149a62eb85d50069494e2ab9252a4cf139c29f524b8a9a492a932d1070755088e111822101d5498e4379002a4c3053c19a42b185f20ac292fc2950ccd4976417852ea4b70a541c15259852a495e18b8382a4ab022404184c108d1494e04280830726494610981c0a49f445c416924d90de41d21bcc30f06f1492e26e852ea1eb0ba41bf90f4a493019c3fb90db215243740068270a48f022424f883ea48b022c08280eaa487158c2a2524180ae) (ReplayFast.packedGroup 6 0x4e52a5fc3eb26e952f63458641212952ee0fc812b034141ae7fa906b28e952e632186b4a96f190c9ac54b38c961744a5953338b9218f43389332a4f349e4a5854b58dda1a2c39254b38dee18baa58c4dd270552be80590f6996715fc65954ad8aea355aa55d035086d52a62bf8fa6a94f040489a54a582761c12a51c0e5045552862d4949fa0aa43faa4ec74520e9526e2bb85a4933343dc95b8998a933402c9fb54978c9e18c2a4ac3eb0bfd524e1f6848ea9234994801548f87ee09942ff548d83e203aaa45c3f7091d52263048c06a90f19c438d54858dca4062a41c2df0611520643687009427083c50941bf842606fa9ead10f0e4d4f1607d93c4a58b1bc496252918cfe4a429cbc63f272d183e376860ea69303ec9ea5345a6924d129dcc08327710bfe08082fea62712ac989434181f60d02444c1ef111148862519220a41312dc904473981f61ce281fc08b207d50ce3409432a803010ca0053b183da4ec29c5c563271551fe01e930aa34f03d48d352ff85c64bfa91bc041246d14c627185308a5b152c29652558ce649528f5c0f523d51ea607f87a8910f05e4443488580722212a37c56528dd518e2b09462a8bb091ca2e543d892650f24aec1fd12b951f60fe94189d63170475854038082500a49dc56f127551ee172902ea8f307cc0b553cb82564f2a97ac63d25e951de10190d4a8eb154c95f447f821211fa434c0ef10d14a1e33e9286a76f07f49db54318c2a50c2493c67b124d075e02981d6a0370b9c80d54738a9615544b654718c1a1ccaa37c1990a8551b60cc946b8a821b641c454698972519e17580eaa8cb13042d147418e824022a31c1992881518611e827ca8bf0b84141545d868a0a02a2dc23d0501516633885eaa8af1b5c31a54558ba619f42fd52e9a5d2199aa29c0f90e65514636c8366a89f0c5c1c240b3821202ca399cd1f0e65165625c82030b292a4e549838b071e2a8aa26c38b071e2a92a25c54d0ab6156455b4a23944615444e654499492287c1e98a28a88f1bec2e8862ea88b043418453b782664eda81fc06b020640fa914c1032451510e11f8268a883139c2a052b383fa4acaa1fc5dd0069301e3728c06a87b0edc22b843aa8770e241d25439826614f41cf54378092179c1ec495d89622572853c12b214d0f2e33f85df089219921afc09100da0d7c1ab82490db60f2c01a543583fe0e8aa19c295059150c636786d504920b8413f542f80ae02b239dc3b5092a118c02292190e761d5c0ad90db080550b633b85eaa72f1b9c2e493970e0150ae2e48839106e211480585eb0c0a1c92a14c67720314f1e30693c68f3f15bc0f042558eae1e7c12a54278ad61432a12c1c7015d508e26c84f6a843153426e84f6a83f1c948069074a83b1cf487f52dfa5be16a2a0dc5250b21506629d81a0a82f16bc2cb5415867243d2a09c4f10db550461d885a9281f20f43f0540d8da21b641b5540b8b6608aaa04c1ef280f144c0b15405855250143ab879f261550161548096a4f70be41c883b0904f1ba428a882724f5500e0da80f101314dc69b887528b7b1b5428645b78b7a16dc39154018552026a9ffc7f10ffa10f29fec23104ad183e345860ea7f71d0487f53f98e0a238a9fbc68b26014fd607080df07454f9628988e6a79b08d485147a185b21e826abc74521fd33de6ab845d19ed4de60cc93cca67f153499f4c078e02301c435524786720dba11cc239046e1b3291dc5d10bf518de92387468c6718dc36786329f83079c6ad4ec383ce3b0a70ec1751c39349e372872492c3112c332495d8a76165249dc6870156123a497c3b908751fce0f587f291ab1584391446d91463fa4236871111aa236c06f80d1045624bc10b88f2925f01b472f815d11cd11b628f892f114625740ae896102ea05dc23684bd00e201ac21b83cf1276349c7f489349a4f136c27d8d13903220e44cc493b9fd224ea4ccc5530b4925764b088a3125e05d40bb846d097a01c403589990a3e10dc4c083cf0aa6169483b84fe925f258406f80d1114608ac23684bd00e201ac4978d1302f2147c21b895d079e4f9437a84db26f213ea689c0e301be01b46894d1f802a001c91d492f81be0344451822b01c601b44978d138b2e399a4b0c96100da01ac06f80e30b2e344a4b0c8a31a4e05744b089991f82347a693c0df01a208ac071806b27ea165c69353f5914624be7f4892ea7e700fc03b93ed87b21fa43a44cfb80da01ac67d536f8e8e1fbc201522d8ce24da27f7c93f11453fae893874704da20fa7f4c6f906da4f7270cc3b524591ef63de82fa9c0f1fa41eb4d1f81be034403582170456349a67dce071a3e33ec036806b02e6342268fc06d1c0e01ac68f4e079c3205dc0bc8e069c3338640ba8e5e8eeb09d43ba816499ff34440b98cfe9f83038c06f85969eeb158c8bf4f1982ee3c62680c06d00d6344c6808d269d63037c068822a9a0305cc680493f91e6085c46d446d9146037c07185971f8201b47ba846d27da4fbc49f936f133d11b606f80e30b2e228c7e08f750a3e01ac068807100da008c00c870f1fd2344c75a8ebd084a135c758803f0456399c07b8179247a383c75d815308da408a7f4c36d27c13dd607180e100e201bc301869d1ee73fa47b98f6b0c0a3dd27f4cfef1fd2181c7f54fef8c1218347f74fc18e2210bc7e053f19f6e))) (q (q (ReplayFast.packedGroup 6 0x57dab06c2030709582e0ca814503bd58269058542ac0f044411555b7832e56dab02c2df05ca199ab01c2df053958067c18dd505523ce2affc34b070957f63aa91a7808a469aafdc317066157e60fd839eabef0ef401a55f58236058aaf9c3c908a5484e1b3921306c551ae2e9946aa4f3152c93c55f18d124252af7c13f21562032acfc0d32b3d32ee3778cbaabdb0bb413f55ebaa6615123f9c5130fe557a636e9358abcf0e2c1d555e5871643c2af0d0252bae5782af1c6fb2baa1b6aaf0c145066130ee61d85771861577e1b395dd825e1b6aaedc5fb0dae17542eb83352bb3051401a55d786320c6c01a55d187ce5742aeac31f2ba956ee03780e12b7544de02b9136a8d751ac33355d5864200d2ae9c2ef04fd55a63729568a83f1b94a0f55d1829e572aae7c577196157361c58729221e0ddaae5d385066a0c6401a55c9829e0cdaae3c337066a0c541b755c581564d829eac38b27aa0dda515ca2b146e15fc51655c38aee15d45ac55c183aa1c8aadfcc0b0afe3022951c5692545049e09381290db52fee3728bfaa44b15bc91255bd8aca14faa35c68104c651aaaddc06d01be0e841b055b9813e0772adbc4ef0a8156d63398702a8d70b34164809f22a14e062ac9026a6c71b749b151cf8ba61a0414a8667270206642b2946b070e0bc410191cea70356d42e98681052a19ac0488667015615bca47938108920b34172825d061203440888035032a0772adac5d30d020a54333866b0966114c1de82630bfd56ce0cc854499771bb465d55b181aa034c1d155af8a9e560aacdc6ef2b35418e2bf9062ab5b136c5ac55ab8a9a15645f755a989ba136c62a54b78dbe52da831c4e320c5569e37790fb0e4956961b7832e97f71bbc3788bfaab4704dc27d55a18ffa203287ec6ef0afe138c87e8724ab3f035c2cc488b91164fda651c4dd09c6328aacec6b1213d50fe2ed943eaa1b543401a559ba01615fc394559983320e12acbc57f0e8952163219484ab2b1bbc0ae908121f743ec28b513581fe44d2927c183249d564e2a98b4ca68343dc9a08890ab231ecc3ed558fa21a131239ec64305f21cf2ac6d32321fd562e1b78330ab130dbc8225367a6ce217aabec36d2af9561e37095858a9a409aac1c6ef09c615fc87e8728ab032d042a78b64a5734ae4394557f82ba2ba2abec14f066146261c8918925e554ee1c8953aaaf70f3c2f855798aea15dc6574bc38aea2f0a515c5750aee28aaa8fc5752a3d55de95481dcaaeb102c1e65573829e0782269c391204d133626684d2aae30664a96556f878e1042ab6c2ef276955ae2b88d56aad3403c83a5567903e21d493a524f8dd2493aab2c12f02d94f5e9eb85a2aac7044c115956181ce135aaafc2f9165520b64168ff4aabb05cc2d246b785f20e4435b555b85f22cbaaacc575293b1b94a4e555786da4232aaac21726d1554e0a58267066941e683c9420aaa315dca5a554f80ae077aaa6c4e30ae64192aa5d37f0bf155261a38382a5630e249588384aa8f0be435a554587e617f2aa1caf705f22cc28a1c85522855466a8c92eb2729550625e85710b4554fe177827caa7b17442fe553b842e0ec282bd05720e954e60ed81df020a02c2a9bc5d125994c9e26e9326a91715bc34180a729154fee9fd84faaa6b12ac2218484aa6712c42cb5531864a0e0aa97c16b06c1493636e924caa5b1e541c2952b83ea076aa94c2df2149549e1c28387011e0c92a92c08d011e0e1a192c323064a00d2902c08d24092f9e83a86eb0dd22f9aa91c22b03b91e560ed81df020a08aa0a0c1410f2a086a941c57325063fd2a90c57729a6349aa8fc57718a94fae9f58726aa3b15fc693551ba5da43faa8cc68b0c821acaa5fc683297d545e9f594c2980f15dc6035515830614baa89c8550fb60ec2a88c577212520b6412882caa1f014c05641bf8aae06faa86c6fb0bba1b6aa85c57f0aea32daa84d509198a154457055098a96155c56c55078a962972a82caa70a962aa2a81d10120e954061e7850ca6871b749a154ff85220b32a7ec31d072e0e0aa7dd4fb1582155457054fb8aba155c64854f7a9ee15542ab8abaa9f3157452f54f79916157456d54f58ac2139c02e80590a1953ce652854f18e91cf639e8700a9e3415c87f53658cf22152425d365109553be2b481a1071142462b79090a9af535c38054ed8cee0f4c95254eb87a64a6a8e6c1a1239a0e1aa74c5131ae9539e42887f6a9cb15dc39250f38b921b9c879527fa95e21aa1fbc6010bf60fdc93f54e38df60d9a4ccc5771331508e1e79422a71314f436d52a58dc24a92235c46b271217c2a36c56528d94eb61e493ac98e3136427c4ac5a9c631c45598555158931c62ab855d18e1538e2ac85530ab62ae2a70c055015d3106620855d1545537e1099130a4a30bcc16447918f221f8c10983930712060c92883ad01260bcc16554dd89de06742a053978cee4e5a689c5771a2651d2895d12b112d47360d091cca9b70c741cc8382a9b30e0c0fd81a0908f211c2f64dd39bf6374c3588dfca9af21b44158ff4a9ab084c1068a3ea9a74adc2d14a1394262aaaa68c0e7074541562d290550e01533e374924ca99b0ba4a65c1fb07414a0e4159282a96f19c4a5b54c9805e0e7a269c4d301d5531e10294c5826e4b0aa61c6f10e4d530608981dca03f407c92553958c82) (ReplayFast.packedGroup 6 0x3e6c46948ef811602340ec80d9019e08ac2b4920491d318ec9af871326da036406e859901b60e8c47794a911d1472e047808d23953e6e045808f1eed3d267a486091f35515e369945690a7214c3d557119ac2179c6b6536d81220234368971126d95c4e2cb97118abe15129aec0dd01b60244047935cae1f06b410d570da1b61012b85c71d05954666047808d23310fde34183f6aaf71364363957b2d915c2634185f88b7b15ac1fa85bd251d399e7338e5eae0f0ae4171838903f603aaa82d5050aae154462d5705852a50ccb81c2cd020e02bab80d0452bf60164b7554b98ce252e2b7fc4b323395bf629d9038a02f19c480b514da29a01eab7dc7ef0fcd5be623d9240adef044416750b181f642c2b7ac23f2cf95bce3759642ade3190452456ef8d025bb62ec8666add70a5414d8268a4a30e2c7fd83a9050e4942b74c38b204d5b9e21c9230a1330bb484c96e584fa091c19755df824e00d2959c36306ce07fcaef816aa537490c959853e86a74a6ca4042498db618e41248352adc70a441c4435385da0d4c13e56e187220ea2b6fc68504c648eab6ec6850bf55b6e09b95c6ac8312e4b2056d9889651bab06c1fd2c195b5eae084830d0a4c62b6ac0f901fa040469256d38b3e0872b68c06301f20b4c06656cf8aea349a82cc6e90ae6416287dc4db0dde43dc2bb90faad9b06d402080f1012e19eca0141418236079c0a056338abe15a40d053c3876e10f49e183d88097012cb1952a980aa4aa27cec6532d7e3e721b9c30f06e54e269c48388ad9704940948540ad9315b4286505b8c7a1a2c376905aad8f3e843048f4aad8b0b54304969aa8e3128ca3853ed807e0edc22e93ed2d8703bc03c47cb8f963feab60c6e10ab62152b5fd6bf16f62e0431e8b7ea5d74bac35c56bfad7e2de43208b76ad7f18fc3218b7c84ab010c154825528015af601c8096ad7704840b156b98242062214bc69b052e199ab5bd31705395ad6258853b27755ace0fd837f242d5ac629281a0acdf0ee424d84049a0f08040b74cf9acde341c67c56af810e02146ca56ad88c6500ca1b8fcd8fda1d6a7adcf5b0c123cf42f38fccad571a0495149d795ba275c10b8aac9eb73cc42f38f5a85cf0914173827cad53518402796a781aa40d2b52c7952d4707cc0ed56a1821608aab4fc4af07861042b4ec60727921eac4298646ad37492420290a3801e283e00a90a2939f283c10b8213139d283e507820f15495a6617291410b755a5e33a8696ad2b129424c85a2acdb19f4b3656938e3a0b22b48c44b24855a3e1778282ad1b156c92647bd81f21ef403c529f8ae64a7ab45c493098d5a2609d84feab1b136cac656878dbe1c0c3608846ad0b053c846557d87260eaa449c3152af921364268892ad07114429f50e1a7ee438497a568184c62672b3fc38f10a94d6636e838f0aba4d62b3ec05d2bed4ab623792ac8e4b20e444785a30d4a1c92b28d65124e959ee2938eca9f7318343038fb8a8a70b54a294ec78de23b1c84050cb83e2023408990caacf3071c0f8819f004649128a7c101229d59de0e581a0a267018c89948d3811e022c16388d2a0c357ec8305631807604740d580f7031258c403b567588ae50da8a9c10f00d6080c8a9567389360ee4201424d853a0934332519f83de467ab38c109094e11bc057802108a559be0bc81771c0959b62e98666a8831584a204e678e2239a2711c7eb07b1383e2ec925e9a0301b46808e671c4605dc7074e6782ea05e4733566b8dde3b1c87b4275a15209d2b34d3e92bcd3c6674b85131f413a7e2aa885489cb046c27285169a8f3a7c78c8d46accf3eac3068fa0aae31594ab850c1894608c4860566588721992a32c55528c9598e0c29116a72b21d49ca56618d12507aa44c60d291143ae8758076acbf15dc45955038aa6540a975d2eb0e015976038806f1e9e144c7aa4d2982ea05cc694565b9a5a18346a1565981f203dc1d752d3a5a601e2991d3230e01595e187833cacab0c7492d56538ab24142b28c86d10324142b27c6fb27b9497e340925e837f0e4c0df5349892a4d2217fc2d705fd48960559224ab671594ad9548f8d0e523a947c683251d40fe101903ea80303cca00538b8cfe4e2a91bc0f1246d49562aa9254ab6f1594adb542b824651e2a02c0ef28091cee032873a9fd7019c7f5522d86460e0a915c6ed2855431636f922c89130194862448789121c8424350c18c1a43049e3487b82ee4d24823887b0026001491553658dbe4d92b26c5a3256e1ca2b25c6df10a959262a78734ac8f0c6c198564584a217cab21d2650e01590617292faac7f084c2ab85a4ac7b15d4840563b80ae016c0ec5523811a022ca915639811602442465637811a02442a25635893a149c4975633820602c2683c17902e6341ab18c7850e9132ee3728cbaac5f18a436d562d84060e82b15c6fb0c6957461fc95d0ac5349cc0fa81fb03b9589e06a94a2ab9f07c41cf4cc5aa16573c662562583ea0762a93c035032a549ab11d107075d1d162ba8744ac4315dc86155e184ce5782b0fc1c52c3b513c0fa92b0ac2707840ee81452c25586e18a92ce86a30d4436d5619850e585e0c18376a507152c941561587ce13a42865613811a00d2b08c1f508fa08aab07c08d011e0e22a64d4c905393dde9a28f771b860aa47995523819e0364a9155f78122)) (q (ReplayFast.packedGroup 6 0x15f426447fb805e07fc3fd577181f644cabb6c53725d100961228d65047a3584019802b004a0b6c6bc8013238a35d42898d6f0c565dae25b841080270b6c6bc82d31ace004c8fd523da47a180cb47574783fe05c291ec0bb2e8e359c84b923d1ac15d1e169973b85ce3592b88cd69068e35aa8adc11122b55a7624983b70879529e358968aa30f3584b88969c8c8b10d46bb8431206e35cc2118d611ade1914b9d4fff91a618243038d6f230e35e23bac00b001a1dd21a0c6a9294d08ce0f3974c8027021c3158d6f00d2186c6bb80ed01ae034c06a80cf002633b4087810b2eaa35cc6af8d67092a1ac416982a12e8e427a009c0ed007a01e43a387ad00264b2c6b34013822a35cc0098495093235bc3158d78802704446af81151ae603b4069876f0fde00f43018087046635bc1a0887100263ffc06382db1ad635e4311862906b2356c0bb851302c235d419c947686b30d640b895dd825a57727ffc0631ffe20fc6ad81e51aba35ac1ac92c6846704546b9803d2e8a180c12887470e9e42e442882331ac618ac30f8d791aee1a9432384152e2108ce11982d904e147ee08a8d732ed603b40868ced022a35cc0888d5f23f6358c06a97711ade5db413f57718222357c0868ced02ee079c0438063022a35cc076887b0a26449c6ba8747107e0b6c6b5976fa36a35e28a2d1450b2d5db601980d708215dae24984952ed335c4b4f8d6ea3f7021c0bb82d923f63ffc19c9767892e1264bb2cd6b1aea51dc6bc428985a60a8489e8288aec7144c93857618fde5cdc8098ff71ade180c2035029892e40a2bafc41b1ae5204e2678813093235ca409c2d70b36133c6b986a90992204c34b575d84061984b89d7130b315d6e6b490bd1ac15d6621a8d76aeaf180c34e575580d60434075514985aa0b646b391491ac95d4e2569416aea348e4ba7c495092e35bc4278d74a5a34494968574d9ad20d346ad574b825605aaba4c12b22415d1e0f381e52e87356c9e58d5cae7f035406b869cae5b07bc0f6972d1ab559d66b3810105ae1aa498e82fb05423592a74c10b247233b4a73c03d2e8948f601e923ca4e305c46ad4247847a091c19a47a189421e846ba4645876a125446986452e7e179c6b381010d62539c3048d6305de5d0c20194e9096635c4b4592712ce953a6085806b22b603ac6ad81f729d15d0e2f38049076a1fc43f496751ae21fe43a887f710a25d1467686452e7e12cc6b386b12e86191aba2c0fb00f15d0e3028d790c12358c177806f0ff21d44469923519da042c075974183ea35aaa73d4e708095cfe32282e502160c22322c42b1ada0ed46bc820b0c0a4b243528d670fee413c42897110c8a1bfcae3573d82021ac4264573b885635b2b9cc34d1ad10bfe17f8870a9cf539c3235737868e35a29e6c08727995cd66b290f51ab948360f181e9241a35d2b99c20b1aee46f4b98c43519d94ede00a93c6a37b040416e9470a2a703f40f487b88f43126c24a8d711ae602448a945338a6635948de87a08a6712d4101806b05d24b741bf810b276e357c0f38d5b034e489c963853306ba5cacb5b5697a93a19223dcc6a70c0e0b54910800d0f71488616a8067269547f630390ad23f9429e0648d73041635bc91090a71ad5488635385b508aa131c8d988139066204a853cd73041635bc1e1807103c6234c8538d5d03d607b46ad8d750a6e5a7c0b5816f003a1764af150a78a7635d40f78d5b214e35a28ddcd730c060b5485688d300e60bcc3ae84950932125c6b78d791aea01c44278117238a35aa856c003001a42b242bc08909261d72427c4b522d11fee1ac81708f731a5c2bcd1bb04e10bfe1da8d6d041610a46bb420b8f720bfc30282d7092a082c20287f710664882105c6a905ae04043dc82fb0722181424a8069001e082c20387f721b62144419880f21ba1924b4b914f099215f42aa901c8417003c35482d702021ee417d83910c0a12540348cd50af2203c42b90dd229e1324b4b820a8af3003c35482d702021ee417d83910c0a12540348cd5109e191c33c92210fae1fec3b3880b229e1324105c555041615e49b447b985ae1ee43fd9220ae5f078c0b7572da58e357299bc8d30d4a1a9c6b98d6705c621f2160c2c1226d185e30b9336ae57027c0f05729865e4234b93c05902a55c962b784849c974bc47254e4fae4a393c22e8d72ae4b118c22b8d70ae473ccc1698f34a32303ec8c8968aae4301741fd532581de4c92b45c4572d1547f616e875c82c707ac82387890f32058c8fe8188ae3f4c7498d82ccae3b004c201571b871207ec1c157198cf62152b85d7152e155c5e2a9855714b15c56b8a8217041e2952b8acb31041a297ab85c9ed13c6084c4e154a98262067a159c67b056531d62ad855d18e94d8e3749362935313042d448d3a6aa234a4b9c6830ad60fd4b1c496f935225cc2a5896e9353153c2aa89a8a6db1c6c834c7e32bcd234e47c906911a5470e38e91c2a6bf1a048e04f9b8d0e408a70dc6d30dae18ba484c67525dd23be78981771d2d23a60ba8e3a91a7234c48448d98df2036c067808b011e0db4184970b0e25234e46986f90c760db49af871291a7234c8cc88d891a723a447788c301b603641b8839b11a63e6c1968e1a9f370364067822491a7036c06c83710736033c46948ef81b6036406788ef23320cb41cd88d38612) (q (ReplayFast.packedGroup 6 0x3240f681e51aea357c6b591c50c8a0bb46bc8ced1ac610cca388d6e8867058c7ff8d770c2610421aec12f025a00c4011802902c650c46b1843301d603b41ae8d79093e35c432e8d6f0c3a357c089915b1ace204c20890a70c2635da409c0290046058c21980eb0c3a357c91c835d1af2456c6b386a9093203b4a188d6302563574042888d244118761ae8d790052008c0b1843301d603b4446861d094a126443e8d751ae6359c40984cd2625223632e8d6f093e22346b8461d825635740f2865d1ade127c6b8861d111b180cb4f461da862358c033812b1aba021421f80290046058c21980eb01da1d94419865d1ade127c6b8835d1af235ac097812d00624f346b286630d2e1b6c99b8d770c3a104232ec35d1af200a40118163086603ac0768d6b2862358c0958d5d087e1834251865d1abe079489e465d81da1914a388cec893f19746b7835d1af2127c21c80290046058c21980eb01da35aca188d6302563574097843f023200c42088603111a5c4c6ba465d86ba35e4a188d630c1a4eda1aec4330d3a058c095812d025e35ac1ae8d710c0618849db8d6e86bb1974330835d0db54ede014802302c610cc07580ed1ad650c46b1812b1aba10fc24d913d03ca357c322873319d944f6042904d06724652446c067010a07b482680cd06721e2489e435d86ba50ea219c88d286204ac097816306d25d0c6b984ab094e151c2198ced01ee43946af44339aba0da46b984a71ae212ac6ba8527095235e49db84330c654ede6b183691ae612a46b7860d16d122366b5888d1ad20d24b97488d892250c46b1806702563574042843f0eca43743b390a921b620044468d792eb212bc6b7860d276e1244202575982563574042843f092250c46b180670ece20044468d711af21244042843f00ce1d9c40090dd21b65d642938d75096a35bc30683b908095d66248844107720edc6b784151ad9223624884b7097212cc6b78d751ae2149c4465743804600a40b180ed06d203ac2568d72941f283c20457418946127cbb457398bb21b6aa18d739286118b6312862d0db558be0b1816e887f10fcb88843f05a250c6017827ca7634ec46b854078c4658ba21fcd6305b235946b5943106fe501c16e8d7902c610fc6ba9149aeba13bc2cc443f9ac60b646b282dd1af219846b88d6b28620dfc6ae8371004645246b980cb0232149c9d8878b1002110421f83b925e2517e20a8d6ea863358c0b18d6b05b249cc6b254079ac635ac168816307420b746bc84b31ae212dc6b783b9097235d416c8d651ad6032c08c837106fe357429393b10f162004220514985ba35e40b184ad229144f689e93b0a63707bc0f6974290af05ac6ad47fb80661044b4f976b096a35c46bc808910ae358c1228d6505b608f46b08d7506d2108c676803d2f0a07bc6ad87fb1ad5215e04484b51aea0da4117806705ba10846bb86a510ae33b43228d5f205307a481448578c0e0b7413887ab102a215a43ec4990946127c6b98d6f1ae2024443e52d982c605aa8fdc4a30c1a1012877cd6f21de1814bac51478d161ea2877cd6f076a125420290db101e1ea4352975880bf02440b184b100be1846baa835f85c635aa02fc091096218446bc90ef1abe35bc6b684bd02c633b421b92d90c0618346b1931b05c2451ca188d6100be4c74a2f827f1aca00bc01991fb2eda0d7c6ad52d9892a0da470c81771ad2356c68383491ad543be0b18111281518462588d6f1ada12f40b182e52eaa10dc308902f1abd18460b184b105ca5d54676849506d243bc3018e1902ee356c03691211a0e0074018812f0c22578a877d1b51ad50d46190812f06a142be1788cd582c60e8a3aec2e521dd09b60b182d105ae5d546b34163a80e35cc0b184972f35058e0b18ced2efe078e2118d6e82c7058c042978282c75d046af94071ae60da413697771ac6078c66a90af1aee5e043ae8d7505aa167c6b581ff03f65e5c6ad8d5d25b201f43a687510f32058c40a821f036206bc3d486ab204d42bebbf84211add0da607d80ff2f1509b6bbf8d6f04da108c676426daf325ddc6b1826d1ad65e5c8578368af335dfc6b797771ac6078c21084151aee35b48fe803f1af244ccbc7c08701125e3c6b2577faefe5e64289979baf0235d2bccd4071ae65d046af80ff092a5ddc6b1806703c635ac0fd8d5d010a5e64bcd90dd21b6101abcdd799280e35ccba08d5f1ad6080c6ba859f092a03fc43d8ced2eee358c16e82d91af2359421584071ada436c40784c50cc2393abccd4071ae65d046af849501fe21ec67697771ac61824bac5407a80e10c4676577b885e35daa03d40701ee5deaa03c41b1ade35acbcb9407215f42bc03e579783ea07fc6af81771ab51f2e1c587caa3fb0b748fe57958bb2198431857939aea1284bc8c41b1add5e3e3308d70af1b03f407c978b9abe1914676540783c607fc0fd82031ab64b64a038d74af1303e4893436983ea07fc0fd8d5f06d2356abbbd7112eed5e1e30f827eaf0b125c899577989425de2bc1cd5d03f635aabc0c2031ad55dfe6ad81ff1ad55df625184992ebe35babbdd7411abd5de62898406aeef0394123827caeeb179c5ae436986d23572bb9c33904f93ffe03888d301d64b7416882ed05c635946b18d67046a3ffc13887ab0fae46ca42bc2dd092212d425484af1aea35cc6b880fb10ae) (ReplayFast.packedGroup 6 0x35bc0c68d5d025e1244250849b092a35d46b88d730a76114c268895c825f0a146ba812f06d25e346b984111acd04be05e8d6f025e356c89f8d63050a35d4011802904e6079c6af86450b6610246768d79087e41246b991bd1ace4f0497d443f81d245a2139d13f1ac609cc19c8d6b017a35bc1428d750eea44fc6b1818d1aba10fc9e690f51ac91dd6301860d2edd09ce1428d7504e61dd46bc978f09725d5c3d0449f893e5cc23d0c43f227e41346b1477584e644fc6b180bd1ade10fc306904d050a35d40c68d5d004600a40b180891ae212c429d959f01d509ce1428d75031a35740b180e904e602246b8865d8a761662139d13f1ac604bc6ad8065087e43743d282731af20bac8508d6484e702f46b7843f0c1a09ca204c4b922d10d6e25896fc850b00bc32e8d631ad60bb4bb9865d1ac635ac176812f1ab607bc05e8d6f0a2606346ae8133026210fc08c802f233e1de43fc877521d2021c044800f1aca35c42048603050a198c1ad86da8eeb00bc444860304fd197632e87f31ad5197632e8d67017a35bc3d08d790c1a0d7c0978d5b03de144c21f811911121dd487447f38cba359c1af816306720e8a3d0d78f0cba359c1729743025e356c0f780bd1ade144c21f811921d20ce48578d6a8cbb5e340978d5b03de02f46b78513087e122430686091af235dcbc7812f1ab610fc0f78d69017a35bc289811921d20ce48d24489a492428c204418d817a35bc0978d5b00ca10fc04281eb227e358c2448d6722925e34301818d1aea144c25087670ff2283a0c6cd6b005212246b390a70046058cbc6918701d633546bc913f1ac604bc0c180bd1ade356c018801d031a126c24a87a11ae248e46768d5f10f20ce4910418d9ad600a42448d67214e008c0b1978d230e03ac0978d5b03d60214032843f02321d7c3c2865d06720e941b8914503191976042913f1ac604bc6ad81eb0912359cbc691490c0610fc826448999aa35e40978d5b03d6021405e8d6f087e0464011802902c60b94ba1918701d65d54088811519da357c6b98177092a1fcc2448d75067219728c3ccd51af204bc6ad81eb010a02f46b78065087e124425984b90ece35c46ba87f9230d452666a8d79025e356c0f58085017a35bc032843f1ace5e3491187670ff2452425984b91ae235d48c3c3b90a26100a8a4d1871ad60ce4853818300620074011802902c647f40978d5b02c6060c66a8d791ace429c8c383391ad645246ba978d03d610fc042806524461d7c3c2811902c60e943308371276145260148023006200741d2832522920e22911d1871ad60ce48538cd51af2060c05e8d6f00620074011802902c6126c6b892218cc247f61d283252875461e6b390a7227e358c05e8d6f025e356c011802902c635ac8c38491092a1e84075923919da21e46af51879ace35acbc68cd51af204bc6ad81eb010a02f46b7843f023243a42899155a36a35d28a2c5252b3d429e20f8cd5a27e358c0978d5b03d602f46b7843f0c1a128c66a90a71ad533566b58cd5017a35bc251913f1ac618340978d5b03d6021421f8339209a222605e8d6f025e356c08c80230052058c076836901d635cc25584a71aea22246b8513f805e3ffe6b582ed10275cdc13e4161826204cc31640bd884633b40b08603017a0ce40978d5b087e3ffc6b18d6b102602e40f581591aba43d46b2823504e242e489ec74700f9204e05e8fff1ac635ac40981610c060ce421f81630746429e17182e91ace3594bc693cc9fff02f419c802f04fa22361768d6a902702f419c841b2ece35ca3bbc4972ec91976a3b8d6a8823008c01491551ad5058601881610821191e354976e8c3b00fc1b49191098e35c422a93a88c271d3403e443386fe35920b0c0bd067204bc6ad802f01d2124425a84a9096e0a146ba8d731af2358c0f78369084633b48fe84211aed02f60978d5b00ca10fc05e8491096a12bc25484b71aea35c46b98d7903de02241b48767102a10542108d6d1aee1a94b4540bd82c2411c3a6842319da02f46b184331ace105491a8d6c886700bc0b1861305c210ca05ec42319da0584823874d0eee42a421f861d0c8e359c05e86128c8f10fc24fc49f00f11876919849f800e09ba0b0c12f1ab600c40b18d6b02c202e406481ef03ce07ac6ba8d5f1aba04c4099849f1ac6104430e86211ae648e46bc841d1ffe35da30ec6131ace10fc01881630822180c31082731af21eac35488152289127e176849e82c335ac0978d5b087e0464018802300520584211841119da180c0bb8415083610846af8d691ada35cc6bb92ff007e0da4ba78d670c3a1ac46b19133068e251230ed0ad2099184e1af812f1ab610fc08c80230052058c075975501da04446768d5f02ee079c0b08489208e000c3a68076893f00a4011816301d604bc6ad802f03de079c0f58d751abe357491181310c5a09fa219c87d1af218ac13f435d8222357c0bb8010825f0d74097841f9af20bc46b5412f86ba04bc1af8d66825f04bc6b18d69069a58ba097d78d087e0074017812f0932128cba08d731ade180c209841f083a35b46768d770d4e48d48c3874f0f7e214417d913f0c8d04be033978d093e0d740958d5d010a04bc096843f00621d948548d6b01d203541748d65046a4f1c2198d6e893f0d7407480d502563574097812d087e00c401180290172))))) (q (q (q (ReplayFast.packedGroup 6 0x356c0f38d5f247207bc6ba81eb1aba35ac06b80d1019e003c67680bd077635b430e86b10d521fcc32343bb80ba0eec01a822f04e2180c8cd4407806e03b4007807d19d90d6e1ad803680231d746ad803701da003c6768087010a03046b28d5d282a00421b4cd6b0eba356c01b80ed001e33b40888d5f03ce004419c8369010e0214b9a43698eba356c01b81111abe079c1adc0ed001e33b4031883f22790d662d9835a85f700dc0768078841708f4968412f856e0c0a02fc03701da003c676806309120bec6b9876100065d1201bc03702c61d746ad81ef03ce35d4a058d5e806f04bc1058d6f00e2017c01b8d6305aa003c676978d02c60da46b283591ada00fc89980891ae212bc96e8d6a86b30da46b2808f025e082c6b7807100be00dc6b182d5001e33b4bc6806302c60d6486e80891ae212bc07582eb1af2101c30190ac880f082c6b780371ac6105c47e86071aed0da6097805f006e358c16a800f19da5e34031808721ba0d660078ced06b235cc3a5835f1ada082ca2f435f807e5d121acc20b2f2104be1058d6f025e35d424b975e825f082c6b784151ada0d640978d7286b3003c676803f0192082c6b7805f006e358c24997451ae21d1c409969e82b30ce405e816302b249c2150c0bd02c6056c42b420b841635cc15080bd02c648346af816b1ab607bc6ba82ff895645a217dc6092ef50a861058d7300be00dc6b182d5001e33b4bc682a10c061ccc25087748543082c6b9805f006e358c0078ced2ef6182447e945320021dd2105c3fd00be00dc6b182d5001e33b4bc68163237a127c24a8d790e66180c1058d65011e0bac075806d1ab60a8444d8063107e437489987610e8e1e94003807d02ba09ba150c2a11ad5082e01b8d63001e33b402f82d5092a5e343998603237a35e41fe849f017a35ac178820b0542356c8f8808d1aba07b466a42a183de4552105c0371ac608d40438495001e33b402f82d52f1a018c05e8163107e43743b087470f4a01f4137815d10ad00de446806f02c600dc6b990cd1ae20a841058d6e854300dc6b9806f02c612a407588d3083a35da105c0371ae601bc0b1820b1aea12ac07588d32ef508ce22a843c841700dc6b9806f2ef6017c0078ced02c6234c07584ad1af2181416b931b0e6d00de037805f05e6058c01b8d7711a603ac3dd8d770416103c6b7420b80be082c34c8d78806f017c1198d6f0542180c30d8d7905ae1aa417f978d001e33b4ba28037001200fc01e88711ada35843fb85f7047a1efc134829f05f50bfe0078ced0e8e1fbc17f42a1846635bc02f82f3001e33b40b193151ac200f4ba2874f0f7e59d413f8889273108ce30f87fa83c700fc8c8405f9ace0d7c184402593124322007c1e30c06003c01282331acd0096299800f03c6180c2118d6f00be35e421a8d7711a601ac0b1849506d20bbc07584b30eca35c440783b92e19003e0f1805f1af20a846b186290c46058c0078d5b06b235aa007c2a11ac610d46bb810d1ace043c6b984231ade125407681e30c0601a43228d5f00d602f40f3841f2e7a203c40590db080a283c203800f077235b46b5883f1ae2014401295f6883f043c6b980d70c8a357c0b1859b0b3e165c6ba42a1884635bc21a8d77021e35cc24a810d1ace03b40f186030c8a357c16a841f2099078e2118d6f086a35dc3228d5f03c6358c30482a101da04340878d671ae6413416a8495083f35a47e0969a8543108c6b784351aee078c6b1860900be35e446986451abe01ac0b182a106d2359c0c682e5209235cc0758d71092a12e41dc8d75080a40ac3d443698846017c6bc84351aee234c035816306d203ac256849f1ae50da602f841e8543108c6b784351aee078c6b186090466359c35885328467108c6b7805f1af210d46bb88d30c8a357c0358163031a0b948248d7301d635c41b4849509720ee46ba84050b3e436c40784c508564bc20f1c05f1af219146af82ef2d1e4c74ae993150466359400f8d61206a021c2118d6f00d210d46bb80ed021a043c6b38d7305a60a8424a959c80bf10d46bb805f0c0a078a02fc05f0a6710c46b9430185be0c02136c2d721b9017e1368d6f086a35dc1058d670d4a0da43228d5f085635b450790ef21b635d4407805f2d1635c2136c26d095235cc21a8d770d4a103c5be426d84da091e6b182471ffd09b61368d751ad6129421a8d7711a619146af816322a6359c171975484db10d46bb88d304da19146af81630c2203240f28d6b1aba4cdc2994611886a35dc3088d672f1a5df43dc4611886a35dc46981630c21413616a84950c125cf440790db0f4a46da824c4b305ca5d526b4c6451abe02f42cf8cd5a24235d2507c49523191d963228d5f092a12e46ba84350b3e5cf46bb449f9ade358c16a806906d2124405e81632e6635e425984b91ae235d404483b926365a6c3b2883f21ba1824854874721b635dc20197630672127a444cd79096635c425c8d75011201a41b48491047a09146b08d6505a622243b287b125952226444972c8f77359c358978d04fe08f41228d610f763592444c1ef2e991fee3fd9786902712f416a978d00c6180c856883f237612643f9cd770c3235e23d0c5d30bfd1dd60978d748ebb02f496c443f85c2204a208c681059d0a160f4930c84e704bcbc9418d822a1d72097c49102c6505a05ec031017a) (ReplayFast.packedGroup 6 0x3c5e26d86e90aa641d4a81886d10d621d440c8823107a4afc828851709ca168c02381e702e604fc07f876b22391db679487111e2d03363b680cca293084c8a44cad8ce632b28d0c30f20e1467e3709276a3374bb43805191841a579a8c6c55929d51d76370875ca30f04ec99151838d460ea28aac81f2729454e1c987348e83156c09d8741257d452e1069009220e579a8a4d08127d255f28a2c5592ca144fe27394f5234523be4778d40a27b3c7475181771a95449e0f48d56a1df15940cc9538909b112c94d84ef02a6016c029938a8c1f1724a5a884d0c1d43a6335866521b30bac34e46b3a6ce1aca3d7c0870f5d41962bb9064a1930a6c12750af9dfa39ec0bb8d2c85db0b9c92b838905da07ec1d1484386da47e23d0d49910851c3638687228a0b19f436c84e909d640943d08505066942b63858722a15319f43d050a7892a131a7e6c04507ae3f3404c50a38b8e1b049ad8666a1430a8436a9690a12f0194031817ea0d34d0c93a949d10ee167483450618ab2438a2cac2f1040616540ee84b9074206642cc487b892a21ea826c1e7043516562b285690b2941260bc9630a057139c225929b0a1902b62e982a10d061e849c58055057602b2809c61b2d1d2a3e5478a6d071629aa547c391071a2a3a6a9c39507262e8a0d2c19f034a07f429f4d519aa6116c6a84ead9b0a3ab27ffc01f005e054a7fbc0d523ad3fae0a58145287d3f0624e92e49af35d1424a936e9aef077402981da9aeb016402a81de9ae70c54b0d950c9ae349a4131849e9adf04940d04d6d824a07c40d04d6b820a35a602980ae9acf0c6c0b6450b84c61c8428592a70669359627784ed2049358eaeb86da9ac319ac16684b32779357e340830692c319fc4b04d5d80660a7417583ca9ab717841504ced805e00741344cd5871e4932664d2690bf933063408295059932b626086b28eeb052c3ba488d82964a4a444d5d7066921f698f85fc90af0f4ca1648138ba21934aa247fb8e3e123a3f9c2610f77052c19a47b9841a4e823d5c6c30ab649da3c5c4d112751dde2ae86730e691dd613092928ecb0e4c1c58a968ebb156c3ae476185f25b823aec13b24ed1d6604884b125f11d0e268822c8e6f321c33b8cc88e6732b42bb8cc08c8f55e46614645aba6199a314c0e504fd082e037820a8c3b12d4908461185b24f32285c3e707f2142cae545f78636051494a4533863a0d7224fc6850bfd1226344966c887f19f414d937f23b910ce187815d0e85107e36986d1029e5b2419a841d879e5912204c6812dde0b24344937c880f1094b6443bba30607621b4c4db07a6156427b435da50256ccb06953286b70e449b2430b803a0514a9c42fb8d020a5433542b786960e8a150c44b23c90a2612d94fe84e709840a88334815b02b4084905c84e300d47fe83e32d9109b638f871d090a123408480ac848f1a1cae2424585e24bf20b1c1252ced056607e826c8013125c07a845b0a4e06243c5878910021d6421d80090131032e38f81e0819307ecb1240bd81fe47ca02fc0572bed00de34e84b30cd5004e22280118cfe48c2007c0bd0672032c6b1875d1ab6004401b800f212e3584009973a801f02f419c80cb1ac6003c67680c9002200dc6b3811705ae0b4c02f8d791aca35bcbbd8ff7247a18ec31493d31ae102f60658d630eba356c0078ced0192357c0bb8011006e03b405e816302b2359c1698d651ad6091403e812f0e8e452c6ae41598196358c008875d1ab600dc6b581591aca004c6b0823d087d05666b580cb1ac61d746ad800f19da03246af8177006e03b405e8163048a04bc6ae90d9007a358485e82b720c104be1bf930306160e7c2b2972a81971d746ad800f19da03246af8177006e03b40658d61224e1d243ce801105aa359c181829f28fd032e00882d51ace0b640978d648193004401b81111ace35ac1698d6505ae35e416a8d6301961d746ad805f1ade03243a397610a2610246ba40c9806e04446b380111ad60b546b194e92eb5017e0088d6b05a6359416b8d7905aa358cb9b9012802300dc00897510022003c02f803704e6045a02fc05f002200dc06a8163022a21f43bb8d7280bf0044064875d1ab600dc076800f19da0ce4b888d6306ba004419c97111ac6017c25e8037001e5d3c08b405f8eba356c01b800f19da35cc91c81151abe21e46b34011848e003c676816300be3584118803701da03546b582a10e8e42e4137833902b21eb41b48d6705123594138875d1ab6004487a8feb03d635720acc05f1ac208c41508747217209bc6b5803701da003c676806302b20eec41f42a180be35840078ced007a0bea02fc75d1ab600dc068800f19da02f41ad81771abe48e4203874706be35b402f87ab0f4a1fe4150808701123594b7a8d708543003c67680370eba356c0bb8d5f24720d7c6b680ed00c6437415084151ade4684ba2405f806e1d746ad800f19da0d6c0bb8d5f2472101c3a3835f1ada1074137815902ba017ca2f441d801e33b40039744880f35ac0078ced0eba356c1ad803701da018c85c83bb107e05640f590a11aba35941bf847c8777021c042800d1aca3574a0a826e86b70da46b38d6b0eba356c01b80d5001e33b40b1801106b607ac0f781e71aba35d46af9239080e1d1c3a890b9102a0eec6b791bd1af251dc19c83a1214210ca1ddc0370eba)) (q (ReplayFast.packedGroup 6 0x1bec09a815506ca0d5c8ac871d057a1c4c0e6838908f90d5e33e937482c308f4a7c8dff047a10d419390bd206e013c03583572a4a495c1c282e702c20db481a807f01a6188ca2396ea8c5f0e4c53246238df6188ca03862b1ffa401c917852286af5aa402784350df637fc11e842b08460c9c2ec86db00d640d4067862b01a6035c317807f06da384c29180ed067245746ff90bd026a40dc2cd842b086a413c71f84bd053e2204af9835699531b7c3708ca89c2737fc11e8327009e01ac75648818d0e10ac82796a900fe0b2c37d93d3090d0d5e44081d9097a384c72383571c6a1ac455f488183b222047098deb1b9e37843589307157d220602088811e3e124c22d84c5221a026a317c62b0c5d470e17c8a4ea2bb477497d50678c862cda75cc6ff0a4538fe0279035021e034c0678dff047a5aa41b686fb00fe0c9c85e9037026a01ac2118e3f0a463ab67fe97389c7f1bec11e922f1c7e188ca03862b200e3c84721932102e6270a71fc3392952456414f8f211c8622046f3462f8c5e0e7a6ffc331062a5aa2628c4e318a118ae36d85db89de13b401a4357801e390c2318e3e826b04d4b54835729de53d41984135ad52013c81a80d5262a1bec03f904f085604d4327831506da0d94389847d0e3a4dd4a649158826b5aa42ed8345009e40d406a9315021e033c03f842b047a094403581350c56121c3128ead1ffa37fc5a44ead885601fc0279035021e01acb5480cf01aa4c542ed8345026a08f43158625090e0cb4069903704a22d246ff8133006a13b4291922f034137fe37d86db2a6e171c5a19399290a2d1a315c23d0df618ac6c2c3c92c3518ae01a81332e7105862068161006904d62158435009e40d408780d5262a04d431580cf047a01ac82796a90bb60d14a038ffd065a01fc81b852323ba45645609165294e18944f281d914ae37fc59d413580d6013c81a80cf01aa4c54b5485db068a0cb409a84350df6457209ac6d5026918be01881331ac518966c28ead1d7236222edc5db086a0736b5483152d52013c81a80d5262a1bec067806b06ca0734a1f81250661073602790352d52035498a86fb021e035c06980cf206e08f403586db066204cc7fe947102a6103427683c9039a18bc8f9839f2b3e148c8e192a68bb75aa4027903501aa4c5437d80cf00fe40dc11e806b0bb6188c18a94071ffa0cc4093815320ce148a2edc6252d52013c81a80d5262a1bec84695350bb610d43174eb988c63ae2a9ad6a9009e40d406a93150df6033c11e85d928e11896b54804f206a035498a86fb019e08f40358625081a5754a38833095831a1c3a14ab395662b0455a944b25b954ce1c99130a9f3013ca7c550d97022bfc17c8b38a9ff126435484c8a9f35a9c13f54f58246440c0b554ef869a5aa2a0bc651282d53ae2e993d921d153a617d84b324bd53962aa94f8a9bf08d416c828a9d873b0c0f281eb1cb53b0e7618e50a99f1a042f082930ccd23a64748d40a9930a548b252a7a54e17129e3d3c7157e155c64754a98c9a511aa53c2e7263a1bec9e954a18202529a91fd23f243151a60479468a237021488d549f8cb657028c0c49301fe0a148c0549783f60df4a545477a0ba5504942500da0064034a61547180d60134aef4fb99f963ee47ab5467889e519a1a0c4990681519e2af858b0a85517e01d80f702f201daa17c08705a643728a6d1bf007e45326e2c08701063712895d12b27ed122e245942f09092f6ea2f8c970cf62f6aa2fc6790cee2ee2a29c6790cee2bbaa28c4b3277550ee33988648023112c008424f8526178412754318dbe19c4b3f506da0da14b28a9c67122a5509626086b8a82f0fac8ee54158966114aa05cc210cee30f29ecc69b24614f362ab94de826b04d4a1f46c590ca438c87386c506e94f1e2aa855d15bd4ef610b95e69e57084caf34f119c4a34a47344f0b9e223c2c3538f2a9e231ac43528f10a76f3e947c186a91f554ec636b83212a954e665a18671168d4e5610b820d15314df671d8f1302e63a5a9b7ca1d0ce2287a9b3c6630db54cde5218a17042627621a1c34307394a260c19288a64f04b4ba341a5834a151228ac4e30afe1452911c1e524454c8e33a9546a31b19dc8c6460f8c7a183a98fc217220d41260f29048a637080cba953138dde539282dc67120b54c3604396d080fb03e403e514f8932453a497c49b125d4c0e22b969ca5fb12548df50738d0e41ca841c2bb21054bee0279158a5f307cc87242978bba0a5a8f6c0ef23d94bc601c96c2a55b129c95652678ac2499a6b5c1d11ad535b60e28d6ca3bb19f48ee52ed81065aba0d3c1f9034d4b9608496f8a5bb1b84a6746b78cea1ada235c67708d54b6637b9496a0c71bbc83152a78abe53ba1bac38b06e949ae2aa926aa4ef158ca9a52718a9a4c9a924c6650cd612dca33523d820a490291cc1052849422602c9088a44703c4b87522183d65aea906c49d08ae167ca1e95a11fe147f615196bca3e70dfc06980d52bf25324092972aa3e307ec96e51d78da251428dec5670d0613441f58484a20b44142f943538aaa0f4c1a951bba93e424a883d5e7220e49d21d3c3a7294146de17b868d0d6926a62aa89a8a34b15dcb2651498aee45228d1c57721c5440688090088d671a2c359511d8d12511a177c6f729664f6491d82ef28c1445e88b81af253d) (q (ReplayFast.packedGroup 6 0x22bc115859b0b6616e475890e510ee1f8c435882310e61cfc01181a900da006407d84952e8a4f143a387490ea211543d687ef0eaa42ac40a84c924f619cc04b91b71166189445e9239046e5dc427296730772002c0a144e580da018475d911b1cad08de04480851cad050e01d889f11b641d4436881910d61b7401181a900c20304398823727421c640a186cd09ea4142005c03b0016139409c97710b022612459d4df00da22cc6c7949f1d1922f607180e100da150ca3796790c4922ce03686570cc257046bf48af904a038c070806d0d3a39aa455c03b026e227c83a886b0dba008c0d480df01a201b4279851b045639a421784291cca5b24ba284d90e921b34855811f0285227e41288fb120a148428f8fef01be0344115819f00e201bc036852306da4f8472d8e630c12399a011c8bf0046006444f815301be034411288ab11e6148445188e7120a1d0447148ab833e236c036859b0426148c1b693e11146238c09d8e00913f146c479851f1146239c49f8905117e155c2bb9100913b1b64286482580de01c4455889f0c661a24a2b88db01c2037c036806b27de22f444e89a50bb258ac5fd894707460574a618eab1a1639f47528891112e1f1c41287e320e2418c365830f1366145c4ac8587200256641d7820d119d22ae37f819f00e201bc1b786fb0bb2404244fc64f120921e6303887891333f947b288798c123f5a40ec6810e4511b60558687059d0d86a0783ae817302e403b43538cee0d4a0cfc361033e22bc28d88f306c211b449688bc833f0d8423688bd06c2236c48d84f301be01bc036806b004600644599009126a21b443b87cd10321f8c40e8153113e57ec1c9855b1156067c1d492bf035634648788ecb10f2394a40ec8b3201221dc3f1886b201624d444c806f00da01840d48937211e55a440e85870b0a596485a82dd122d24de2b8949c926b402443b87e312660eac09b838b2bf622aa499d00910da21dc40c87e321164afa496d3411165246e2cd84f308da148a183c2b9060d245eb2e8e7a918f07a410d481d80e201b40358d090a26350a3bdc5b327cd0d8607080df00de01b403588c70ef642bc9f1881d06c23fa4b279471131d0d861b0949d1039242e18b959886c301b4035877b01c2037c7f48571103a008c46380190ef633ec0a9813727c601b4037806b215e038c1b091d727ba593cadd86e3233a4a04382913d0c1a26b2466c559257d2076463846d0a461dec67d846d118e265444e80230032054c036806b0b3615a44d2881d0a9a15644bf84d127b627044668d470b6245fa466d3e3092a01b4037806b215e018428985871a12397c07b84c5101a202c3fe883f125e1a4416c8e9b227a1984744481d88da01b4035877b134a242c12888c7132a33ec09b93e301c2034495f881d109223342d88d470a26245c4de826306125434747491793824bd44df89172c9e4fd2466c46d118e1dec67d80230032054c2b48723138211b446389950ef633ec09b89a5257e205c805881d0f6a008c00c81530ad2242c46d88cd03ba245c48d89472c9e4fdc4df491b91b611b446389950ef633ec09b92bf10421e0440b882309b61b8444e80230032054c0d4806d00d64f8c03790af00c20ce437a815d21ea34240bd8d810a2e3a2448480f7041200e404b84a126e1245e036806b11dd242e3bd80e101be01b403591f9208a0e6c47748cd812619bc12882c5125a0e4417c82b48ef711b446689a508da231c466899501be0344112909303a204dc10288db0ef605744a3964f137e242c40f92bf0e3244ac4e0490b912a4fdc4e0477b81be0344115859b040a01c4036806b1d3234240bd8d8121ca1dec01c8e9d1032125495f855927892336485833901be03441129093038a081446d80e10746513c466815d220e253a485c0df01a2089484981c503a204dc1158205118e236c48593dd062a593c8fc86e32b7641d4436887710321f8c1d592f30e2e1c6448b92bf2516246a48bc251131e245c87982631315242e8c08937126a41d426d886d10ee20643f192bf09f615641e789331582242c93d8942a12757ec84680df01c20e6c03588e9119b01b474b48c781be0344463851b0455231e23688db01c6037c036806b19f64f8c28d814f11e6085c72f88c7134a144c2cb8d46918f01b447982171cbe01ac9f1806f01c65214463836127ba1b8c83a921110ee351c3f1851307560e4c46648c7a30241d443a883d126e231c2899092a90b05744668393292151c63069568a6d7053c9b596c89fd30e8c477446d9fd2038406f80d100da01ac1d1852111e611b4b2f822b11dd511eb759256a80f1544b3f53d392c21b5494253338b9218f42f553218db2176c983c29b07114bee02d954e870f0a5494583870dae0c7410192a7a1aa497a91fc6df2665486e2739006a3e71b6c1c096b6a3031ba437589369c371b5c36986d90c6a55b470d515d80ba486a886c6650cd60bacb5b43a581d20e92881c3eb2e1142f62eb823d0bf53ab622d88689c7f2b442bf8acc9c270234a464dffa3ba5baa6cec463008a0ed450796fb07b1220691f8a0e8c47020c0448d9c839b14dc25895f282c3167c8c04135809e10ac0b096a9206a035498a832b065a413c37d813502aa0d941ab9159220601fc0e682cb2dd649ca0e6c04f08560584b54903501aa4c5421a832b065a) (ReplayFast.packedGroup 6 0x3441158007113e1bfc011800b11ce402443a883d00d6144c03785a680d701c40358e1d1a4501be44f88f311b6085c01186ff0016239c80488770fc6001c0ad80df0a4615b43ca80d104560024071806b092a144c8808d010e32164429c83b10a1a5b5421496c51a523892036c12100d9009e24a8402803316442898d008013001c44f86ff0046236c06f80d100de01ac00488f30456085c68d81751c2a002e0a785228013001c44f882501be01c40378009085e43942d7800b02ee3bfc0bf8f04801701c4037806b1a6234e469b8513133e19044d04009800e002c28d859b113e209446d807100de01ac0048173041205dc69880190a26267c4c089a122aa050a00cc06b00de001c00481770a3605cc69a88db042a081400580230ad2166c44f80e301a2009c69b85b10e46006469980e108aa114c340853b271d0386037806b104a008c2b48d370b621c8c69986571a7601c4698859b098a203c86d80e112ee283c2398d2e81c301bc038806b1a62227c3028d56803301bc038806b1a620064262880f101a436c3fe966f125e1b9c9fc401981a201bc03580270032115422b845b1a5e4b546774009800e002c01185690b36227c0cf88db00de00240bf823702ea047c7818e151e0a03ec19685b10e463bd4337803d2e8a1d1c3a887ef102a13240708f012ce6056c13540e181c2034403786571e0e357c3548efa84d70224b3791330dce190417b868d2335047e2cd81a901c601bc01385b31ede38c40e281d11d9e36ec0f5812100724bc49e2874708aa116c3c1811f1ed9094e2928452846f01bc0358d1b0b6634da0bfd3e5000d050e99f85891062436c8df840309be13ea004c59b0352038c038806f00d6009c7b48d311dfe05d42d98e2f1ed607140e881ef1d9a36dc090803925e200249e287471ece11543c1811f88a601b62928188801701c4037806b001601b424a84971a623dac0bb85b31dfd01b6038806f00d634d47b4817709423c0c2d98f6e8017037c038806f21ca16bc00581771dfe1284782400b80e201bc0358d37094234c2003c8db00e201bc03680071d02047c10b88f30016128424a8e850b5e3a0a005c06f00da01ac0038d05033e236c08f8215042e23cc0bc8e03065a39b401e80790ea220543a4879d0e8e1fbc104889f00161b9c83a88730e7e21b440c81431d06132426286410ce646dc4c491331cf2003417c82528287146c038806f00da3a04217842509a23a1c73f8641237e2644466897a823f227c46d800b0dce41d443b87e310ea1dfc439873f00de01b403580071a0a01c474080230352037c06880610032396c0bd822b21ca16cc01d859b1d063a14ba280fb092a1d1c3a48751278a1d5440a84550992190493d8673012e46dc6be911b24723942005c82511f5001e41288fb113e01c4036806b0dce41d443a877f0016001c687817d0c1a182468b8d15085e10a46888d0d092a011c1da813711b6085c479851b0412085444f907510d61b74068806d00d6018444d88e711c6454409c84db19f208e416a90b6800f236c005821704120854102819f00e201b40bc8007023e00f40a18e09065a39ca0a1c40111cd047e44f88db0dce41d44368023035201e43a487510eaa1e7440a823702fe047c1358143033e01c40368e09065a4c2c739426b91e6227c46d86e720ea21cc39f80d100e201b400c829f0162115426881431d66126499184ca82ff025c0bf8098846f227c0cf807100da18fc3048e09065a4ff4739417f8cf60e4436e807100da050c75b8855085e119475941438942522208fc07100da361c30484951b1a10bc6c5400791e6227c46d86e720ea21dc3f188730e7e008c0d4807100da001c08f80790e921d443aa879d102a05fc0a182371b0e18343048d8d28fe10bc99184c91b1508de03c87490eaa5014b7080968287227c46d86e720ea21cc39f8023035201c40368e731af61834304809702864c8c264417f833e008c196922e823f067c036803d0072003c1968d7a800f23cc28d889f11b61b9c83a88770fc621b440c811f0006001c01f817f05aa0ea438c84ff11c505fe44f86ff033e018486e87a5248e09ba08fc11f0c12183444f80790e8e1d243a890b90f3a20540bf9133001a4034137417f833e227c46d86e720ea21dc3f188730e7e038403682d504d60ea438b8391236e094c2648143065a442c70241439cea10bc73b411f8046067c07080d100e201b4704832d039639cc72a803d010a44cc16a82d91d220c1c745400b913e236c373907510ee1f8c43a877f10e61cfc01181a901be0344038806d00c200640bd817f0076002c731822b21ca16cc2cd8eb31d6a03ec24b9745278a1d1c3a4875108aa1d5440a84c90c8249ec3398097236e361c88d92391ca9002e44f88db0dce41d443a877f02f605fc01d88770fc6008c0d480df01a201c4036806b004e0064306860b0c1222ac457822b21ca3ac42cd800b1d7e10dc07d84952e8a4f143a4875108aa1d5440a83fb09925b5c93d80971b19002e06f80d1113e1b9c83a88750efe05fc0bd803b0c1a182c457822b0b664394435886d0dba008c03680610852002c75e8eaf1d8212841da947b1d260b5491980f90e8e1fbc88d91bf1cb2143c0e3823910ce362c08f80830e61002e06f80d1113e236c373907510ea1dfc0bf817b00761834304860b1156)))) (q (q (ReplayFast.packedGroup 6 0x139c2b081a5024a1512700c6d50a7d37762a68559167d36ee2a985591681363e2a78ac284f7034c8b341678df60d8c1b2827b02ce4e6a6c6c51b0a1a15842c74a9587262a526c5c4e70db518b620684f10c59361e1cb839901d52e461c88b909aff15c4b304d7da796513a6bdc3150692448c0b54d3182a234c26b9c5971ae307f42a24d65952a15fc54b4d459d3a05dc6a24825863a20941c24d6387262a3a10ac39304293416372854b0aea415a137c20301d5085609d87aa84131bfcb5f826f0c863414104851b16a908261378d050c862cdc5b089f3201221b440c886b0dca234c31d874106d229945a3856909a2358c1048b25042a0d1c9bc8d43ab2e2daa10acb610df6566c5b5949d2ad206642b886891a861502104c643120223fc80488770fc621ac80586430c7e441c8888727293a085410482d70b0a4d2a6b1cb6109b60c5437d832f211a04dc0a5893709f60f3c49d91592565357e2bf908e9a0b1bfc68296be9aa312e417280ea9a0b09bc3218d0516e62d844f99067041e0e4c93290089a0b09bc3218a651a0a2d8269cc5771e2d3416137864316e627cc4698b372012085c43a883d253e2dac6828b55029e34e2682c26f0c862dcc4f98b37042e402443a883d253e2dac43688190aa651d41b485a920a204dc5a384bd079e0c54ab8893b164a341457e4d3387ba1212698c14900691d7626d875c84df2d741378d3114c227bc3a08d329a871b54318426f96f22d74599826f201134ce28d8b5084df34cc5908d310ad2234c6a1949d0ae209ba6a1d59716cd0dae18e836b070934ce1c58d329a6334c45b7436ba7960daa69dc2792c5534c66989341197134e627396c907e20f7c69bc5d911f534c66988b328e4b154c2bb92bf10321c92698c9ef042e34c269ac1470069348e2bb86dd1a4534ce93a88770fc655a435383a89a6355a493a86a72c451aae35586ad282134be2ed89329a471c94691885486cf048c1b34d238d561a7ca904d1b87265b0268cc12502a509b6224826c9a2f114417d4d11841e26a23bdc56f0ef505060b981409a1f0c5c3ba928b032a1eb2686c72f23c134260cc83171216068c10192b09a0b0e349b24d0188a2199267dc0ab0ade0772679c15d061e33cc8384cefa016439c677908099ef0574b354cf38f8a3b1c3e68cef8ae243c40c194408c231cbc811433d861e1b948069003292221b44358877258a07a43e687c30fc612941b9833d222203f43084cc98f9a43c41b98bfb83060a1c85045cf8ade173a4e0c36f1f5126fe34c869b01d526f634c93bf095e48c24d9c5570e0513ae2b8910080d7143403584eb09d2098412d8034935b035c0738224823f047c67b845708c633d20cfc19f03bd09c62b680ab03be065490287752526096c13849a5842e4f448d049a18a9641623cac9910f29267e16491ef059926569e596a4932307eca95498f9ffe0cd24c5c1a11ade33b49494007800e4c824c4c00728d126160038e128c57001c31545db800e176a4c0c007211125fe003924892f7001c9d84505800e14124bbc00723e110fe003843e8a17001c2854959800e3322444c0071111253e0038d64928f001c6b84759800e1d624a1c007273924fe003943e926f001c7f54935800e358a499c0071ae524b600390cc80bf001c02f491b800e4b4248bc0072cf90636003818c848b001c1224271800e09c2482c0072e0d23ee00395e291e7001c93448eb800e54c2473c0072c81238e003952691c3001caed48db800e57da467c0072c25233600395e0917f001caeb48bd800e5742266c00709990c96003832487ef001c1fb48b3800e4dfa457c007272122ae00392fe9147001c9224223800e088a44fc00723892276003915e9137001c81240eb800e03aa267c007099d00d6003803490cf001c7fe484b800e4012412d3cb06c91eb611c925e8f4b0dbcafd47a383064a2a3bfd2170a851dee00380ab258624ec91290cb03bd1cc624b84c48d9b4a94361924c86a715641e983530d821b0c425942c8c174634a4045cf815648940ef84392a2916e634380ab0599169e05581de8b0304dc8464529a31a4d5a287c38b247d13d6029805525251396b0290a489bf12e42cb44898cfe112c15086690bb246d2200d2852db21b5420044738aca09ba203c14f0ef509be003819904de4a040a593208803158c22582a12d66150a189c251026e4a4a183c0070bb65a0c01a426fa5260c5c0cc96d91aea4a2ca9c426b8db608e6003917a83471dd40d14237850e12220d1c00728da4a0414885da833f573c0f0417f86fe068a0abc007029657620a1c111290504f6aee816a823f354467940e3876a0f5a070c3b52181037e26d919e81a319dcb24407188ae14a2037c59f1bb901ae44e833480c3053c93086d92d91008e823934880331bc495c40178d02199a005c561252d001e00388a280130c5c958400791ce002c28d88e3000e00240b98825113e002c00c886d1032136c99f92bf09f615641e788eb11c2134482e40098016146c4718825000e23ec46d889f00120064435886d10ee1f8c473815d126604f426d81570dd21b7403083ab075e0e2c16a823904de1e8c18988670b9e226c00b4019a0ea4024373899e801701bc46d88f3042e037c068822b000e227c37f802301c6148c005840711ce01ac273801880df236c479821701be) (ReplayFast.packedGroup 6 0xcbc19880592065396672c8abca12715542a7855d15a14246538855d1759422e1118d76a11342242ae854f14e94226537855117613a6e74d855d0a9e2a5a74dcc1b0aa22a42550ce9b188a1544550506794ba153452c50598aa2153c55c4c0d94be15445b2493fa59e24fc47d4bef87d2002a3d5c7ab0e052fb63748702950f2fbc542854f150d2e16ad58bec95032a04606497392e62e1282bc08f01164cc2815c19d0711409642288190bd61b1c27e4cad898219cc65689a928ca1ae4b4a82d703d242ca2e7d33f284204dc2e750058ab6401274dc55d0a9e2a9a5c8ce9b07162e42808c71720212ace38a8ab292df4cec4b75011898240420dfd63f251206fa0afc15f067d40461d392eaa00b15345534c4f84c64cbc9ef832f07c20fcc45f4947ab52313a285c25b11110fe6285932f04c6251c94a961507f222fa739c3892e3635ba1fbce7311360fda801c53b03fa435a74dce9b1745127e459849ea0030e4c1c889c49ffb0e4453b4fef84c60fbc4a34feb8dfe56227b5cf6f1ed5107620e95c89fd3083c5d14fd7841a284a0a1c46d028616e27b7d36b269e0f9c4664f6d8c1627923dcc3930f71236e49d88db048d3daeae4814f22ba4daa602c5572bd12e361c58391171923865cd838d180917ee99786850bf61b5c4704f699fee228a718c393072229c263ac16f258e45e4b5148e1aaa62382540c39307162a024b9c393072229a22ded28f12e638c42de4aaf98ea2ada509caaf042e2b7a4a3d385128e127c36b827293ab2754a6a8a1318c5343e8cc8d0e84e3053c13849a587162692239d37308e5068e9b981a2880f101ca314101820253fa28ac6ef0a293d9e07791fc973b03fc5ce487b81ee21ea1fbce7307ed22f645e8e85a69e3a12749d34f1d2505fe0fd817e9ecb19c49994e738baa39ca311c0850c4532a636e8ca89e2f0d549934d619ac2199a783c063217d3c0603192d28f23155c3c8484d8ac621321d3c719074d1eae35d87aa825f07ec0974eff862a5ca277dc4b92eb90d0616b8340920b022c482473b81ea1cea177c64b05dd10fe047843e9deb158c81540bd83d202f2767c6812e092e7e2b1929a973b07a4b694aab8d0251aa282d3550a09142e997850a928f4cbc4a348ebaa4a23aa466c8cd1d1d275655589d5042e2b6a54ad1792c8e05b2501d44d152a2e724e3ca0307260e2c4e349c993920e544fb4b8595060e545c24aa99aa62aa2552cb9f072a2a92606cbdf071e2a0a501c9c9071e280a604caa9071e30325ced44d181122f69a788bc95472e741ca8aa29d9b3b34550839517353b361c8839314dd3b067608c05071e2a82760c39307162a4275ec3dd0e853aee11181da883b10749b54e919476152c5214061a69e018474892609d63094419695010be529ae5358551171d314617c9110989f31446274c0fa6ee2bca2e7c3cf0b9d2a6e7588a9b0726303a638cc710db53ac61c5838f1555085636e82152d193a160a780612d92099c742484b83324ac21e2c033078a212a70ac55117fd363eaaf8af09907234c31d8c829027099c4094c839c36103445f4abb957615746414ab3a8962acc2ae855118dd31d62a58ab8958f2b1c63a8e1495671c64a258d8f15652fd65fa8eb09d6f29842ae8b429d6708245884bf98dd21bac5fc4eb198ee15745644eaf83f64352752d2572e360e8a74fc6ff06dd32cea27925703220a64075419b833632cc2a186d92c1932ce0cd8544982358349584b9598220e441c58b948e671ccc2ba8cb2958f31d45634e7f9c3a39fc5554e9d966618fc59a4ba79cea29541c88a4e955b2e9c53d839115592e9e1c98395174d3a6e1c68c0c9d27053c9b583311d230fc41ef88be9d1f0cbc19b814b117d3a360ab83349cd3055c45f833097e339a42ab855d17e13106620855b0ab22a82745d4e51682155c52b47a5824a1e92744c32f066233b4b93498f8632263a2f8c6c70be139a654285551511399e734855b1ccd39de73b9717169d3a1e571855d1925394672882c89d0b097c4334e838d0e4742740ce81157e153c56b4e818aba15446434bef8aba15445f74abb95a6153c55d4e7f872a2e92641c551190539e637287269827304c1c58391172d304e5d4838d18252fd62ad8559157d2fb65fa854f17d939de2ad855314bd39d61ca839315d9394e2af81a4867b0e2c19e460184c618022fac5f51ca539ce1f2970884ff4c7413f4e6d824e054a735c05500b20782731c39107162baa691c5571a45209e625867b17510826731851b104e082431d8e6b23ba0f3c1f58e6d0c822d7c8a28b449cdb2d848a28b46904f209c33e8208904f08242e886fb062a234c31d923b04be099c3158e6d16962d342bf84e3104e507c1fe911c9cdb082431d923b04ce097ca5f86fb062a234c2e8862b0bf20f3cab3942116b2594c59f4e6b96a619045aa4e699676157452c4e678ab2295a718c5d51c610b8631d945484ff09fc17082c89cc7082431d8eb907de477272dcb19071a2bc272cc5510aba321272bcd310a19191698e86449b7736ec2a98555167536ee6dd8b4e9cab522c84890349483275c10682131481394e28086da9ca353841654e318bae34c2717d2770b2d38761c8839314f138562ac8abc98232e9c1c68c109ac719dc74f4a8f951e358c1c783951715384e019802104d138262bb90569c07)) (q (ReplayFast.packedGroup 6 0x2a441df8315066a04dc45e82e121fe21b440c886b20161b9494d84ff09f6156426d8b3ca5372d4c95e8b54877f2a4437f836f077d43369fd8b2b15e22d54aaf941ca1574c74aa44a91a1520fcc94a8a91062a42ac82290cd252542ae94a85d3249242aa866d0cd1a3257fa282c3150a092a467f586ff26aa2a4485483cf0ba62a3c2de82e121fe21b443587cd1032402c37287270d124b6c4b08287254a0dcc1bb929b14a14a9658c942116394a6e0c28b08a52f15d48dd50ab9cce2a3ca2a863b15772ac4af44a919522569418d839d02da0dbc8554a91a54a4a6c54792a50dca569418c95c71c064a5c5488abaa54b569418d8319116642a294dca8f176a399c9a15297951e2ed49a15287acda4a1c14e80e9277542ae8558e96a52b0fbc854528f828a0c5412d815712363614912528981a6558293bc09f298117d693085f5227d49a66768de1a45e067c02a8de081b7033c06d830926a143362e990cd215149963408239011e0b2292fd355113642a2016c029005a13c2924c6832929491e03f904f059549164f984c113c948fe1c993cca47739749495233ad3e5dac334498b862e0e24b8d898aa45f35d4a9c430b8aca065c1855217a69e053c03583f107be475e2858034991733343398c8aa36f46dcac04f6fa3ae2cca2fac8bd1ede3a1419385f4a3af2ca45988353165528f651e91d716f130e661c8a9d237628328fecc990cee33428f8ca5f071e2c7a8f7c38b0726294a8ebc673273130b632696de95bf30e41c78ade959b30b41c78acca3a319d43388af8a38b1374ad64c778cee31da688c6d50cc930be1f590a8940f445c5038c191a2230ba504ca0918362a5c6888c36947b19dc9cc42818cfa0a0451e90bc95632ac457e867b168d46de2a58555167d419e83385510ab62d328c3cae12a0a1c0a88ecced223945ee31d91dca2ab45545dc867317b92ac633a867315dd2a7e54f8ab1071e30528b0c2951ce512369d6848c98a71b846294e538dbe4582706ce53006933fe7068cfea2cf0a4c1644a9f87260e2c54f4d8ba70a05446c551558cf619d464d4e9b862e4a4c94581cb19813976767805319813476106904299f333e470b8d1d02ea3972666cccd0cee323a550ce9b1ff62a82886d12528250efe2e9867d26aa233419783bd077e1b4c8864e538bb6394a32fc2390cbe00d2680d0d7011e08e468080349c07380c698508981ca54ba4ffc21713fd3a0610495e89b174cec6c54e15a9e615342ac8c8494e329c42ad8551177930f670a8a8c97272e4c3388679172d2feeaf28bfb1ff52e4e5c9867518792a4655090890e7a3a02502c6430c162a448c38a0494e329c42a68a7487c746640a88d310cfe0f8a730ca7d042645524ffc20d14ed27f64fe89fe95c32b8433a867918d52b865d48671174928668b38a19042e2b82690cd2102ea398253fd17b14fe2eaa6c5c2391b1529fe8bd8a7e943328648b38ab0982315c434493d288e706646088472a33b4b1c95881ff070934a62ac94ec87bb02ac1ee8ac08c4b176496d901b0c61047e694811f02ea1892708ce471a2b3aac0b98f24948b02a401a49db948a276a681ce111a2a340a8cbcd4f1e4a05e47234c979d42325a8aac6790ce22f4a32ac5e10ca927f68aa867113f9457e2ec93d925ee19aa677ccef10d514368af850c94fb19c433c8a7c8cab08e432a808f21ad3de69b985db0a8137868cb819e854b3de479d82a51bc1465e05880d3073d3d761ee867f08921344b924ea1871a0e4460a4d5d8332159427684510a89334e07494d0992f2e641c58baa977f181c3028f5c975b325c5df8cd2971b37ac7ee84631fa1197e6ae8c948cab08e432f865501b63a82470cb8d11c129fe1c98a7e92eb25d433b86791759394e22883cc98e70f0c20590e8977f19c433b8c9a85935c0c1644975977e19ec63949278062394a48ac975124e2452718c55f29b92a8e7188aa2a3031344116c67f0459289e36f86e1144d45ee1ca83911561459e107820d18d1293631e8a4c992f19cc3388c96a2bf1b549ae8866948b29141098a18a2bb179c6ce5043a6de19cc33b8a489903155c6405001862e22fc6ae9042908f1b7c42349c9a00227221f1c3e304db09b48e84a1594822852784cf090d623c82701c4511c05410e36b8c95117d394e2288e529447288c2ad854d13a11ace37686b29d43177c86b90430d39325622491e497b357ac2a04bb79a923c6c0bb8ea0976b2edc33a86730ce22ed25dbcbb717b219ec64a4bb78cee19e45db49ff93fe455633a867914913c46747825b04c239a2474c8e91d2d393e18d81709c97114445f4e49a52a098c36b96dc9c233c440bc81771c2134a67278e4b1c9117f62fe887d0bae17540ab4d159a523452855d0ab13e945461ca95e8980730f45248c03086632e251ec2e7202659b2282c5052a6d28d651a857f14794516bb8913301de376a891d1230c0e18247dd51239e9e18147ac511da886435a885c0370ccd35f68cb8d7ca2030bac14e50f5a1ae16ec01b85df2085435e3338669012208e266ac67519a9433602d8e6ca1970aec1c44c719e5e36d41528f42804300c40108152865304dc1948c70a183466418b862aa17f00ec01c800ea17303dc10f50b38a263eea323d5790c8d42ae589815d16c532d640c93768c8f32d42bf8646874b080c1d29210a143) (q (ReplayFast.packedGroup 6 0x271c0d88251140e1c5c87987190bc6096c219831b0dbe1b9487f901910da21ac43a88451056402c41e85f30c5e0f3c539935f1412272c55e8ab72cfe175a4e5c6df0bc60c6c2198a0721fe21b44e381b104a21c5c372901910d6402c3178a090e324b4436389cb2cfe281460b49cba1fe21ac41186c71395282638c8717157259fc60e4a078bc606c44e3825b04a210cc18d8a072d0e348c562896f0dca43fc9e3901910d6405c80583cf0c5e2af46408ab6940f178c51e49c78bc610cc58185e308660c6c4e349cb93962a148328ab4938f295c7458aef28a64542219c31b0cee10cc321863f0362271c130901d15ca320c4e491f12682280a4e4c2951c1e1a6c75249c7974e4072219c31b1392281c504868103621bfc128867721e61b9487f942910da21ac2e38845201617cc31783cf0e5e2354114836f0866271c9ac839315124a5c6054a89873a30241c593951e25282634086ff0362094433b96870a9245da503c31b0362094433b8e8b2d0e217450390ff10ea20f4372901128ca15dc5524a079552354c7fe49c9863619dc0d88251158a5a1c4e486e50cee50a4380886d10d6211480585f307a618bc54945d7940e2822219d0ff10ea20f4435882320161b940d8825b0bae4d7c55e8adf1512424c21995b495131304a328d05141715dc565443395122b34505843313a5175e9ae85d7157b380c0054a8b8aee5192317c681052a428a2ebcadd151658f456a431b8c5e2c0c31781b104a22af434086e521fe0c6c436886b10ee42543e6900b0fc61a2455f8bf521e6406472c90a31c1e0a1c2eb4abf8c5e19c455f8c4b1a3a55f218dc1b1157a096c130855f0d021bfc84a8d570d1215c4680831b2d96562a5fac1b104a21b94af490191d82171c4824abd836209445da862f1d9a5a1c372851b1882424439e8bf4956f43fc435900b150a2adc840857f156929ce55e967f183d18be33b8a730c8618fc80e862f166d2b9674e839314c529ce539851b0362098433b82510dca43fca14886d0b8e21142f983d31cce5a1c5498317052a4324b8d92a694e7146c4e4c6770362094487f886d108a17cc1e98aa32615241618b8295251630e4b8d8031034106c61df81b1168613ae27583bf03622a6c91d8e7e89d70efc0d88eb7120a06c41df8eb7077e06c42758bf92499241610484eb2bd123260a0833e89d713ac46481b1077e1c5448282090e2e27549d049058412316463186e90aee275482a48c989d619cc0d883bf18d60efc4648905176923260d883bf15ca502c65c914b208513ae33986ff2b1206c41df8c028593225ca6141b1836247bc70041b1859238040d88315066a4bfc0a8938524a20e4c1c891f90e3239744e48a732012565c53a85611b160d3c831851b060e27fc2758a76859338040d88315066a4bfc9288a03201221b4435882b20160e2c1c988c914062a3c0a893850e321a0493282c90526380c3b28d652a3a3fac7f952ff9c0206c410492ff247614a455152ff8a522a4a928d2511c014bae374860a9d9f0f4c27e4e01a5d6295c0d892eb04122ca49d0820d13c9241618e8cc11d9e4a2c92d9433120a00740fd81a12c6653a42c5844f1c014bae97f8e8b25d54bfe28d92fea617399c5f252ffa5fe06c2975d2eb03614bfe73392eb8cee3a0296ac55d2d0d47be766923b1d8106c60d886ff25aa56248f752d58362494652a838f1cea48ec58a4cef850e3fe20d8ccef03622c0e3218b46836333bc9288b030dd62ca438088770fc621b43e68a570dfe57a4abe81b12b1243c458b525199de2c0c3758b290e020efc3378bb510ee1f8c43687cd2476494458b4cef8cee33bc321863f203b4b5480e8b36a5ab1574532501d94ca240447f8aa099df1bfc5f28e670aba153c5288a5d2b121bac5298cef0e012f9633b95e895431b74a999027040e0844550901d05ae12949a54a8995120e3c5f24ccd8ce233328d2c6a92129424684885590ab629ba8d1c137204943261319446a0c717848644f798aca3de2557d093155d142e00f850a99070c5464144fb83fe13ea82cc67d20c5348e2a590588bf7098c2fd4c958bbe3252190c6ef1a45059e19081668d8b0e2c36250698dde468a75dc5691d7534268cc8d08a0530e2c8344d7b81fe40a227dcd7b23290c1e27d8306a0c703a4a75497b8dde469218fc31f12f52416083890498730beca748452986758342cb4889806205144444adfa1fe21ac805886d0dba4f1caf48adf186659fc546963d15ad30ce61b85751871282e6198acd17ca418c50552d38dca30dc6158a9d294a2832968cabf2cfe3082962c653086d4af657c864315f94a9618b888d0332001c135529b87a617ca27dc08d0122150a13fc4fb04fd433633a8673173542ae6c78b549fd71a24b324d618cf6321a550c6dd0dca4ca213bc27722150fce1f983e111c52a4661b942118552a1e14a8d60917b3b3c02b8cc08baf2a84543448b88962584874973f095a122a27dd31d04ee267a1dfd0a90ba60b8421496dc85c342a41708a910dfe0efc8cc85d725260c5cad286fb224a055c13c90c8877f2a441709293028a41148cc85d7062e0efc85590c911650efe7f582e1a1520f3c54883bf062a0cd427d86fb2aa64d540a2826b09b204dc45e82e127f6396c86643bf877e42a227dc4fb2151175e36b85d50bae3a3227dc3eb079e) (ReplayFast.packedGroup 6 0x2f441098ba49cbb0824b434cef9aea510a539c19b09bd1b263648cef2145238e37090608337159433f844b11c65b640cd86d50b2629ca72cd1b120b24bda717c2512b8d38862bb855309b64c4cad3888f112a206441e955d257d38361f78e848f830e2c3e04e039be25684a1e42c5a5520b142c94a0788c640b4507464590da21ac415900b140d03ce079942e84ef4c7413b8644939327244344e01882a47726f8c49308ae3fc26dec37d25ad12863b787ef0a261284b8e94089b1700fc03b90b101ee3c0a6c2c16d02de007406990349acb4f04b9f94a30d39358e14782cc9a4b2bcc59682f916c1348e0749140934b2bdc5798ae915da26945754bfb83c22fec0ef4d1dac0e03948174d178e5a405265cd3ad08a5320e1c182e31d4932064e1855b13cd31ce36f86e116a131ae585815d16b53166069921e987b2c040ae8b2c9873388469281751cc930ae8e18a64983f1c7c06581df03e25a8260ec4ad0d392b563688ad4982f3d3c2508f549823082484a4c0da4e6444c1654c0b95f20be45bc4c099e163ca479686a91e1d300e4808e0c980327cc4ee82f913c50cce13191f885b30c5437c8333211a05240b591f8846b08d416c87ae97db4c74af68382941715d450546a197da301c35094f097f32fe49504bfb83e2581a5fcd077267d209e866882697eb1be4396871289171a0c2e9848a97d72e0433a8afe97d3174c4b04bdf8aee2f662d192b729692b7611e8644958b581487a4ab98bbe345c8b0493b8df62ae2430c6df1ac51dfe1f4893b244a12f4562436384f22b72199c315066642341b1825b23f116e62dc8b4f0a9a2d922dcc54b2b2511b62dc846d079e0b7c8fb893a8c5b158c3bf439f8df21c4c38f871d23f2096c130908d062a17644de86db256639b4093862b0c5a082c09a8f11251e10dc1e484d705f6034c1cf927686cb028c08b4333862a2f24314833319da05ae9098861262a0d94072816a97930c548fc908d029605148ac92128c533ffc1b1c3632bda0d9e1b3921286c70d941b1862923552e4e4f283d313cd1ca665d8728971315b40a692fb2d91113622683df2ae92c0e9e58bd895cb0fb4053938a95bf333c2aa8c9a95bb1be456ac6d50db24aca3d0c7a11ec92b36224922495971a2c99a460f8aee183a562c43925052afe2b08abe955f424c5574abf89ce2f62557caaf1a46320255cd4e30246484a30fd38b21060a8230dc29313811856148922c84931bec18a8eff214204a4a7183650c36187c30a8248956f1a046c29230955302a41f68ac0954309e49094a89adde19ac34c95f2950b19c48fe4a838ade029ca494a6b85922a0c5018a6b0cfe45b4961856f015607740928e6b04b616dc46d4a8394d619fc1648a830b82408a541ca6b26a61bfc1b7867f059215bc2f18f5d1d1e1b94735911d20ea1a248074a81852616e2539c67f207619948f280a1131129ae33f82c90dfe1842511c4490069280e055867f0ade050c2dc846d25860774147829323ee049418493612756123a455c2952992325445588ea9393446497844df91c61b5426f49c78cfe15bcb1c922508923c424e0c5652b6e0c1a4b9cd391635250631c84210c6124062068c7291ff219c13548e3889656ca26fc56f08962584b6c819b09bd1d9612890a30bd9001e0cc8565250235dc00345d794e6238a244c18524e110ce84a8c111aad0b2618d86ff0bc610cc321863f1d665afc59b88ff120229941c982c916d615445508679257a0cf4592831713910b261c986ff0bc65afc2ec86431d66281454282c916aa223c592855b08024d9495e44338dfe0c6c2f1897308660c5c4e48ab70dfe176455482a0886725cc2ec86ff063619fc87f886d10d620ac80589c112821cbc2eb87231d06152424484330eca2a4c6048a89071e302c26e8a06886743fc436882b103257a42198671138e2dca4a0c9c121fe21ac80589411502280c1c9838b1aca4202501c9411382355cadf8a03071e15fc5534941938243fc435900b12e6176418d894108662c5484096f31aca083428d92d3144652da4a0c9c121fe21dc3f1886d0dfe0e7418d845515064e841d490951aae07a4179868909a20dbc9db8fa5128225141a045d793821b944b985d90636178c54785d708662e4caf48a6b1aae3594adf85510e7a30da2ebca8f138243fc43686e50bae2a0c61e873d15d127064b985d9063657c44b04489950212224b9c9730dfe0c6c4e0831708022ae2541c6df17d22fac5ef8a830ce2501a54cc5b1250925ce5d3831b0dfe2a64397917f0a92175c7ba86e50bc6461caf48e612de5175e4b985d695331bfc2f18a99156e270637f85e30ca60e744e04a99863619fc2b3848b0daa55ac942476595020e4c1c587652c7a2a6255cd1612b152ade4c58aa986de5c0254ecdbd0c1a37c2546cfd50c1a3d8a502c51b14090b265fd89610faa1a241644a89954e58f45414a85a98630448404a75852a3a92539c29b11d5282605483ed2715281eb678feb27052816225867f09ce0fa4933969103fa38ba4e3c6e5186e2a746158575267e49c40d59502891357a433889c688030a5492c84890801280660685572a0d272e4e5854b0aa229da4e5cbc90aae29d24e3cbff151a30042ba91bb1401175e87f886d26ca57a43388b88886743fc43687cd212a0dcc344828725b50c6e2f184331606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c6da8d2d1c5a0aac8f64d85835206b4765812528310aae0898efd1b0a3d6473880ed097a04547a281091b6a043c6968e2d055638ac20d8e4685571d343cc87490eaa1d1c0318ce3036a48dca0196cd043608647b382ab0aaa0bd47a1866121860a147a84e7183d239847aa4e479e9e38b46c28f5901a6391a730d31b1e95391e3a38f4b26363d5425091ab1cf539163308f509c5b043c69681131dfa034c6ea4db1a15e05e49008e2a9b0b36146d88f4d022a3d140878d2d00c604246da81131dfa12940f493b90e9648d2714cd2d1dfa38468f68dd5a15e36ee0bc8dba9b63104c7a784a3022a3d1416b810f1a5a018c0848db50072020c0898efd01da034c6d893b90e963c1ca2f8dcfa15e36ee8d58e2a9b63044c77e81e91b0b3d542d7827a98cf500c7154acda17a54fa44ecd090b73068c2b88cc886e736ec73b837309be16e21b9c5b918ce36ec44e844b0cfe1c64566868927a619a42b882872102443c1b94c6798ce16e42a48e771b764d1c641867f0c220d8e37c836d062a47e4846805906c605aa379c6f30d164faa6adc44b1cb1227658f855316311b3e055938b1906112c3438961299e19a436a86d70d9e0a3cb48889d12361042672c65f047e356a1c3c199052a0e1a664c2091aad0d8e1b68315127e0d8c6974c83832e13bcb484c67960a154c585446d8bda17ac128846c8c371a04167918b014a186a566c6f10e321c9c664888e942b176c47d4a1394264cda4ebc9d714290f9663392c319f604941f2489d8ade091c44e853e87cb0f942e9948f26aa0764540803487cb0f945664c6784c6050a1c3c38728d901ae2b6814f00d531963ba8317032a582c865888898171c7c38e809f2dee5caa5becce52dd1236e34384cd1506236a1fbc19d07ed2a1e2ba94b11fd6450a520ca7524b60bc46874a0781ee42d24d2cfc921663a8a4acd1c1137d22f618b8ea491030c5c64148798e2e460c80647fb8aee534c989426f895609ba39dc08723a50eeeb1d83ba8b2b40fc2ca45fd8d4a131a2e2c5250b1d0eb633886df05f20e441ad90e325561f6c2cf83ac878b1a142e991cf052a42a454382a111790d361d593e926010b56b3490f6858f098c1df42a58c524232132d5b1238d09766058b3283b3099412e8034827342fc03b40e18db609040988916819705dc858405180d2022424d90dc809310d402482c701c210c47ee82090196234c2158fcf00a22ce4196820d1e7e299c2f385fd16f5032e03f84311bce01441028e4302e606d47538a6701960764ba48b392726085c5ba404980a2012421584bd058e04e403f8b8d054a43fc435900b0092171416a83c5166d0b5603f84bd08560b540248205042e0d348d28b728b8b2d1c1e2c6a91cf10d362b3956b0b890a9603f8b4905aa2ce410b8b75202a543209cc6b104122e02024c07f086210ac21a84230092413c09a8f951b9e3e3c7cc8f911e8e03fc24a8609140e283c10795fd0fe1012621184350856038421882c700fe01247a08f3f1b623cd479e8f3b210e118c5208e2928060d343ab8f3121b6182450740498856038421882c700a210d421180491fba3f3c7e98f950412179c8438e4302e63a9c1a68f5f0c122deca9e8b7e8093108c21a842b01c210c4163807f01fe012409c90871b9e3e3c7c880430bce118c1da8d9d07b2180c30487eb1e8e1d5c1a6931d054a486209cc0512b8d01261028fd11faa3e646f58b8d00920ed484380831c8e38440da9403069a3f343a98f6302724c4216ac71d0ff50b1e070805106dd0a969a2934d0e75038603f8dd501e210c42158fa51f3e011423180e11c76500c3ab875b21b61fac40a843508463ea47d083b51ce103862188fa500fe37542158f9f08c6013421a8423206a3ea47d080d5021a12541da8f830d62429c40790db0fd61014a1b86032d8e4c5479c405181c201440878fa500fe0a9408696011baa3ce42158f9f2432118c3ab87eb086a108c7d48fa1076a50da028c0e100fe37541528f39206a01440268f9f1c7610c421a84231f4a3ea47d083b52d590a96070807f209e013c09a9035021e0a94290827b1f4a3e0c6ea8f4b1f4e1ac404182c6854b038421a8fa881c30384152864f026a1bdc21191ae858f019c16a8d7a854b0db4152887901c218ec19a84231c350a966c280e110f218ec21584310dee433c84384230a3e03548d7863b0a421bdc301807f05ce4ed413e82c70e760f1481e8fff121626949a282a51efe3dec8ae8dc290f31c44070860300fe37ac7a088791f320aa444084231fa9220603f8deb086210ac7ee88811fa121e610290871c220db46c240e180fe3194388843108560db46c28521084621e4716804d219e421c0a280cf12b20354141827b2e7e39140708fdf1fc6167c73040e196fa3cd47a38f8f01c23e425becb7d1cfa319c6354b7d8d4e181c5be4e459ec63d047e88fd501c23f92716c20503b24a4c19a81e11c2221f4a2e856525ae07f47308e45042e547a43ccc6508460814388852106da361403f804f026a0cb481a8e2d03c238442b2904b2e7e391443c87329c8b39140b98ea89ce3283c1ec863d214d39865b88f5b16dd38b671681731cf9319e7b0859f1ebd31962909714948338a40b98e708e773cfc7998f3d1b6239c479d9723268a1cea4ebc9d71482083c6324a139426083c7eb8c6697a3) (ReplayFast.packedGroup 6 0x3ce6da8d2d007204247a9849501da0814240811701e61d5c3c387970ffe203c17981bd1e9a062c262922308aa116c10ccecb2d6a3d420c5c1091ea603b4671859b0b42412c29281e308b6119c7a8853b1d9606b40f282192dd2062a0f1c0ed01a6500c04c892f1c5906f68f687490fd21d1c3f78039092a118c8f5921925fa500c26380e3037606f433a80de80fb02d40818107020a34b47a280f300fa04247a980b5018e3d3c24a80ed01ae1d4440a81e30992166c9088f4a83c702d40638103020a03cc0808f4d020e3d140848f530d6207362148f568203041c7a281031a5a04247a98f4f092a03b401f8e1900ee180c3a8874b102a04043548f59236a3d2a080c1091ea6041477e81071e8a125403480ed2d1613247a8859b12ba3b2c04281e502b250bc30c40f39dfa36c469640c7816a15c40848f53082a3d342108f57018e36d408181071a5a3d1491a86b10e9e078c4288f512d3e180cb4b40c781ae10847ab84151e9a04247a980ed08c6031c7a28111021a34b4080810f1eb203cc2dd410f893217f2079cf4d02123d4c2318093016a03b431080f31ea2124c262859b04f5040677e880f101a1d2c3aa841918cd03ce29b81cd045a412a063c0b5082a3d340848f5308c6024c06b84211eae0bcc35884231a5a045c08085b32072078c24c8f511eb25a7c29b8620816b04247a980d701a603547aa8497016a167c77e810b114604446968db51e8a031c7a780f3084204060848f5301da3d5c97886b125c103ce05a80c71e9e034c06a80d702123d4c7aa859f1dfa228c0878db4818f034c06a80d702123d4c7aa859f1dfa228c6da810b1a5a00e40888f45018e3d4408084550982118c0798f4d1eb24eec16b87bd1ea6118c7a68f4505520a8c04a8f2f1e86017411f89c114c904060638f5101a6035406b81091ea6167c77e88a31b6a020c0858d2d00c604447a2810105463d0c3308f590afa0d02080c0d301aa035c0848f530b3e3bf44518db50216272469640c782123d4c2cf8efd01a6035406b88a31b6a042c6968497077204247a9845b087a391c3ff40b59eaa031c7a780b51b6a0a9c77e810b02023a0c7a84101821634b401c810102123d4c24b93c501e704447a2810b1a5a020c03481091ea6125c07680d308c619847a68f4305a603cc86387b10ebe4ebc0f68e7b2e963b2a079c2a305a601a414592cb045e3cbc48b8e4701e607b40f78ecb025639ea153c08300d204247a9849701da07a41538d7b017a43744058481098a34b4231810d1e9a3d14358842d1ead0a9e08081091ea6125c1538d2d021a3d141698f4b1e861194407880d21b61ff43308f510772116cb398fc10876144c76585251cf60dfc0d3446582123d4c07684c508b63912153c1e902021a240848f53092e03b406b8ce3007212043ab880f1062131422a845b08ca119c2318f511e9a4eec33085251e8616243779329054e06ec04b448180e60814069874b1c2104067ac81011e8a043469681111dfa01a40848f5309021a443d4880f0d2a034c86d874b2ef247b46dd8e7a89033bf404181091ea6034c05e87471c510406041806902123d4c24b80ed05ae0404405883f223607bc0bfcecb02c34f2c73d40b5818e3d3c0348f5502123d4c08381051e8a3bf40bf8f51011202d47ac82d70d5235ea05acf51020a3bf40838f45020634b403481091ea63d5424b80ed0e723d3405a8455014212042628161101a0b4c3fe8f4b1e8658d4b598eca8e73125c01f8457278902d67a881051dfa07a40838f45020634b40848f53016a3d0c1698dcf0e7102d602b8f51020634b40848f53019e21c473882bb047e02d4a2183e11cd139c669694e71e5d21c60848f530e8e1fbc6e7913a82ff041477e81e9020e3d1403481091ea6125c076817f2e7a04047ab8f590cc23d0ca178e7121b621c2738c3b508523d32438c1091ea6041c7a281011eb2040c69688711b9f180cb9f417f820a3bf40818d2d00d204247a9849701da202c6e78e76818f3d54738817f1ea2031c6da8dcf820e373a063cf551ce205fc7a880c71a5a04346e7cf4505ae0b4c30ccf590cc23d0a063c0c702123d4c24b80ed0c323d140888efd1b9e38ac0bc81b51d0b46a48f646198c32203c723c74b25e1373e0848f53092e03b420c8751102a391a20cc07301a610648f6417f82123d4c24b80d31d0a203c406874b0ffa1d540bf8f45020e04440868db51dfa34b422d94031b9e47b220cd1ab215d05fe0848f5305a63d2c7a18e8f1b6a05fc7a692f1083234b20bfd43d234e149429381a902fe3b2a747c103020a34b477e807d28be42bc8d68e2a9d0b04247a980ed098a116c22b8db51e9a041c7428f449ce304247a98f55092e39c46da8103020e04147a286191a5a018c77e81091ea6125c076880b1cef39dc88d90af27963b2a73bc063101e202c3a580bd000601da30cc1091ea60404b9e8f591eae1864b9f4e7182123d4c7aa849701da020c73b8e7b00ca07bc41f8e709cef04247a98f55092e03b406b80d5019e39dc77e810b22b634b47a2803900f24f143a88463102a3d34742d73d082e3d5a741cd2d007204247a9849708b64f1273bc08302123d4c7aa84971cee02f40318e7d884634b273bc1091ea603b4738c80b1c8f1314087c463021d38b67158d851ea10aae3f29302821f10547a641098212)) (q (ReplayFast.packedGroup 6 0x3d0a05ec0051dfa041c73d81f31b6a000400d8f4d085634b422d84930179041e07681a91b6a006c7a6842b1a5a00e47a280f502ea38ac02d84291eae234cba287490eaa458c9738f671e5e3d447a183bd020708fc73440ed80363d340e6801b1e9a10ac7a2801b1e9a36d40028efd000234b401c97450ea245ac20a8815182e5cf42cd8227019f07d47a540bd80725d143a4875501ea02649e281a90b36089a00dc01b016b001477e91d51e95006e00d8d2d1e8a36d472380a188c61d5c3ff880f10d2453c1518f591e861984b4e8f50803736d42318045013a006c00e804f1e5e10d47ab85e701423d14a0082550eae005471140a18832118c02280051dfa0ff41da8d9d07b2448c3f388e70fde3d5497e851300bf51e473d400580020014696805f1cf605cc8678e2a813b000481a405fa796017a03ec4311ea5017e0028d2d0002017c03e409b800201f68ef842b1e9a3b2c71581ab22423d5421884231ea6305c07f859f020201b603f8db480bf0014696800110b100160398205215e00140ff8f4a800b01cc1028dd48003034c002809b000236d408180b5000236d40818d2d00c6041c7a2805f1eaa026c77e81e902123d4c2cf806d092e001407680d322521d1c3a687511e961e6440a8dbd043e1ea476582f72235000602f8f5501363bf40848f530b3e125c076808301421314406880b10221d543cc807d173a02640008043007202f47978d2d209e3d1417a809c80fb033c715809b1dfa01b406981a9035a01f2050c1091ea6118c0508f4c819f04247a9805f1eaa026c77e859f092e03b402081b502023d34050958f0131028603681091ea6035c22a845b27763d4204dc05f1eaa001406b80d301aa228c0888db51e8a028471580cf0f0e026c14f82a303c63d0c76581ed04960a740d9811d2325026e067875701a6035406b88a31b6a042c696803900da04247a980ed24323ab404d8f4d1ea211549dd40cf814238ac06980d501ae228c6da810b1a5a00143a591ed02ea045a050c06d00be3d540028d6d1d9607b419580d301aa035c4518db50106042c696803902223d140848f5300be3d5424b8f2f25e24514154874905ae0b4c3aa8f591e863ab4722406d80be001436c81091ea6149403680a11d9615043908563019e36d40d681b31dfa38ac0888f45025a016402d8f2f059e3d34154846315dd04b6002852500da028476580cf1b6a06cc715805f288206a436b86d31cd9033e02f80050db2149405085471d9601b406781051dfa06ac71580531c950286002806d03523162036c00500da36d40508efd021634b4096810d1cf604f4b5c8ecb025e3d2a09ece470f0d04be0888f45021634b4002949703c6071444281751c5504b602f8f55000a07b40f78ecb1cf63d2c1aa92c6822f39ec086c12d28f102860368db502123d4c02f8f55092e001407680d3040a167c0f48f4b014239ec0808f4d021a162441a879b043610ac857410d80be3d5428984151e9d0406231958f234d02d60b890ae80db0014069806d1e960286096930880db04247a9805f1eaa041477e859f020603b473d90af209a1e5c3a5818a80bf001408480ed05163bf408b805f1e9a01b4696813d1b161d1c3a687830f320284765837b2b3e02d46da828b1dfa028476581ab1c56014c002805f1e9a01b409e8101021234b46c587470fca3d4c0678525287a3d441e188be8143017c7a68109051601b409e8d2d1b161d1c3f280a1000a3d4c0698131034251f411740b580be3d34084828b00da04f46968d8b0e8e1f940508efd000a3d4c06981ad016a3b2c7a8813103421494a1e406d81420a2c77e800501a6040c6da812f00be3d340848f53020636d4050800505163bf408b91a70ea61e0c7a58f17292e567c73d806d1d95028602f8f4d051604247a981a9021a028220cc4231e9d02860508ecb0352017c7a6800505163bf408b810901da34b409e8d8b0e8e1d343c1879906f7086c2cd904b1e96149478b83418312048473d40a18352017c7a6800505163bf408b86d70da61b640848f5301da03541a08d2d027a018c6c591eb0e9636d40838101013e02847a291f327523d0c7a88493285d0d060d4805f1e9a0a2c0848f53021b04340818f451b6a118c8d3875b102a453c7ac85951e95017e02f82a7885634b2097c1ad243e3b2a08bc1e71e963c5c73d40b5836a02d2079d0491d95017e1458efd054e39ec0f38073027a018c00281091ea603b420a8f4f092a03cc0838f45022e1d2ca178f43049604bc04480851ea23b2c098805e825f0014039828b1dfa10547a780f3020e3d1403182a71cf6079c0848f53092a03b409e81170e9650bc7a1824b0db2034c7a581591eb20dec77d8131274a04ba08bc073000a04247a980ed00ee39c401d8116854f00140698171825a0c540b8413d8516001436b86d301a604f4857428b81ae45a2117c525045d078e00286d70da61b6406a829f0546078a117d43d1ea108b601f83b51af1078e8f98f42831744a46964117865638aa063c4931ea102d66c28e2a80fb35bc7654005816a031c7a7807d1b6a045c0c58f4d02123d4c2318004831710ac08b400582163bf40848f53092a03b4069827b2b3e166c29284c5101a1e143fe875503c624bca0180051ea238ac29d8d8524023b2c7618188822f02d403e80d7018e3d3c07991691df9) (q (ReplayFast.packedGroup 6 0xa7c8ee8268802b3d5c00a8db4804b36d400291ed0e921d540008f2f09ae11549929401053e31c47a2912f0049005600291ed0e921e7407780991e9a011400d815300b23cbc4e185e704b2095c04a801527e5041e04c8f4d0046006c0008f51020e048c42c8d2d085e3d5c086815300a601640858db4821b02647a68001020e2164696803f1ea200140d4810d1b6a47b4077845d23d10436083812322423d547a88023000a075c0e58ecb0a86149c4f541079cf6041c7a8410b9e5e179c9f6410781323d3401180050862106c6968f4f09364534011841b1e9e144c0838f5482133d3c00280f71c3239848914107804612ac20d8f4f093602647a684311a5a00fc1db800100f61d1c3f2823309ad01ee696800500f50266212802280f303fc002803923da1d243a687550f320264973922308aa086203ac0ff000a44e440740739a5a001489c40239ea600040118103020e3d3477e80ff000a42c43a8881500e602f403a8f550b3e1cc203ac07500f102f6000845508c635a46da4075800a01d44e78a2c80eb006c0f380051e9a42c43a888150e9a1e6407f8373026e000403a81091b6a543c6b480bd27be115451290b9147e132c1c9867101bd042600290b10ea220543a4875501fe06f40d68f4f1d9612d40fe8596817b084c00d933d004200147a690b10e9e1efc07f8373026e0004029950f1ad2054c68c88bf053e4f7c22a81291d960cbc84180bd035e437c7a180df1e8a1abc16982fc80eb001485887470f06006c09b89cd13a647ac6da805302a6346408c8ecb03120aac8354073800a041c7a690b10ea220543a687990e8e1e0c3b780731dfa03fc00d8137035247ac6da81cb1d9602140f2821b0b3e3d549008e7b24425ae403a8a292d1641aa083cefd000a041c0848e7b024644847aa859f13d9042620a8f4f085634b407f800510f6144c7aa86130b1e14940f381a90f125ae4765819920fa3d2a083c4151e9e10ac696805b1dfa03fc00d800102a6346408c812902463b2c7618e7b10f6144c7aa858f0a4a041c3c48189035a36d492084752485041e69680050c25008e7a9801b000a00040838f4d00b610ac20a84291a5a3d3c084916b02a640cc7aa81191cf6144c011940882133d5c4698f531a5a03ec00281a903a236d401c91ed0e921d5404c92e708aa3d441de88cd274d041e08387c91a59041e1148005035207448f58db480eb03fc00280011a5a018c01f90b100ea1d1c3a68799043612fc41f82d105ee0c247a24079a40239ea00dc01b1ea613cc00085090a063d3403c8455017a040e8678d2c81f3038cb788a4a81c718fc52640bd800a03ec01f90b10e921d443f4881501c60f5c1ed8f4f07660edc2108f511eae0244b4f810f0bce3d6479792090c4e260203cc0790a123d3400d8f53000a000450d84631b6a053c6b440798a123d3400d8f5309e6001405e8f4f076a03e40818d2d007e01e485841038002433a07cc5091e9a02f47a7800108be118c22b84611b6a35ac0298d691dfa06a40e58ecb01f240d469640f983ca03fc0028ce3007e42c403a87470e9a1e0c3cc821b0b3e3d549008e7b0a22061cb5c838b204102f628f85091e9a140c27980050002108c2108d2d1eae00fc85888d30e8e1d243c187e9017a118c22b8db51ea235ac0298d690b6a0f0cb4f8efd0352072c0a385251a6e3b2ca2091e703ca0d0205ec00514420f6c3218a1e80f3381c3a4401b80f2140c283801b017a499a03cc07901db0004076401b800a163c00d40ed894e135a05ecd71241501e622a84f3000a10c42848d2d1e9a00fc03c841b1e9e038c3f6875123da01dc6da80f90b5a3d1203ccf4d086234b477e80f7007e001420d80771e9e1d243f480e2803728ac7aa4005800a3bf400d8f530b7e01e4114407d8fca10f203cc01b1ea610947a6841b1e9e0ed42178f570352001477e85bf00f236d403e8d2d25e201e46da807d1a5a00e4077801b1ea600043a387490fde1d5496480991eb2115425684d6816b1f2477e4079800a3bf403c81d11c5601f469681751cf6006c97c8f5280fb006c03e407980363d4c0028efd00021d8c00280cf1df9006e0008079000a3bf405a8225003601fc0028efd03e639ec00d8d2d02ea17047158d6b202a426a05ac0051dfa08a403cc01b000a3bf400081d11c5602f469681751cf607cc115801b000a3bf405e8d2d01f6071c76581d5016a3d3c24a8069000216cc2e08f550e4607b403c8f4d00ae447c24182c3016239c47a282bf0e9650bc7a140798036001477e81c71d96074471580bd1a5a16cc7aa81ed0b3605d473d81f3007602d408e80851e9e0ed407d849500f244cc9e28f010ea20b4422b8d1f102a228c7a884c909661a347ac40bd80fe006a05ac01b00fe006c25e80051dfa105405a8e2b1ad6074484d8687017a11dc39185c1045102f684d8d6b110645c205acd2d082a3d3407d80051dfa05d473d9479279600c476584211eae02d48fa969f2ed63d547a88f590a4e115ca1e95a1021d02d60028efd1a5a05d473d81f302de0434a3c84211eae082456a801b0116000420781670c42361c7ac96110d4a2fd45c0405d88563d3200dc0b501da06a46da801b1e9a10ac69680391e8a0174797916322325d1202ec0ed035236d400d8f4d085634b47a2805d017a3d4404883bd25e21d243aa8f670206) (ReplayFast.packedGroup 6 0x8402f8efd002a38ac0258f4f0b6a4ea429284231d964124696404b8042016c696804b012a16c42d5881c812b016c69692290042017c00a895d03b61594063859080b7008402f8efd002a38ac02d859b12ba221c765405b800a01947a980b51e9a42c43a68799092a01a4010805f1dfa03fc04880151c56000402d80eb05a2025432e8eca812b02140f281ab140d008602f8efd00ca3d4c07f80b51e9a0054715800519c63d5424b81e90b3e01ec10d81a9035606e40db92291d9634b485880750f5213143a3943b0fde402c0108f4f27ee283a010cf53016a3d3401081fb1e9501ee05a8f4d000a1e5c3a590b11a5a10643c98005016a3d343cb874b216234b486d8f5500be3bf400a92fd00f21284036c09b1cf5019602f8efd0836027202fc00100ca36d402f84a708de028202fc09100023d4c02f8f4f095e01b406780ea80db3d4c02f8f4f08423d2c7ab8f53000a0bc47ac86a513e5017e00280b51e9a01b469690b10ea220543a387ef0e9603ec03180651b6a283c02f8e7b28f203cc0f9801d1d96021403d81ed1eaa12c48b4407b892a024400090dd05a203ac2598f590e761a3416b8f43214e3d1422a930480bf125402f8005016a3d340368d2d21621d1c3b7874b01f6018c00094091eaa16cc4ae87591d960b4404281eb21b9017e00a8e2b0232046c02f406d80da019600a80b51c56019476581b3008210c46968f4d008e001404a84550165019605a8f4d002a38ac00280f31cf6046c1ac8f5500ca106c7a78c1701f101960798e7b06b23d540f780151c56046c0328083016a3d34023800500023d4c07a8107092e3d3c257898508460b4484e807a820f125407cd4090a261de43fc91be816b00547158005016a36d420a8f4f084a3d4c02080f5036a06cc77e8ecb085634b409c874701e639ec25083591ea903ce095947881e312d42cc80c784063d2a05ec0151c5607cc0fc80f31df9010600a8e2b017a031c6968f5301ea00547158041012600143b48138818f10ac7a98f4d234e1d5c3b58005002a38ac020813f002a38ac05ec11b023a05fa05ac00108ea490404883bd1e224c62059c0151c563b2c0d98d2d000a00047a691eb1ea6129c050c5bf09ad0276076809d1e9e00547158005000203dc05087470e9a1e6405a81a9036a36d4b3880b30a763d542508e7b03f2489c963892d052a53f205ac4a70002135c002859b0b5e086c0f48f54814303dc00a8e2b0076001403b409d802a38ac00284311a5a00ec07b90eb1e9e10c469680f7002a38ac01d8ecb03ca06ac25e8439000a086c212807720923d343a3874b25061fbc3b7809d244246fc73d8201182d0276000892d013a3d141718f4a813b0004496809d1eb2028420d8f4e8143079404280690946056204ec2f11e9501e6289816080b700547158005040207dc0fe8e7b1dfa3b2c0d5904c8043001400090b101f600e43a88f51102a0244b4f84c9084200847ab40458ffa4c0a01cd0b1225a37c2011c4b50cb9008635289bf1eb1005602280010046433c69680151b6a00e40778021000a106c210841500ee3d4c7ab8f4d0ea21d2c05e88150142043c7a291d91eb1011600a8db5004200048678d2d000a0a7c0228f53082a4c942318f4c808b106c010401580020054011950f1ad21a1c02285b71ea5011600a8001004635a42b3950f219e34b402d8f4d008a125c7aa85b12061016e20a80219e9e000400a90cf1a5a001429080211ea616fc21285af085e3bf47a68c171eae03dc70c91dd01f1008600a851b0046008400090cf1a5a166c24a80fb008a3d3402d84291eae01cc40784c509925cf422a86a51e8a0fec7ac82e5189e0c12022c023002a166c00280bd216244b47f84023802a166c00281a9004636d402981d103963bf476581e5008a3d3403c8f5301fe086c3cb874b216202746964079808a3d340118db503a23bf40e58ecb03ca00540d4859b000a10c4696803f01ee43ac10d4045804636d40e88efd03963b2c0f2805303520054022841300f202662138d2c80f3166c00280f704361e5c3cc874b00f23cbcbc48f4508fe16da03cd13708f60b0415d82c51e8a3d0c60b930c808b008c6da81d11dfa072c76581e5035200542cd80051ea603fc10d87970e9610ac0c5402588aa11d406384c4804700540d4859b00463d340128d2d008a3bf404c8f5301de00148f680790e9a3d543cc88c68133008c2128f4c808b00940118f4d035200540e282211d960114a158e7a808b16fc69680ef00c6020c2cd8f53008a3d5c04c805d092a105c7a740999a5a00143a391ec80bb07ac002876f0f0620fc85d818705a20ce41b8839b1e9501160f5803901de001404a91ed08aa116c3a387511ea21e0c40a96b90a4a4eeca2884911eb21a94264402580ba008e01180ef01e202d46964023835200542cd80251cf6008c21884231ea63d3c24a8100804706a42cd80051a5a47ac7a985bf1dfa008c8264025802a06a42cd80050002048c8908f5510b234b48f58f530b7e3bf40f48e8480471e5c3a591ec802b001401180991e9a041c00a81a9004a11542378db5008a040e04a80ed886234b204ad1ed01de47a2012c02301da041a00ac1070046000400a846f1ad100560008103002a10bc01140159b6a008c08384a7002a009400e802f000a02640118107094e000426b8455264a)))) (q (q (ReplayFast.packedGroup 6 0x26c50d8a051456355a04dc6e5013249fc380409981261b943208643012a2874523867f140a176451c90750c8a138c517409587de45ea049c6e50a3615542608093012a190c7048a2e812b13042aa86730dca1c04af494f110da21cc43a8571145615dc402873f107a499c45a88b1284a26a421c83a708d206ec65640938ce61304a8c855507de45eca78857706ae28c2046c3ef06ad01f6880928680f717542ff40798aba19ec39a4075a2463ee2039c9bf1c1d01b637785770dc2438a032c53d200d018e1e7917a80bf1374322405d8dd20fd48bd89a129ae12f421c905e80af17442fc841505dd014628f9720808f474451e867116a2011c38a927510da2064415804b00a2015a02dd2250892271c1968a8102ad0146436881901561c54028813709fe0f3c9c5405190da206405587152716508c2b792050d9e35fc942404b89ba173a023c04700a2012c37280570ce2529453040578ce22d9a028c67116a1011e338804b008e2d42025c67113dd011e38a804b24ea21b440c84f90d86011a025c6710095011e83a886d103219c438a8047079e13fc025c13b14c1011e26d84d90ce2011c09d8ace808f41d43388875107a21b43c687150cde1c5c942969120ba4e2ca3b85930306024c0e18ada808347ec30682750fed00ee1808880807302941654027acb6352a012c373204d00869638d072aca150200acf710c123f9a002d6c71f51000600a8d2d000200847a88005083610547a98f4d21620aac3a34015884600060128efd000200548ab947880033d3c0128efd000239ec01c80270a263d548b581a900fe36d42188040804f00847a88f4f004e59cc0108f510772126c9ff40399cf63d3c0108f51002a38ac0028d2d007600e40239672807334b40138e7b1e9e144c7aa80151c5600ec0108f511e9e0ee424d800500723d4c07d804b00ed00e601282ff1df9009e00a8e2b1cf6046c0108f511e9e126c0128efd000a009c7a980391e9a03e417f8f54808f1fd43fc90470ea202e4afa40399cf6009c2128f52804f11540108f51004a3bf4000845b08ae36d47a68057247a4c6491c81a91d96009c07d82a6804f07ac00a8e2b02363d3c0128efd00423d4401387710ee61e14028818905a2149c7aa81f7114612e47ac82d705b63d1415c8f42804f0054715811b00423d447a7849b00d2009477e8089000a50247aa81f7085634b401d807700ba1d1a012c05b008e3d4c2cf80211ea200140138f4f004a3d3401c8e7c804f009c0128f4c804f00847a883b900b6011c7a9859f01fe1274002845700721314696880f00da436c0134025808e017c6da805b1ea6167c07f81e9000a000421580730f2e203c012821a808f016c0f480211ea20054715800500c63d3402380650862106c6968f4f01ee01dc3a5805080cb0194076406d80b6005403c851300d9019605d80151c56018c7a6804700423d4402d849d000a01dc3a3841b1e9e38642508e7b085e019403a8f571e8a234c0c6912280eb00847a881f92cf602f2032c00105a60b5c7a58f431eb2023c8be406380ca01ec765808d00ea07e404c80211ea2016c24e81e9002a38ac002800100c600ec07b80770e8e1d343f787e5050a1e64168821b01d612a47a783b92ce615cc220407580b6005471580051cf6109c696803b01ee01dc3a384a100e901ee02d80211ea2005471585272092026203ac4131e9d019600a8e2b035206d49728db4804b06a4012924080b7016c7aa405f802a38ac0da804080b7019402f80151c5601947a6804700423d4402d8f4f0772126c002859b0b5e14847a980ff08ae00e42628d2d101e10d486d87eb1eae283c07183d880cb00847a8805b1e9e0ee424d80151c5600140008425085610a47a98d2d1eae03fc01d807711a61d1c3f784052246227c7a5405f80423d4402d8f4f09363d3402f8431085e34b40848f5680bf3d340108f5100b600147a9805f086a34b485887470fca1714a1e405f9e9a00847a88f5308ae03fc7a78f5700be3b2c0fe8065214e203c40690db0ffa283ca1e91230a4a43b2032c8d300021ac43528f451aa23d6202fc0211ea23d4c22b80ff002a38ac023849b000a06ac0208db500ca017c79785e7278501960d5811d008e57ba02fc0211ea2115c00094a1021e3d147ac82e52211016e0108f51000a10547a683b708363d4c2498457084634b4858804b80fa1d1a011cd730b1d008600a8e2b00be3bf40108db5036a010420d80211b6a017c77e80151c5606d402080b51e9a011c002809d08aa040a010c02108de3d4c02f8efd00463d542cf849700963d3c07f8455098a108c03a8d2c8047012c7a7805f1dfa0054715802308463b2c69690490a4a03c2011c1fd0045012e02f8efd004211bc7a980151c5602d47a6800500ca3b2c042811d03ca06ac03d805b0096024400082d1018e03aa03dc49500d203fc02380cc80cb016c010847908ee1c8c2d8895c80b700842378f53016a3d3424a805f1dfa03fc22a80151c5600147aa807b03d2167c10d84c50356203c76590db00f24bf2025c02108de3d4c24a805f1dfa03fc22a80151c56001425884431eaa01ec0f4859f043613140d481ab10163b2c25094bb1cf5008602f8efd016a3d3400280651ea603fc0108491095e12c42598f4f1eaa01ec7ac81e90b3e086c0d492291a5a386403a91468043) (ReplayFast.packedGroup 6 0x43a0cdc10d033627d431d84f3114e14844f1839113ba06841b6839e8343278c1c589e1062e0e444ee83931482270a0cdc05d13de062e321810e821b01744f7810d13ea1b947b6818b033627841c589e2833704344fa805d13de29ac084886b201621b442287170c5e278c2368393138504364f489e30716278427987190e2e01744f7810d1726063444790f70a4227b2086c39113ba345c08689ec831b211481283130be5017602e818d13ea0b1c0c5c9dd0722278a02ec18b033606344fa83bf13d206344fa810f00ba0b1c4ee867526864d8c2a689e51ab627aa02ec9e9031a27d40c5810f00ba279433993630337146c4f3405d93d206344fa86e90316043c83a886d1056229c34183eb09a246f48bd87430872278c1df905d08920174128805513d6279c07f832524961e8c4ee418d8a42062e0c586510316505c08789ed248a06341b9818b13d22f7c3fd89f10d12477420a94b2831b147c0c5c9e913ea27b445288a101260dcc0c58455297e0fac4f8917b0dd21c0443a883d10d6402ca4d8c072aa215dc89386950d2644d42d1418b93ea024c374818d079e49f40c5418d93ea27944f686e922f61c0443a883d1516043a0c5c9e706e64142038c54f09c615fc82d94b5111e211441580711ec906261b682d8830f12e40114111842e0b52087cb37000e043c5884007966e2d840038b73022229941098393075652bc3ec4111800e2dcc0888b810df20db418a8903112647e48468b5506e627cc09b814b028a085c95f921302d6206411e88391a5e4a7c5b5411196c2001c9a08b72800f001c08840b383e202ca014c02918c905fe8098acc82e31a046b1416789d211320b0c5591d9d057e014888882b315b490b411d872204720a3c4ed124d04fe2a691fe827b177469d413983d65ae2015c02b0a1504be0fd8dbc80271a64009412d92de0dca095d199254904a6377872482471a0c72a411d8cea0ac208dc5df1201045e2ec865481e31bd40af4079a33232ca010c3930429001e4f98b37000e299403c820d00422c945b095e70a3a1f6c65a8b5480430c7400386f906da423428e8bf5049218a2003c0070a422e02003cb3713e600845aa80f1000e2c442c090f916d60424436881904122d8408b8433168d045e2ac8581257d00860788b3713e60084b428b1081e303c4088cb11166e043e01089f281e3043c078851b16aa0db45c08209022215342198b6a82230424435900b10da2cdc57e835b16f20b845b081111ab6357c5b541118336350a087cb3701e22bf41c8851b16aa2d1c558855906da3a045c040f186da2e04163836d1702082428d8b5516f203c42948b4681e30db45c080ab0ad22cdc4818a03103a0cb413092c3040a170c883938711562c9203ccb8100f2043c5aa40799702299403c8b790592042443a883d16c2544428d8b7280f32e0403c900916c101e61638afd077e097c13386dd14ca240c4378079168e1a0c1fa826d01e1043e3728a650276156ca52927516d621b440c9689079e043c5bc82c904121ee459b410f94ca156c163917b10ba1eac0568ab080432d840038b5502364204448886f022e085c5b990090221001e5b0800709b65652003c11b16aa15c408b821716e608345328569040a0ce44818b6102ba15fc5b58021021e3a5c003839c821f0ce4087411b8ae2045c1068a6516c215fc5b59463164a0e2c679411796c2045c5b981198aee33dc3659594822f045c5b584e30afe565208bc33916c2057408b811b164a04642b8858d1d8e0c34425411babce41fc8d04119822e2d840ae83390abe0084940819928c61b649588b550442397c087c10f06dd045e5b08a652afa1f6c3ee881910de4ddc8048b55022314745c0410f82ba43ec2908b72821b266495a8205298a5c2a085c3910de5042610490fe820f1be41b68bc882070bcca64404b903220ac025410181fa08d202bc7110cfa015a07fc70110da21cc3d9873f01f3216c11b932281eb0f849ba40f3999a322a078c3f50ad6219c72b40ed87161c6c3ea86c506ea4abc2c1823b0f5d0046225867f22be158c00882672002253c30b83f70a89038e6818349232d033e74a8d3f02ea38e2066c14f07c501e61ca8078818f192cb6f40bd8d161904a8d40bb953a37f205cc0f5020102ce0e38f68813320b4aa6409380ba147c4fa405d8126026451986e9016629241f780950e0221b443a878d107a02e44ec805d1476002c4ec81370a06141c0df8a1680bb1ba43808875107a21b4415805d13423fd488b8a1f08b2301205cc0930166383452440b588aa13aa059c09314661ba404c80b50e0221d441e851b016627645098557293502ce05980a1063a024c51980990a3615b40a795712a5a493c51d40b584120282059c09314661ba40598a49016a49ba059ce0d016502d60498a0d013202e44308a1f14d6082405a40b98716285a05ac5e30166024c04c851b10c2287c05a89fd2bd2281474840b587d2024c51980990efe48942258a3a8167024c5068a33013227641c780b314920b2410490ff180a21b4821882b07d23bd4b318a3a8167024c50689d9013228cc37488bb07de0254380886d1056598c51d83bf04be2af2050ca6b0636027628f836f1d25026e1f4856b0a3601840a7915919da2fbca138995281a57e43ca40998126146c52140938a3627b404c80930a36)) (q (ReplayFast.packedGroup 6 0xd426a81310e0e1b6a11bd2af129508d60e7881c84671aa4087422f92c626744a8896b1346260c1e985590a1d089e48686f12b99086e08e959124f502ee47e8083010e02ec1138db31b6e19843028dbe817723f410d8083010e372c33080ba844f020c30386091be619846e2421b8112020c6fc8db88097012c5bf818900962dfc42195570df20db418a825f17da0d9a025c04b15f62cd4081c10910ee1f8c1c883a905f2001a025c2090096040c0d8825104361b94380886b2016089c31790190ce23262113c2090096040c0d8825104361b94380886b201618bca14421b8096040c1638b35041208ca081c2c716ee042443b87e310d6402c372868700962cd410491cb062a0a54317840129b653f48b08c11066a1a2412886692032111438b80eb0752028c081404b843609c42dc810916d22d4c436854d0095086e1638b77062a0824084886d108a0b1c1138c7b0cee14a464f821b00d5089e0848227113a2da4435900b2a3a1a246874227844e0424200822f2b2e331a117c22708020424435900b0dca082437f83150c5e458419a872904a215fc80c86711995089e59a8209044e08bc119cae319263a1c1c995e90ce63342113c31504120424119826104b60a7c8e5889d044e01ac2b68029006a245c1e082fa844f1bfcacb8ca5190a4bac1134233866a06c409b814f113a3854acb958d194908be084886b20161b9410486ff052a18bc34093410e5230442b8857f0d12343c0d8825104c250a486b8c851c623232113cb7f17ae2274663421b879e053c882418d831a086c5f3886b201643dc050821b031a29ac6238227169d086e596818d859202740c642159ff6218cb2b418d94d6063410a8b3d059229ac04d8aef014e4024436881914d60dcc36e821b071621542f290511675086e5358b16842b190c1b986dd0cee085410d8227201221b442a822587162c6210dcb4b042a19dc1b983d316360e2c366421584360f4c10a8224844f1ba493e8368844b0dcc04d965115e5086e04d8b4f19424024435900b044e085605382c8831b1b94380886d06e60634435900b01362f9453582150592029c10d81af10ee1f8ca4e9107222242542b8820505e61a24a6781ff0c8d086e535821b163d085610a8bb2831b0dcc53582c901360e2c372870110da21ac8058225031a2d3c11380a721ee3092113d0f7177508961c582251766029c58f422587160854053821ba1ee306210ad0f7175d063633b83d306a6063458f41ff8aca186c73589c0833f0c5c17640a7862e290204dc2150cf20a7c37f821b03fe0894104810910da2114113856d0bc6053c18a841f2b8e17d4676819f014e026a113c225021221b44228209042a07fc2b6821b0cf20a7c2f186ff029e0c5420f95c70bea49a2112c1ff042a0a7c37f836f1ed507fe10d81ff14aa07fc33c8a5f2052294a10dc21503fe086c164810910ee1f8c52a809314be0a7c615953a843f0bc4974421ba3320854372821903161c046ab864704360e4439e421baa3e315cacb8c5a8433139c6ae819906ba2e241924215843207fc10a839114aa1bfc10c821507221cbc10485e323c23dba10ac209042908662f1810f0c8629ac10c83911edd0866321821586e6080e33c95e8840315bc33f9725091e029c04841ff83520b2433c8395041257a40d485572e162cc408488770fc64bca05ac0b504a207fc164867704120804101839525a9080e10081ff14be02d4128867721e60b24104855506a639745518391155a042437d913f0e8a2a9a100c0b504a207fc16482090cee43cc1008a7714f61b94084855506a61bec3818875154620f489f81bb17861692100c2c90cee02d4128855d1cba354c1c9810910ea20f44fb9511154907fe22a8e7f29ee07fc53c8ba517a2097422a86dd07621f6c5da885483ff19ec22a94f71cfe4d0a0fed3550d0a07648b3803483f333fc61c41f38e5e20720f6c03303c71a042f0829303a9075e01a83252dc502460488a2283ab199ca0a866a839b28644ed41c390ae1b1c0b041bf80fe463c16741bd8c862dfa020c2dd008106ee0dd89c513ee084c4fd41bb93fe3fa453641b98dbe314a0dbc5570aee0c84350406ba69e01aa0d9c195192a08e433f88eb1d5e199a059c0b3038e26b20d7c6df230906b632885fa83570f3cb2941a18cee21142ac83d323464412086c25b059d01764f1806d034227d4086884313be06dc0d681af13da06ac087805d13de280c4ee86f1075904360d089f5036e06b408781af13da06ac02e89ef0ce201b408686df04a2592c447867f10fe211c820882f0b8e1b041e7861f13d615d45439081036506860db81a1021d06de0d789ed00da06ac1b9854b029e2fbc4f541ad835e043c02e89ef0c8627d40d681b58a3e0dca0d6c10f00ba27bc0d789ed0ce2043436f8855035906ce4ef889313cd06be28d89e70356043c036805d13de19fc95189f50c8606842a6843313d506ae4f2810d00ba27bc0d589ed10c206b644790f713d106ae4f2852100ba27bc087867100da043436f89f50c8643fc436886f108a2154b2485490ab227ac4f3814f09ce107475895c680db043c0d589ed00ba27bc338810d0126279c640806d13d106ae08780931902068429089f4834301744f78671021a190caf4419b8ce2043a086c10d0126279a086c10d00ba27bc0cd89f10c7a) (q (ReplayFast.packedGroup 6 0x1bbc4d1400d80de013480d8073001a0b7c907400d81764ab400680c5018602140418d931b4a368c6cb91b30c0e15e205dd2ad010a020c3888d9880e701bc331865b009a021404180731b3e3bc405d807909ca3b7c3538eef010a1c4477240bb809a0142039c06f0cc60134028807300f315dc4d140738b3e130403c807312b615d44b0896480f3244c4b08575123d01ce0418087043501be0378087010a3b6c976804d255a0c0c76b82331da101be04280871db24bb402684b3255a3b5c9768081010a021c028859f1d8a04141228ed480a30214041808712ce2c7c49092af0fa21ed408e89b8809b01cc028804d0c46020c04480871b8e01bc6f2847d12ed01ce0378051009a020c04480e90c46532c6f2404d80e601bc026805100f203a407384af074202ea03cc07900a24bb403780c1222a4592060c051018101e6039806f009a014403c86f90dee0e74b4f80bb81a6069c05d407980de013403c927301a64b5ca1c936681a7014404280831b3501e633080510102533c03c856f0796034c0ab81de81a70f2ca678051010207c40c7879f006a0164501407980e601bc02680510b6a114c65c803100f2069cafc80bb810637a46f18d830a26266c2ba899680f301bc02880850106366c1a18d9880e701342c7406f80a201bc03980850106021c06980e70322365467d88af289d01ce02880850106021c05d806f23c20144041808700e60dfc3878dc080e7185403980d501d201e2039c06f0102065446d406f80e601bc026805124b2032414a92ed025e03b465c94c90df24b8a076d55719a5030604180871b8502ee14a8d9480e701440418089010e0a546e3406f80a2020c0438cc1052a0cb46e0404d870e0134343805100de064c60680890106112c6f2406f8aca020467d81df0c46050c22380be809b159402880850106021c0268d952c52366a026c6810aca014404080c104f6013436a85df2b7a198c079404d818209ec06a8565103a1a040cb819300e60144040808301da56f42288b0301e60a4c3308035021a487402681ff022a02ec37b92d90db64ed41a28cf11bb636a46c0817700de22da05dc6812d3e5c7c05d410d88a2020402885650d0203cc33080d5103a020cb95800f17f6302c60f956303b25c84086969f15ba02ee38580ba821b1bdc96c86db276a0d146788ddb1bae36046ef8dcd02ea1aa4a2440f3859a0b2c05f8bfa81db01440c98681181a0224041853d1bc9030602881930d0202040448083010e030436a85390a7a371c6fb897f0cca0a3c6f78959183a37d49e5822b1b1236b428990d081831a040cb81930aca0144040822b03c2030473580bf04b60c1c6808451030d030634082cf02e20c2205fc32d1e2101ce2b28051010201cc0c980bf045655ca05fc4e7017e56f42b2881d0d0201cc0cb80d501825b245fd8c0b021a245a060c4e72b7a11443408565029a0c1c08b8293059a442c37b8980817f1a0403981970326139c2b2827b12ba008c25c822b299e07840a68d0080e715940ee944103ee2afa028c05101560a7c05b80bf0182030c0428089010e01cc0f181ed01e6259c4b889a7163e19cc2a792af01da1f4c35e925c81e702140448083010e03cc401814083db014494641e3810a02244dc89af03c614b42ba882f112a42044a281d7863a4a2a039c05100e602ac2b281ed03ae25a40428087070e255c95787d5112e43dc4d141d781560214043838703ae08bc76b8ee905760ae4174962d0c3508be04280870982252c95787d5112e43dc4b541eda55a4a24b0441d781020214043895b1292495440190e701c20de449840e1aaae05141b1407380a202940558971137219cc1c3856500e6259c0408085010e2c7c1c592af0faa225c9fb88fd08a217640708f790bb615c447d9081127903863408085010e0a4c14b8cdd1daa58b438d944106e501ce4b38081010a022466f85450a8613bc27384ed0ae20dcc0eb86c5163d014611a871d00a201cc0c98197013e029408b86650cd60a4c4c489c080e701440e381cb01560a7c0d480850112020c0438073034e0384079880303c60506935895b129605044b641e3810a0224043896912ae26bc0a0d06d255d03ce042808721ce03cc4b292af12a503ce4148085011214b2070c0b7000602fc06080c3010a02244b389711372269c58f86730a9e03b43708ce119b6050466c407380a208d438e80a5032a01c608b82fa80a3078c11a895d014a014429e89c10e0e0902028c0f3046a078c15d8aab0396073c04f80a5015601cca39808500a226acac1899c80a307b42da82bb255a1c7402888fd0dee176454480e10c9e52aa028c2510c0601c428683bd00a101c63769473010a021c11780710aee256cae6894a80e7027c05280810322065403987ad2dfe4962038c0890106172423583d31326260c038898681e708d40f182bb1556257438e809f014a02ac14f80b7017e03040618081010a259c4b889b901e626d436f823f134e153c0768b1f032201cc47e8071133508fe4b38085010e56dc0cc853d1382435c58f82410d121b8c9ea423b813e029405583870322065414a943300e607b408b8ac483c7020411a895d0e3a027c05280ab03c64ab438e811b077a1c2ca5541e384765a4c0f189c11a46114a0f1c09f0156078ca678193089e25642dd423b838e073c05282930cc6) (ReplayFast.packedGroup 6 0xc163808501125a0429889aa81770204139886707d2509a039c34b00e502de04895fb052a0c5cb8d827324b202043d688ff05e20ada048c3170102053c55c8d30801f235c3e6800e80e73a7c001400f801e2372008c00311ba01cc05b886b201600443e68085010e1b94957894d052a02444c9407390d6402c05b801110560214044924b00e602ec06288ed00061bfc040825b04c241cc2ed8a990e5d03163e688dd0006021404386e5255e252c14a809112f902ee04480851056492c3e688dd0006021c05d81b112da0e1c11b40bb81120214415924b0f9a23740018087017626ac9578a6b12a60c7414a8e9b1ce64a4a05dc401140602ec36c884d066902ee22585632d2206945cf8131066901ce00882c7000500464158081010a022406285d300e6239492580bb1226247c2b18be905420bac97b8a730022122a05dc7b311ba020c04380ba818b239406287b311ba020c04380bb01120214415924b0f9a23740438913123e4abc4878a73125623143388d1a818b1ecc46e8083010e249408e89ba816f21ac805800311ba1b7405b80c90ab2034c06283bf124a0e44b8c40c58f660944062892501120214415924b0f660944062891f08aa1f3446e8087255e243c07088c51a3619cc49540e1810202c2069c089010a20ac064924b08aa1f3406988dd0006021404383bf036226ac1c392af12a9034e04480851056032492587cd11ba000c0408085010e0b1c13089ab1cf24abc34489550f5a0a5418b902a81931ecc001898d077e094406282c71231031646e8083010e0e4415940b7900a02dc47240c3a0ea1b9400140c18212000a05bc089010619dc94c40b1861602666ae889a81231c9c9fb86892dde23f2039c3bf000723740018073041a2292039c0030726241c04280830122494c0e088f50ab601ca048c78f0fc255f4001c003118101ce28e88e480a3083402e404d852a1a04945853526b619a200ac6df290d003e0428087255d003694e87750522176c2994003920e148400a80030106021c18b800d0df2555c1b688250732003c1c481631b81003e37c836d104a0214044837f00a23b8a006c003062e0034198851f0e12000c0069293012206540c88317233a005402680810112020c0078073038e581cb13822b27825a8445e81130536246c1008cb91b12374467a8175180101ce94983170662065404080730132073c27a8239016e0e0c8f295b1016102de18b829b2106246c33e870d23b902660448083010e371c1bf8de480e74a4c18b819501024eb4039879f197203a445e8663282501ce0ca8317275a226c27a90830bae06cc6698cb8801f000c0068091032a0c5c8ce8015009a0204041800f038e13d41358073275a13c2039c083001e01fc04480871c1638cc70f8cfd053205dc85280731c6d0036001809103220c5c00a800d2c3e058c041808711ea229410b8da706fe36aa048c003062e003402680850112020ca27961d07124ac4ad8829b013205140a588a5016e3b246c88091016102de10b88f48133264406487210e3e13d49d94015800602040708078801b000c006801512ca01e618b8472802b00344988967011222b404c8962801b259c00180890df20db400689652bf6224c09b927912bd003618e8081010a022404185652b3206641cc83971dc636641c4844f11460a6c3318d770c55000e001836d0006003404280890106376403c8ee28007003402680890106021c1ce80150006243c7be8de512ae0be4a948f92800701340068015073a02140448083010e4abc3e887d51dce3df46f28ce90f6a225c0e581c71c823c7c001908101860302001c085010e4abc3ea8897000624f487b89388007021404392af0faa225c3e887b50f9e1f1c0d486f129861a24001892121ee2472001c30f071602dc0018083010e047406283730b3a13cc46440c58e3619bc33c824d20b226ea00ac085122225244b38931071a43c43ea889721ee258a006c04d010a00342b88015018a24444a48931071a43c48879080818b00540068571009a021404180870182235c95795cd0fa21bc43da80c3823a2512060c085010e089c4874015802a00344ae80518df2020404280832aae05141b68315108636649d6889b21050056006895d010a021c00a836d1da500560428087073a3b52006c08700a2005400680831b92072caab839d1f0101460268085010e01444908911121e4abc3e687db277a22a2028c083010e014458f89490aea254c4ab811d0f6e202492a844b1295014602680510aea0214043838d06ee1f4440380c112ca25a4225925512b503060428087071a0ddc3e887b5010602ee08e810e80f3072caab4015801a0134330901b0cc6005403c80bb25b223f4b4f8f728177196c0e790ac80f300540068083299a37a200ac04d002a198c330901b25b223f4028868b00f101ce45488ad05f222e2037c68b021d00560068083009a014432d8661002a335c03784bd00e636bc2ce80790aee247435b896280e700543308083039258a46f6406f8cc2020c6fd859f1b5e07240f8872328721c2c3838079262e580c6e94015809a0144331865b0cc2406c0e781c7255a1c8c272807900de167c38587071fda5e5447e969f002901be3858c08801b01bc330806f009a021404180870cb6198c0068da11de64ab477684e51dc21aa44b489572b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x40c4557408d87a617c40b0407b80f6023452e815101221b7c29080c1165e2bd45b28679247d02460488bfc82a30304046807b01bb0c541b6851f1d110306046852102a2030456b8bff18c2330c8a48cae8183023428f80dd0ce2023429086df06e629740609533165d0546046807b03120234aab884304c21be428f80eb8bb239b206ec07b16cd02460488c5d229232aa066d5c316c902260448b6a80f70334131868501ba0fe42de938500f605440fe40dd821e03341318c2f01b902360468b6c81bb0234066826301d603745a640eb8ce63224328945481bb033461680dd011a06f437088550e6a223c40d80eb0ca22b645bf8cb1296a1d7451a40eb8d0a39243008137079e471427e40cd811a2db4a0b851f037a03ac56b80cd194e32bc3ae8a3a81d7147c0de80eb104e2a9c5958c550eba2842075c0890a3e03740de81c1176219d407541c1811206f433980eb8a3e2d34370902681bb512c637855d1585023606e808d038103760e58a00819b35845e7408d81d603740e38671021221dc3f1808d186e033456b91911475037607581bd1d0203740e5c51b20cd071e1638ad3011a30d4075810910ee1f8c62e9191147103ae16380ea81bb0b1c06e80eb85922d9a06ec2c7011a042443b87e301ba30d45698cbf1e56317206ec0dd021221dc3f1808d038e0304af380eb163d071e54b8ad1263e2742075c10910ee1f8c7958b1c81bb06f406695051d0103363388c60811b1b940de8317233202342f182c904120424436886b10ee211480587e3019a1a0492c829522c24a2c3178399072e47349498c11200e00740188251248e1a2469b90190bde19a433883cf038e08a406e84cd088a03ac1b282f3075231820e3d199099e1bfcb4f92c4819b0234164810910da1ecc2f181bd13160a1c06681c10e2a071c157955b16d5071e4e5851b14e1070604682c9021221b40de81af26ca2f3a066c08d0bc6262c14d82c9021221b440c8209037a094459781b1252604dc06690672bd20d6c2f484ff177902360878b67058e2bd433a808d297a2da2046c1bd011a2d3483392dd16b106f6597839314b906ee13183c48367306c0e18c2681bb06c45da8261233219dc18a928b18221a243d6819d01b902d605a8ecc81bb082466480dd14561ee4a8f8c468077496414a95b1007639420a6c5e1005e0a6c19181870542536208ac33905922ccc08a814d021e1a9cab4414d867205341c983a924c61f720a6c2c914c104560d9833905921bac36e8701212a355c436886b10ee21bc34487c30fc604541d48e1d15360e4c7078ae2822b298416b8571094a1a241c9957d03d203f408a86970d461ddc0a68b4327a62d9a08ac7d71066044c08a8067067506cea5e810e834f0b9cb7641a58c7a06f20cbc28f2c0a45920c9c38b26d903d633e864d26ea03d421f83f302ae063e0ca95b119a622bc1dd40f1841a4ddc9cf957c80071f143ed888f20a641c407883a92102530c16e80fd0b0a000a052c2f927d5027e04f80a52caa0c746c3928b29d2065411c418786464c1a09fc13f1fe632820b3cb2b200a251c27b416384a2186a0a6c55110a90526892848c81f3174c924910304a218ec07c41438286226206eca0b1c7d036606c80dd0b2d050e5df8a8c82831a2c608407b87ce01ea098c19921de15946ba402d8a0a3ae401685d10df6082432680ed068e57c4318402d858e0efc0a0864d297e204c12f83150ba21beca9b8131005a4d54315402d862a1bfc0168ab31d022a3c92b838506d637fc099820a82831934a5f881304be0c542e886fb0cde24549ba80f5137a18ac01a88fb277604cca278e5882630c54a9b80ed065a52fc409825f0ba21bec2b4922f240a04cc315910d06ad04be18a8085010d0476491809b136d000e00190b48237000c85b411580064eba089c0030ecd0436001883e820b000c86e40f38006427a076c0ed0c9a174409e86fb0cfa4d548ee831f1166049c19840ed8c9a3802071c1bb01362752070c34b078d034e071805c81935184b7240c5adda2dfa01dc39d2b6200ea061c6df0dc22fda060c0c1041e083462d40c19422084c51b40bba0ce06ba05bcb3f07a62d32048c521197d0226aad8af4810f09cc433408584b609e414993ce81070174040cb0f16be04645b8407380e63e343588fc480e71a943538f8680470af4a21401ba6aa008c281801a80470fbc7f78e0d0a36002c662858f039a08a4a8683031e19006e28d801b198a006c2b885610a7e11441f7814924bd006e0a483ef24be052400d815111e60fbc28d856102a201cc22883cd0816008a039c0330ac20c1a00dc3ef02a223cc92f808d252a146c2c7832d06561b6c5bf86fd0cfa059c13b811b21d2006c7db860d1f921a74b7f908880231b848dc400f862e496c14a918b1d3633041718309014648ea001c003001e21b4061400f91ba021404387cd001e4abc46b400f8022003c0538072801f003c06040738006004416382c911ed003e00780118f6623740418087021e0474468400f801e0a5400880030dfe020492c8317251609ccb8d80732b123a6c82293850696486c1354073801e004412d80912bf6020418b827310ce4a2c92c800310d6402c41580b7033a01cc36d85d911fa02ec044863f00060204139825b10ce1b6c2ec88fd0dce171c1289429211e25b42bf896a8113) (ReplayFast.packedGroup 6 0x1e6003818d0412178c0278079016a2b849d189fc816b001c03c867101362f4a03cc007031a082402795e880db29ac5c286eb00d9001e0c58007009e466403c810910da02d401281a3035e4d9409541a3800e146c8cc8079016a0094084886b201615346af8ca103462eea0d3cae102622caa05ac19926f23574a338187072e055c75d4079800e146c372807900db1c0443785e314d62ed402786dd004a5924381854d1675001e28d82c9021221b4003806d0cf202d45958e6706b501b61648209021221b402785e3212201b48c689f914de1d045d7406d92ea57a2003c00705920424436881900d9063e1048a7d2bd101b60368a4f181e2bc2003c4d10592001c164818f0347042443b87e30ec22caa0c7c04f059219e409880250592050402586fb029a41742ec83ed2181052e8ed9649176504c62a68e808257565c5e240b5809e13cc164810910da399cb25404f816a04ac0278b950282304a027c04f0256396c54780b5021221b418a8209034223842b786e51032211438c86fb02620cd43dd8137028a1c1427c802509b258dc49941318e2e178c1288ced1c2617b42f985c7079e1b6c30f84f082572e9c05a810910da211418a8209009e1c5c2f186ff0256571c1288ced1c2643cc2f6804b0b8e1bec36d84f114e604c2095c0b5031e069c1a58145009e0cb40a59199021221b440c8719047204ac19481a30049069e02780b5026e04244368819062a5664012933f03472cac1c895971775063e0a580b5062a1c5c2f191f904a209a411e90f31276012a05ac5e30dfe0b241b780b5062e01e482295fb2e02384c02c826904863a9447580e9043d02d60c58a6b009e23842948e5a809f1c6438b85e301f2146c0c6809b041204244368845105602d40308f6b029e107c2b6825101263ac44ca913f2af61404012818f19da09a49178de11cd613d4027818303224f04872852b2be6047c2ba8bb2831f0094084886d1056082438c801f2886090ca9c81830a5e10e4af8866c8313178c2e385d9150a17b20bfc677253501f61f085d326aa19f412f889b02ae0c2c0ea807d031e0fca0b0c2c715f500ae019802a82a3478c838400d8aca066494e890b1a12068c146800d0b16088cadc8d86825f065414a807105f619a401c85d92d31049ea7e899e82171b7c8a9410786e603e628f856b0a361cbc8bf40cd8ac6009202fcaf100be2bda063c3bf129e4a42046c67118ed022636c808680f719f40bf81a680b701247894025965e00945b3805b0a3e0224378807b0a42174432580c722062bd40668b4d167e2ac41c888e2811303e4584407b81f22c240468b69021e01ec044810b15e901ee02d81ad00f503e603d805b2aae05141b6831510861be40b580ed011b2d9c012c0f900b601ec04680251086098437c83152aae051403d80db0d02045c05f93ad05f62c72012c025161201ec02d85e3020d023602d85e300f6023408380f8811b01ec02d851f01f21be418a836d169a049c046852106e5023602d812f2aae04dc421825107161b7c3e087351092206c0468b3e82930774b0c82ca825f178c3388736824f15bc34380ab0a420524a918f1081f3009458440bd8d020a5404f8765059900960978391024e022401280bd00b61b7c81380f9236d04be0938af4804b01ec09380bd00b61b7c33f92a3011204bc1c8851f004904be02d807b254604bc344812706722f3c3458bcd0bb25bb417392d8825f049c02d8af52986223c0da835a824f049c02d807b025e0544093807b16ca2d345ac8b3f1332531c95a41518a3e016a097c72d1f362cfa093c05b024e156428f8b4c824f2d6433b805b0dbe01ec0938b1d071641a4b558b64824f01ec19c80a681f3377428e8b4c817b19e43388bce816f04dc717405b96da016c58486eb165e043c05b86dd058e0efc0448af504a203fcb708909012a1f6c3ef8b4d0f661cfc07c8ddc816f043c5b380b70112556c5b6805b0c861b94380886d10d61f3480587c3165e2c24a6193f70d12085409740b796da2d9c3218b6d16ce1b94338919b0e021a244368877108a1f8c05b80bd024e4444097cb1d1c1e2da2093c68100f6016c5b686e514d6311462f85d92dde48c417385b50c72107c3058b2a816f2cbc5b686e50e0221dc3f180b680b72db402d8127058e2d9a093c05b0112049c5b6810910ee1f8cb708b2e824f2db408488770fc62e845e58bcf22222e3c05cc02d297a012a02dcb6d021221dc3f1805b01122cbc05bd6e115e9016e5b68209021221b402d807b04a2280c05c82510d0201ec5b6810910d6402c43688190f9a21141048315066a018474d8137024e06cc36480b728b102e6128807b190e0c5403081a1194d016e2f18b6d021221b4422820900f6016c2e492f521e617bc05c866f0e6e0f3c3c5861080b70c5403d8b6d021221b4104805b1362332c37d85d90db602e434087f3025e021465381a1190e15bc30880ab002605244678197044502e663088770fc60224b708bce80b72db4372807b021221dc3f188730e7e21b43d98209035219c480b805b011252e435c868f15ea0174597953b072202e415a405b96da04244368845041219c43729017079e01ec06d806b00b602da093cb6d165614a4622405b815619fc2f685f30b8e0f3c0cb805b0ef5031637d8d37024e04cc0ef40c18d121a2c06240918a92)) (q (ReplayFast.packedGroup 6 0x1f8c25280a718425794b2b95e71ff644440f2810080db01340278b2900960b2400380a721fe21dc3f1886b0f86402c43687cd0ce2013402582c9000e013c36e8e791aae1a242b894cf00da2f841c595e72222215410282f303fe2e12036c04d009e52f43728007053e085458b404d80960b2400380a70dfe01340c586e50e0221b4422817f04a20f4c2ac86772db64092026c04d0316012c595838b0dba43fc436886b10ee21bc3e6900b0fc603441d4802505e60b2400386810dca1b2484794290ae2058a026cb19031614a2025c209009614a4036804b009a013c58b404d8dca001c340810910d6402c436882b009e0c7414a928b0306304466486890ae2533c3348439249600941c3804d033a06c4130830680db1bfc025810910da2064422820900da001c340932d00960424435900b10e61cfc104804f00f21c6438a85490a9a00940428c411896050462486fb0bb2026c204808d0526349c344923108a202a618a8e8c81370c5412d82610c5502362b88007021221cc39f886d0f9a0824204861b050e0a3c14989c1205e585c6bb4085800e1a0408488770fc621ac805886d0f9a2114104804f211e579c8888c110d9215c410282f30d1217b4a67825103fe06c203cc10910da013c03c838b035e25e40848c1110ee1f8c88882d710d6402c84784a5000e0a7caf380fd03d203ca03cc371021221ac805886d000e312c0a081af18923b0437d85d9062a1fcc36d80850bb6310c6af802480db070c05b817e8097012c0278b3a8097013c025806d000e472c046810910d6402c4368845041202f2036c06d044a2caa036c04b000e042443686dd10de034401283150fe6013c046884504121a0406d806d0c064e5c96083cf04a20cd40af827f0472093c601815680db012c08486dd10de0344012804f16a60c5400387f301b601b40af8d2f010a24ca036c315021221b44228209000e094412d81890c561bec5a9404b809e0234084886d108a21bc10480070dba06c412885ed2582171c025826104b601b4068886110aa00945a7855d158e051c4658a1480db2a4c025c209009e0234084886d108a06c412885ed0b8e4b04003826104b6012c37d90c11209013e07c800714d60424436884504121a1c37f932d009e026c03c80a9016a0a3c14a806d079e0fb405d8439088a112c238847520621cbc0818223119d040e01280f914d60424435900b10da20ac40c87cd108a0824003868702ce508408185c90d9230a2081c5eb28b21c5409f857f194102ee003868701f229ac18a810910ee1f8c4368819108a082433286d50b8e17bc2f5945904a21c5419a8a03026e2e7c27f8a9102ce28a48c88ac880db178c32980bb00da159c2689170817703e4b4f80ba816b1a1c2f18653013603e491980170cd2171c05a80bb8a46134421b807f158102d634383cf08ea47242f740a98d0e178c329809b01f22114b4c976b2e7e06fc054917322ca094429184d1086e0f3c23a85ef0b8e4792054c6872d325cfc0df80f90bc6194c04d976b10320a3c14a90d90cc2307407384b9048e10dc31683cf004a508454980bb021d026e07c809b0a4501e612d8a03131d013e0038687265a03e45358315021221b441588190df6176436d84d9010a013c012807904c202a455483ed066a47e4208817106e647dc243832908724e0c5a74079800e29ac18a8687265a1bec2ec86db010a013c07c80790ace026c81e803502664a2c2d380070bb21a1c996809b0dfe03e418a86fb0db60214027903d2b8e0944084886b201621b440c87cd108a082405a83cf23020aec00b8689182102d62f985ef0ce2059c3648a90813713442b384491a6501e637f806d81f2148a027ca090c55001e0838079020601e404d804f004a01b4083810910da206405a8007165a0c5407c8b2b09b613446418ae526a6417467283cf2b460cd2027c06d020e013c2f180f9034d01b603c809b0b3601b2083c0790136166c535806c80f3013c37f86dd021604742cd818d021221b443b88610fc601e457780f906e62154795866f0c2229f203cc11d0b36062c02785e315c201e408395e8823b2bb40c5804f21fe21dc3f183a902560474036412baa862f4a08ec04f031603e45788a6b033604c421980248217001c57540e38ada17d4930814f24d101e6027818d01362e8c0848b9b10c221b2036c07900da146c08488770fc621b40c5831501c62cac0d08b2881c7062c08780e30ec22bba071c1a10ec22bc2036c18b0a364d5c0cd804f0dba2154003839d00da0c2c18186ff06de3e0c7d48d5702da349474b851308423e8203cc079016b146c05a8a55016a293c08182c8816b0b240718103059202d4085855b15e1042e084886d009e178c36e8855021221ac8058c11211e1a242b893d31769038e084886d000e2cac2ad80e3171650c45d440e38412013c10140b5816a0b240279067031d02d601282c9009e178c0d380250aa2001c164810910da21bc027835b021600945cb810910ee1f8c435900b10da1f34104818518224e84847911106ea4abc25282d7040e084418889290f5d01e61648209009e178c04d8ba301c64e82003c007013601e41b980b5023a29dc2ae80f9176504762f18007031a026c03c80b5023a0dcc38a810910de013c36e8219004a03e40a540b586e615542a58557004a4cec10c80f914dd) (q (ReplayFast.packedGroup 6 0x343c344872a825f060c29684390d0204ba01cc0390f5907069ba816c837f06640c781b2837b5c6c1c481252d6100a6055856f0d0e00a43ba82891d7a00d20dbc54b0a9e03420dac52509e100962a080248367150c01241b18a8a00920d6c44b004906ae2278024834f14f401241a388a200920d0c58b004906760ce802483330664012419b89da00920cbc4ef0049063e2b28024813f1584012408b8116027a03dc07b0501063628f801a823b155405d4115822a146c08e40038fb6000c1d5411d818e156c0314115823a04543978f7483172d7c3fd8b7083133e4c76e85271f2d00662ba8018830b55540494007800e2dea060c0070181006e003801a82ff001c61d4171800e2b7a0b6c00716fd059e0038bea82c7001c54f4161800e29fa0afc00722a9055e0038bac8297001c64b4149800e3a820a3c0072a1905060038bda827f001c6514131800e542a08ec0072a11045600394fa8217001c65e4109800e30c2083c007196d040e0038c148203001c63440ff800e31b207ec007177103d60038c7e81e7001c62640db800e326a068c0071921031e0038a66818b001c57340bd800e192205dc00716e902e60038bc0816f001c5ee40b5800e2f52058c007175502b60038cce8143001c611409b800e2e6204cc007187d02560038b268123001c5a4408f800e2f1a046c00716c5021e0038afe80f3001c59c406d800e2c4a031c00716ad017e1bf94cc809f3bac7f085271fb10136adb80248097139c0124047863a1b6a016c6810bc2533c1498197006d00866778e8c802f1764173827d0d36005a006d35f0bb202ac062400b8db653a417d95f305f60a549c44007800e0b1c003800d0016166c010802d008e009426f88c3009643fc435900b018d011eaac800a805b002c0169559004900b600580470aa6001c1df8021001a01345278a570cf600b41c88d3914b5013618593550131011e00383bf001a466402680250162001c0108a59174e011a026c021000e002c0268a59012a52b2026c0070016383459d810f09823412010c00b00421c5c0878675036e2bca025c3eb22f5008600586e51cea4dea003c00b000e012ca4e400d804200341638e0d151e011e07c800b0b3638347458095058e2aea010c00d000e2c840058093263e2cca006c00b000e00340238b2116a2043c010838b1a722d72010c00b0b360dcc010404b8aee2d72023c00b0b360dcc163804b16322bac023804b00162c641638aeb001a0e444b9404b801a0b1c005804b07160e345788d3915e5012e02582c70016166c1b98ab12685012e37282c7077e002c2cd83730d060fac8bd870321fe043c6ad86750ba6017c0124047808200b2006c00703520034547838f058e2c82006c00b0b360dcc003800d16420b1c9a18aeb008319d4087400d821e002c00681b716950036005859b06e60034010c04726850036005800d0b360dcc0168673297e0082016d5e900c61b32006c00b0b360dcc003800d16ee05843728cd4801b002c00386e70c8226cc3398675004200345a882c715e100860038b43058e2ac2006c6e70c821c04436882b008e06a400583eb015a1224012400b800e002c5b783bf058e09440068209021e2bdc372800716de03fc598400d80162cc40038b6f058e2bdc1df82510dca017408780ff297a0254010400b80ba002c087800d0a3600b4a5e810f004319f41df82c70dba00846c78af116a60e4433a94bf26ea409c03e8e6680430b1c93a88770fc600843b08ae8804349d443b87e326aa0efc12f82c7067a403443c87610d1200840b08aeb2cda03d4527402d801619f428d810f165649d44368819297a2cd4a5f9375165206ac596400d8016043c16386dd021221b4435900b001a00b446f8aed162a146c33a838d165621540988559004a031c594402d821221dc3f1810f028200b40b08c511645003600580b9021d002e93a810f000e002c53085690dca23e4599886d10d621dc3e6900b0f861f8c0068b210716579c88893f7040a0bcc12e82f91cf22ddc10a86890bb21a0458694cf156e005c0a4831505763a32006c0070016298447c8b3300820e4457c800d004a565c5ae404190de21b408780070016298436e8041147a2d0cb248855004a15642038b508083001c36e80f916a2011c42a854d14e60092005c0070dca2ccc02e81a90726083408a8b0d0412590a003c007009e012c00586d50db213a4273807903621a0412d806d03a9002e02580a1009a19dc025804f0bc61bfc104810910da211418a8087036209442f692c10b8e146c00592cd0452275c3298f1a8017012c0268677041204244368845010e013c0d882510be60f3c28d82290bda172c2e685c725820c54435882320160ce4196800b1b1a009436d86fb069e275c5af87331e0a54740208514810f15b40308eb12d0901b60478086809b001c340804d0ce2190c0278079036209440368ec12d0e152402587230dfe146c3974085a59e34da03cc04b0a36012c2b680070dfe07ca036c04f00961bfc0038681052a01b46218079031a31e4084831d10ee1cbc3c89203156901b603680798a36012a036c0070d02012c37f818d063a1cbc94588d5240602440c1958300490136027804b0a3631f49a08c8e8097062c026804b0592001c027829f00da1b945f9897918961c04436886b10ee42546ab87cd0f86) (ReplayFast.packedGroup 6 0x1304050400d80c600340638079003a346c3ed839300a20eaa006c013010e01e4006838b012900360068047002a0034087801d00c60244370885510fe223c40f93f702da30b400383d320a2023200ac0790026003400e80b901fa051c3709380802701e408780130cfa32a4484800d008d004e00d800d021e02541c8801d18a21f6c3e6804710aa1aec35f80a500823fe2006c015021e00dc00e867f265a18442688f5d150600b4a5f800d002609a40544013806a19fc00e8015021e00b401b932d0c223d742688a83001a004c69b802f09a219fc0da84290199004e33f84d115063d7469b80130df6189434d822309aa197c09e81b5082a0332016c67f0c2213445418f5d265a00dc0298055015600b48b688ce80ab05b4b5f81470d161ad4a4c885e80a719fc3088f5d09a200dc8bf805d07ca174c1f58c2f119a226c0a3830302460cb41a885c119f1003637d8a03001a4a3c8eb40358cfe006a00ac0150072025200ac07900da005401a8047812215640314035861e0e2c1b8839d003a01741b78ce710aa44c43e2820500921bc499c88ee802b0dc41ce801d006a00540a3830316f900561c5801d053e0f940038ca90de2043c0d7801511161f143ea8214806b0dcc01a868720ae0dbc1ee8f10806b051c087838b2a2e1f2c143867f018100c68c8805c803b043c00e867301210076338800702ce098c617400b9c4a389c3538e1680130024079831d2516002c660801d024a0164018401d8016532414a80f329fa5114b2a831d2516536c34081bb001200741a5902f1a464cac03280470bb2194cb5f80d2803b4234079400b81e6002400e800b211900c618e928b052a53f4a6d8681265a08e4038910b00ca0212005c31d25160a54a7e8681265a049455c8053006a08e40a6910b0df6002a00ec0f3063a4a2cb2a82950d024cb4004834b003a04940de805304d6069c038401d81e60c74945829529fa1a04996800900aa0074018819d014602bc06b812e81471a0499680f300aa00c418e928b0266007469b819d2caa060c14a81bb001204540518d87088a19a434484ad018a15ac2b3813f026214ac41788950e510316340932d1a6e20748b8872f0692001c2e0816d085610a402e8d03034a031202ac295001201540a68c951489015618e82952caa0d2c340800b0472015409340f381e64964ad88009052a1a0499680ff2866394402a814d192a0c9401a87a5251503fe14a888081e74964ad891c72991031606280ff072608341a640e19c9e4672066c0cd035a121206dcf131a8223bc0bc87a71c75022e0fb941a8097085c8c44041850e030201bc0370ade010433b800726aa174c0af8263155617dc149849e808315bc0484037809600dc0c7856d00821b8403140418a92438c65d854910ca402c87186c30081012e2b48131031d00de390801b0ad2063c02585750e42006c04a8721003615a4025856d0ade063c2a4838b165603cc0458007006e03fa045c56f071603cc2b68b2b0e42006c2b4804b031e15241e99079098203fa025c10107162c7a020c5490e42408439586892dcd00e600d867d004500de260808a8037021c0d08079010e010400481470072006cac380628053051c813401b8036008e0048023028e00dc0148087000e19e436f84d300f100de0118d0c80530dcc00481b7025a012a011c05d011a00dc33f80290afe138c28d8087000e19e401182512526024403c8063026e153c1c8919e804700dc33f8029062e03840c88009028e0c0c08b851b032a008c79b8f9d1c26176437d81b50db5008e01b867f062e03849e5856900120c0c0a38191030600a40039207200612e42d980d701b6008c3dd8e6f1dee40d40bb8d2a804739ac01140db8cda176406d90e102d9045e1b797011f12495c6699206806f00e40d58187032e068c0488183032a153c01b87bb022e199434490fd011900de0d58009032e06540c881a30ad21c8c01c85c1006d06ae04381a101f201e40048147000e00e404386790dbe561403141a38dae061c0cb83810cd5061e0c38197862e03820c3c4390052021c00386790dbe060c28d80630342153480f4037ac1e39aca21811721ae0e0c33582f1006e435425980850792094a070c0e10ad21c8c01485c103b604dc28d8063267e065c04640e18ad200241c48cef0e3a196c32c81a3035600241c2838905d2583c2b480e1030e16fcabb41878976250a070c385030e583c19795a501c23a320d5c3890ad20024677888c834700a4004960d0b6615a49c680d7240d00a62b48009004306640148187062e583c010838883430e4403c4197ab36205a097c2532655022e2ba907917b20f3c0e0404b8332012c5c4856d033200a40c38d352a71021e00480868073066401c405f9a8e017201cd199031e1c8c01c805f030e00a404586d9032e0e141c4803505d2422a045c18f0b62009202fc1a1035606fa01cc18f007206ac0df81b10972344201cc18f0052061c01c8325006a30cc02640399aea2232014c19b034606c2004c12f0ad246640048191032a496402f837d0d02070c01c8397011653248178e6b0472442c37d8029001500e6340919925c6435401c40db821656bc06d41c38d02466411d8cc08013513c0eb8009025e08841cc812f0ad2077418b838905765692097c12f031e07ca097d28d017615d4097882f112a)))) (q (q (ReplayFast.packedGroup 6 0x13e129818f103900fe000802d007d006e0c4801b009d00ae578802b18e64622028d3c10115013669285772a85012ead89214808f2cac58c8d8f2dd101161d79543021d01065ad8b2d247e296a003d2d9000d00fe02b8006807b345c0034039a82e001a01bc709000d00c637b8006805f193c00340258e22001a011c70f000d00661968000800b00bc011805d0b360dcc01b800700020cb409b80050b360dcc2d4883b0efa05ec0c0802519d625ec79f8f210e1e00f4114921d0352074c0e88ee90e46379c0f581210cde03bc96f82ad012e1d5c3a987730f06059400c8138804b513c0068f20804700bc01180050b360dcc4bd842b004a40dc018805c804b001c7e780010e223f7479f887d2ee9008e002802d0b36390c6a6805d02ea05e47538f211a0e08a40b48fdb0aea0132002c02d073a56c4002918f219e4a4a002c05d0b3600b4ad89215073a00d418b919d06e600040fc832d0072399477c8f030b5220dc420802520161f8c0028c3d29860ebc35380228073166c1b9805d006f25ec10b8b2c806b00b40cf403180923c82017c00700ba00b4000870f0a422d6c5a78b0b166231ac26d80f12b2a297c2bf818f0e4631d4753839d2b6219fc0cc83172c3a07741c482bf271900b6003836d000100ae578867916a1009e0248d0a804b001c3b68d450e2235640bb8ebe8047181c9e48853017900060038001062a008c421908d00b2051409b805d0df200a40b58aa1242603b4327906f026a236405f928f127e246c206819b086e17140099563251200e2011c0070002002437c908d108601640758023000e000419982d88047001c0048001062a1be41528007000203b406e40098a3e001a002d2bb160d00060038005000200ac014805d213250d4ad883a3073a41ec0fd81f5208a22f48c78d470026020437b864f0e261c7c01281b30daa198496c4005805200140008082800b01740028023066d0016003864f00561bdc064805d021e3ea4469802922f23a5c6358c3d042e3c4c81782291f0624dc358863508363e92000c007000a00ac3018283000200a428f8373005a2a54017800900ea10d4214842f004e00c42b885c524220e9424884b12bf604dc01a8ea31f763ec47e28fbf07fe00fc07d8e0308ae50f43ff87e50e961fac40580cb07ae0f642639085218900d603382dd0c1a3a647da8fad1f6603ec01f943d0ffe20043a5811302b601da018c02b0c060a0c000806727e2269425282dd0c1a3a647da8fad03de03ec082874b06bd002601780290c3a0022017c0011f56599c3038031001100b6002802b0c0600b434e80e7097212dc0b78f191f4d00b60158603005d00160158603050600b4002802f99a61a72002c6030d3a307424884b3096e3e947d18fa1000a0ee421484031f3e01143f8402d952a00ac3018283000200a4017827b01b200d47d58ea304de18747e280751f7610d4214802710f600b201ac00100ce00a416e86070c1a00c403a96671d3210d4214842f2422009c7d68fb5096200b407b80cb1f66079c31b4031805218742108fa8805f00ac3018283005e0026301969f00021054210841b084600240188fab0c0e3ea2018c0010062181c78d8fc323aa08cc7c540319f963c748ea8073021d002610280090c0e44f402e4009840a00a47e38faf1f7a35245db8fc300124832017c02b0c060a0c000802900ea4fc45ad8435085210bc013802d0b3e3ed43068fc4805b599c0168fbb1e2a3ed48ea82331f0900b63068fb1045a3f12015c00700560394016839d208a57ec18b92b1033a01640cc851f02a500ae01480e52c4e00ac02e40098afe0022016c02d0052004a016c0e501d200a4a0d962701ca3e9c06a839d208a03848c7805e8057016c06d40298a42001a011c3311ace23a481b937c802715fc2ba8b5a801b071411440098aea28b2003c00d031a00240188023029600a40098079008200ac00386df001a146c0db813110ca06144118515020d00260208009001a146c0068013026217142b6802b029e01ac0498415085639344ca8d5502ea3ad2014c04102ad004e0208157006a00a401a807900ba004c023802d016a0444047402d806a0174023803700f2008c0a580070dbe2424016802e806f01e402080070dbe05c4056804b016d004e011814b001a026428d81090082001c36f8b1f006e004cb10402f82da010401580070dbe05c4017860f0f420694068845f0d6500d601a80bb008f146c0064035801a027c2cd81f2805700d40188047005a00d4023800d0062053c9a7802b00d6022474983f107be34dc1b74047801a00c4011800702da011c081809b00d6146c04980f9079e2c7c0bf80370142085c33b922b0b49011e006808d0a3601e40498111017500d6023803502d9011e018829f005b0034030809d19da1bec0164035801a00c40a780070cf2008c0a4829f0b9203e4030851b04a233b401686d12d920f3c01a8e528063011c020800980f20024063809502c6055c00386df022a1c6c3f18030808f01040a0802982c2045400386df008e00a40584047821e045436f890900f1010607c800c807338f48d58d46806f2c7c2aa80a0806b0474048402f82da03d4083810b0aaa13040d28aca805b00340c680f9007201840ac8e93064e038a00ecd0303f233e400dc6b1021d0056344807b23ba10543194013963e) (ReplayFast.packedGroup 5 0x309200bc00902222d2a00ac2171a2600241b9802d073a043c370821716360e2c0c9912b0d562d7c0068f24800f463c9494001821e00a40048303005a00041b9800716560054aa18b2d009a136c71080170d524f5a00ac009165600b4598801502522cb200ace3922f230f474a400780120dcc00080070dc2005433892ef000200b40038015004204ac57481191a49008657b80090ce21b841b9802d042e2fe4a898193072600ac5348b83031e0082015c2170ce21bc495c83af005e15ec2be87db0fba1f64261884510321df43e3900b09fe13e484b94c307aa0f4436386cb09c21a4435285ed20a608c408d40158dc2097457c800906e619d4269400780120dcc0008b4f042e00aa000c00115da043c000802d1602002433a8b2d0dde2cac26d815d000e037c95f8395102e208480588230f02145c28c817b02fa15dc2c2858700d203dc10e8793021a1a443934001805a043c018800105f200d458386f32a2e00545af40358012043c0008675006200b401a800701be2c12003c009000d00d600482f902a21afc484800780520dca000c02d000234945748119005204aa000c031060600b40878001170e1bcca8b803716be1a2401a85d1000d00060168303006e0004a2a80192afe381201bc39d1c6a0064a2a4031860600b4087803700620e441c9802914ed00de1c9859b042e4774a2a8039003201f411491c31c2d00c68ee945507d601f2017c21706c249b200bc017006a01bc3448b0f0bb2001a00bc10f002e01bc3448b01161a2c3c57486df006200bc01489090c4a0dcc04e8bf0802f01bc3448b0f0d02533c018802f2dde005cbca9230800335f40004033a8ba0002012c0370001008e1938000803f0094000401b80460002006c001004a000400685bf22de008c8f09562801b00fc10280290452013c00685490ada15bc0c781c9005a012ca27801b1722304c47084c10009006e5da80330036215400f84dd0fb601146238d2918c500ce36f86e10d7e06e40618a2704ba054464e401f976a15d49b4400d805a003200dcb2b2156544a006c001009e00a4b138229007e008c01880092a460034173803504fa518400f80330bba0c6449a83350e4604dc0e8866f09b20dcc0259627261e043c63980471eee467c7318aec801b000401885d90c6a213c01180290e4618c432b868922fe589c027805100960024987803f082a108c006801b036500368ba8bb506e60034059805d021e31cc08f80471682388459e40518002008c01888bd0e46176432c8940809f00240008029004608a49e0802d00963e6c68e804f103a063c0e480510037006c002404f8062013c1e18e1b2759)) (q (ReplayFast.packedGroup 4 0x1040058a5e800b000409b8005005a0e74ad88006800b0024001810f0002012468a8431000a3c24352944505ca3c9a001c009021e00b400081370032004417c800d00fe40dc2159293073a10c400286b11bd63d8c7a08b8d0462000a006c017021e004400080210d4e1ac4006802d0052012a006c009000a000409b8019001a16fc1b98d650836050c0c54021805a00a40258d4f02ea3aaa00bc02d22e900460168001026e005c00890370042033c8ca8f988043005c00890370046000409b8019021e003c09d802100de0034012802927823594ab78f48804300240068205005a298c58786f1075e1f743ec87c72016530c3528005004258740c890e480432c3c1ce8b231a7a0c3c0ba833e8023005c0068205021e0004007802d026e4a4c1ce83af1f321f643f1900b27ee2c3c59194c307161f2c19a86890d3e004414386d725b62d1200cc00d005a00cca2d8334802f00a468e40159a4205cc0bc8026801f00b40148014801743ec0b992ba8007010c8699400800300040878003005a0c5c3408295001e49640538a75110200647fb803b05e2002c01e9714802b00245a78b0502322d2a001c0290012000c5958b31256a2cb2001c015163e00b4004838b169e0dcc58588f116b60c3c07892bf1032000a00ac015001200b400b8be30232) (q (ReplayFast.packedGroup 2 0x4b1c27d944f02aa1b8409b800703b615242b4818f0ade242426e800d1a0e004c791400d826e085c58f8af716820e2c7248d2916dd001e0168a5114a61bc4187833f0f8e1f74af380292e2900160048003021e0004007813b0dc200b409b80051a06006c0148373002a56c41328cd319f2007435684d723c2) (ReplayFast.packedGroup 1 0xf805d00060004007802900120dcc598800b1659000e000800f0276043c001802d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33642 : (runProg 6 (evenMask 217) (s33642,get4 s33642 0) p33642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h76 h84 h90 h94 h96 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R (R Z4810 u76 76) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,(R Z5491 u120 120),Z1782,Z1782⟩,⟨(R Z2612 u122 122),Z7038,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R Z967 u84 84),Z4952,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z5725,Z1968,Z1968⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7220,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5089 u20 20) u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2164 108),Z6745,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7417,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4554 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1490,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1490,Z1490⟩,⟨Z2414,(R Z6907 u28 28),Z2414,Z2414⟩,⟨Z3439,(R Z7657 u31 31),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,(R Z4857 u76 76),Z788,Z788⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5539 u120 120),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2651,Z7077,Z2651,Z2651⟩⟩,⟨⟨Z288,(R (R (R Z3977 u20 20) u76 76) u84 84),Z288,Z288⟩,⟨Z1077,(R Z4980 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z5758 u107 107) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2881,(R Z7255 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5109 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6784 u31 31),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u126 Z3207 126),(R Z7456 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,(R (R Z4610 u107 107) u120 120),Z647,Z647⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5239 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2469,Z6929,Z2469,Z2469⟩,⟨Z3498,(R (R Z7734 u28 28) u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z4884 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),(R Z5598 u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2671,(R Z7139 u31 31),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4051 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨Z2044,Z5818,Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z7286,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z462,(R Z4357 u120 120),Z462,Z462⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5141 u20 20) u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2344 u125 125),(R (R Z6839 u28 28) u31 31),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,(R Z7537 u31 31),Z3337,Z3337⟩⟩,⟨⟨Z676,(R Z4722 u120 120),Z676,Z676⟩,⟨(R u65 Z1695 65),Z5275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2499 108),(R Z6972 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3555,(R Z7760 u28 28),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u90 Z907 90),(R (R Z4915 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1936,(R (R Z5629 u96 96) u120 120),Z1936,Z1936⟩,⟨(R u117 Z2761 117),(R Z7193 u31 31),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4146 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z6325,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7350,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z514,(R (R Z4434 u96 96) u107 107),Z514,Z514⟩,⟨Z1388,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z6887,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R Z7602 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1741 100),Z5420,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7001 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3618,(R Z7794 u31 31),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z764,(R Z4818 u76 76),Z764,Z764⟩,⟨Z1791,(R (R Z5512 u96 96) u107 107),Z1791,Z1791⟩,⟨Z2623,Z7046,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z4959,Z1044,Z1044⟩,⟨Z1973,Z5730,Z1973,Z1973⟩,⟨Z2825,(R Z7228 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4184 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5094 u20 20) u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u108 Z2177 108),(R Z6754 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3107 108),(R Z7435 u31 31),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z621,Z4562,Z621,Z621⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5219 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2423,Z6911,Z2423,Z2423⟩,⟨Z3446,(R Z7694 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4865 u76 76) u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5546,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2657,(R Z7086 u31 31),Z2657,Z2657⟩⟩,⟨⟨Z292,(R Z3983 u76 76),Z292,Z292⟩,⟨Z1088,(R Z4984 u96 96),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z5777,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,(R Z7262 u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4241 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1317 90),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2316 u61 61),Z6791,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7481,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4624,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5244 u96 96) u120 120),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6936 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3505,(R (R Z7739 u28 28) u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R (R Z4891 u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1903 117),(R Z5603 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7146,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z315 7),Z4068,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R Z5018 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u36 36),(R Z5825 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2946 57),Z7301,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4371 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1373,(R (R Z5146 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2348,(R Z6846 u28 28),Z2348,Z2348⟩,⟨Z3352,Z7587,Z3352,Z3352⟩⟩,⟨⟨Z682,(R (R Z4738 u76 76) u96 96),Z682,Z682⟩,⟨(R u65 Z1703 65),Z5285,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6979,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z7767 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),Z4922,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,(R Z5636 u96 96),Z1948,Z1948⟩,⟨(R (R u117 Z2769 117) u125 125),Z7200,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z6577 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z7365 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4459 u96 96) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R (R Z5167 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u126 Z2390 126),(R Z6891 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,Z7613,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),(R Z5435 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2579,(R Z7006 u31 31),Z2579,Z2579⟩,⟨Z3633,Z7830,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,(R (R Z4830 u76 76) u96 96),Z772,Z772⟩,⟨(R Z1817 u107 107),(R Z5516 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,Z7051,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z4968,Z1054,Z1054⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R u63 Z2834 63),Z7241,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4203 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2204,Z6759,Z2204,Z2204⟩,⟨(R u108 Z3117 108),Z7443,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z628,(R Z4578 u120 120),Z628,Z628⟩,⟨(R u62 Z1515 62),Z5228,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2449 u107 107),Z6917,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,(R Z7698 u31 31),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R Z4871 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5557 u107 107),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2661,Z7104,Z2661,Z2661⟩⟩,⟨⟨Z296,(R (R Z4013 u76 76) u107 107),Z296,Z296⟩,⟨Z1100,(R Z4989 u96 96),Z1100,Z1100⟩,⟨(R u71 Z2018 71),(R Z5794 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z7269,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4319 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5120 u20 20) u84 84) u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z6811,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3317,(R Z7492 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z656,(R Z4640 u120 120),Z656,Z656⟩,⟨(R (R Z1632 u28 28) u64 64),Z5260,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u108 Z2486 108),(R Z6950 u31 31),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3524,(R Z7747 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R (R Z4906 u20 20) u84 84),Z864,Z864⟩,⟨(R u117 Z1914 117),(R Z5609 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u100 Z2706 100),Z7175,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4123 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5029,Z1129,Z1129⟩,⟨(R u100 Z2067 100),(R Z5854 u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),Z7332,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4387 u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1377,(R (R Z5151 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u62 Z2358 62),Z6857,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3359,(R Z7591 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z4743 u76 76),Z689,Z689⟩,⟨Z1720,Z5292,Z1720,Z1720⟩,⟨(R u121 Z2535 121),Z6986,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7774 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z4927,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨(R u62 Z2783 62),(R Z7206 u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4161 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R Z6721 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7391,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z545 u107 107),Z4527,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,(R (R Z5173 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,⟨Z3424,Z7626,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1753 100),Z5457,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2585,Z7020,Z2585,Z2585⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,(R (R Z4836 u76 76) u96 96),Z779,Z779⟩,⟨(R u100 Z1848 100),(R Z5533 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2645,(R Z7072 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z269,(R Z3895 u76 76),Z269,Z269⟩,⟨(R u117 Z1064 117),Z4972,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),(R Z5744 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2863 117),(R Z7250 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z387,Z4215,Z387,Z387⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5105 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2213 u44 44),(R Z6769 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3193 62),(R Z7450 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z635,(R Z4594 u107 107),Z635,Z635⟩,⟨Z1591,Z5233,Z1591,Z1591⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6922 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3472,(R Z7703 u31 31),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R Z4877 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R Z5569 u120 120),Z1871,Z1871⟩,⟨Z2665,Z7126,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4039 u76 76) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5804 u107 107) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2904 u64 64),Z7278,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z444,(R Z4335 u107 107),Z444,Z444⟩,⟨Z1341,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨Z2334,Z6816,Z2334,Z2334⟩,⟨Z3326,(R (R Z7522 u28 28) u31 31),Z3326,Z3326⟩⟩,⟨⟨Z665,(R Z4663 u120 120),Z665,Z665⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2493 108),Z6965,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3545,(R Z7752 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R (R Z4911 u20 20) u84 84),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1927,(R (R Z5619 u96 96) u107 107),Z1927,Z1927⟩,⟨(R u117 Z2749 117),Z7183,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4136 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6145,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z7340,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,Z4414,Z499,Z499⟩,⟨Z1384,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1384,Z1384⟩,⟨(R u62 Z2365 62),Z6876,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4748 u76 76) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5300 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6995 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,(R Z7785 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3866,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z958,Z4931,Z958,Z958⟩,⟨Z1960,(R Z5718 u107 107),Z1960,Z1960⟩,⟨(R u62 Z2790 62),Z7216,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4168 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R (R Z5067 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z2159 u44 44),Z6737,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3048 121),Z7406,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,(R Z4541 u120 120),Z557,Z557⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z5180 u20 20) u84 84) u120 120),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2408,Z6900,Z2408,Z2408⟩,⟨Z3430,(R Z7652 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R Z4773 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z5475 u107 107),Z1758,Z1758⟩,⟨(R Z2607 u122 122),Z7025,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R (R Z4813 u76 76) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),(R Z5496 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,Z7040,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),(R Z4953 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,Z5726,Z1969,Z1969⟩,⟨(R u126 Z2815 126),Z7222,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5091 u20 20) u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u108 Z2166 108),Z6746,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7418,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4555 u107 107),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z5208,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2415 63),(R Z6908 u31 31),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,(R (R Z7688 u28 28) u31 31),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R Z4860 u76 76),Z799,Z799⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5540,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2652,Z7079,Z2652,Z2652⟩⟩,⟨⟨Z289,(R (R (R Z3978 u20 20) u76 76) u84 84),Z289,Z289⟩,⟨Z1079,(R Z4981 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5759 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2882,(R Z7256 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z415 65),Z4228,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5110 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6786,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7458 u31 31),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z649,(R (R Z4611 u107 107) u120 120),Z649,Z649⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5240 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6930,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3500,(R (R Z7735 u28 28) u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4886 u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R (R Z5599 u96 96) u107 107),Z1899,Z1899⟩,⟨Z2677,(R Z7140 u31 31),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4052 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,Z5013,Z1118,Z1118⟩,⟨Z2050,(R Z5820 u120 120),Z2050,Z2050⟩,⟨(R u57 Z2940 57),Z7294,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4358 u120 120),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1368,(R (R Z5142 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2345 u125 125),(R Z6841 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,(R Z7568 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z677,(R (R (R Z4733 u20 20) u76 76) u84 84),Z677,Z677⟩,⟨(R u65 Z1698 65),(R Z5277 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2500,(R Z6973 u31 31),Z2500,Z2500⟩,⟨Z3572,(R Z7761 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z908 90),(R (R Z4916 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1937,(R Z5632 u96 96),Z1937,Z1937⟩,⟨(R u117 Z2764 117),Z7195,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4150 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5042,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z6409 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z7356 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z515,(R (R Z4435 u96 96) u107 107),Z515,Z515⟩,⟨Z1389,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1389,Z1389⟩,⟨(R u126 Z2382 126),Z6888,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z7603 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z705,Z705⟩,⟨Z1743,Z5421,Z1743,Z1743⟩,⟨Z2560,(R Z7002 u31 31),Z2560,Z2560⟩,⟨Z3619,(R Z7795 u31 31),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,(R Z4819 u76 76),Z768,Z768⟩,⟨(R u100 Z1792 100),(R Z5513 u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2629,Z7047,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),Z4961,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1974,Z5732,Z1974,Z1974⟩,⟨(R u63 Z2830 63),Z7231,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4194,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5095 u20 20) u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2180,(R Z6755 u31 31),Z2180,Z2180⟩,⟨(R u108 Z3114 108),Z7439,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z623,Z4566,Z623,Z623⟩,⟨(R u62 Z1504 62),(R Z5222 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2429,Z6912,Z2429,Z2429⟩,⟨Z3449,(R Z7695 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z4868 u76 76) u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5548 u120 120),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2658,(R Z7097 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z293,(R Z3994 u76 76),Z293,Z293⟩,⟨Z1090,(R Z4985 u96 96),Z1090,Z1090⟩,⟨(R u71 Z2012 71),(R Z5790 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2890,(R Z7263 u31 31),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z424 65),(R Z4243 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1322 90),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2318 u61 61),Z6795,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7482,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,Z4627,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5245 u96 96),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u108 Z2481 108),(R Z6937 u31 31),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3506,(R (R Z7740 u28 28) u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z4892 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),(R (R Z5605 u96 96) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2694,Z7147,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z316 7),Z4084,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),(R Z5021 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2056 u36 36),(R Z5829 u120 120),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4379,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1374,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1374,Z1374⟩,⟨(R u62 Z2351 62),(R Z6847 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,(R (R Z7588 u28 28) u31 31),Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4740 u76 76),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5286,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z6980,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z7768 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z930,Z4923,Z930,Z930⟩,⟨Z1949,(R (R Z5640 u96 96) u120 120),Z1949,Z1949⟩,⟨(R (R u117 Z2770 117) u125 125),Z7201,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4158 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z6581 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7368 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4519 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1393,Z1393⟩,⟨(R u126 Z2391 126),(R Z6892 u31 31),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,Z7615,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),(R (R Z5440 u96 96) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2581,(R Z7007 u31 31),Z2581,Z2581⟩,⟨Z3635,Z7831,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3694,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,(R (R Z4832 u76 76) u96 96),Z774,Z774⟩,⟨(R u100 Z1845 100),(R (R Z5518 u96 96) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2642,(R Z7059 u31 31),Z2642,Z2642⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u117 Z1056 117),Z4969,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),Z5738,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2842 63),Z7243,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4211,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1256 u26 26),(R (R Z5100 u20 20) u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2207,Z6761,Z2207,Z2207⟩,⟨(R Z3119 u122 122),(R (R Z7444 u28 28) u31 31),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z629,(R Z4579 u120 120),Z629,Z629⟩,⟨(R u62 Z1516 62),Z5229,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6919,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3469,(R Z7699 u31 31),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1863 100),Z5559,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2662,Z7112,Z2662,Z2662⟩⟩,⟨⟨Z297,(R (R Z4014 u76 76) u107 107),Z297,Z297⟩,⟨Z1101,Z5002,Z1101,Z1101⟩,⟨(R u71 Z2019 71),(R Z5797 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2899 u64 64),Z7273,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4326,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5121 u20 20) u84 84) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2325,Z6812,Z2325,Z2325⟩,⟨Z3318,(R Z7503 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z657,Z4642,Z657,Z657⟩,⟨Z1659,Z5261,Z1659,Z1659⟩,⟨(R u108 Z2487 108),Z6959,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3528,(R Z7748 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4907 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1919,(R Z5611 u96 96),Z1919,Z1919⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7178 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4124 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5030,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),(R Z5860 u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2957 121),(R Z7333 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4391,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,(R (R Z5152 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u62 Z2360 62),Z6858,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,(R Z7592 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z691,(R Z4744 u76 76),Z691,Z691⟩,⟨Z1729,(R Z5295 u120 120),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6991,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3595,(R Z7777 u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R Z942 u20 20),(R Z4928 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1956,Z5711,Z1956,Z1956⟩,⟨(R u62 Z2786 62),Z7208,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4162 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1182,Z1182⟩,⟨Z2136,Z6723,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7396,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z547,Z4528,Z547,Z547⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2402,Z6896,Z2402,Z2402⟩,⟨Z3425,Z7630,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1754 100),(R Z5461 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2586,Z7021,Z2586,Z2586⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z780,(R (R Z4850 u76 76) u107 107),Z780,Z780⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5534,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2646,(R Z7073 u31 31),Z2646,Z2646⟩⟩,⟨⟨Z270,(R (R Z3903 u20 20) u84 84),Z270,Z270⟩,⟨(R u117 Z1067 117),Z4973,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),(R Z5750 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2864 117),(R Z7251 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4218 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6780,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7451 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z641,(R Z4595 u107 107),Z641,Z641⟩,⟨(R Z1600 u96 96),(R Z5236 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2454,(R Z6923 u31 31),Z2454,Z2454⟩,⟨Z3475,Z7717,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z828 1),(R (R Z4880 u76 76) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1893,Z5570,Z1893,Z1893⟩,⟨Z2666,(R (R Z7128 u28 28) u31 31),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4040 u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,Z5006,Z1108,Z1108⟩,⟨Z2024,(R Z5809 u107 107),Z2024,Z2024⟩,⟨(R u57 Z2933 57),Z7280,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z453,Z4342,Z453,Z453⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5138 u20 20) u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,⟨Z3328,(R Z7531 u31 31),Z3328,Z3328⟩⟩,⟨⟨Z666,(R Z4683 u120 120),Z666,Z666⟩,⟨(R u65 Z1689 65),(R Z5268 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z6968,Z2495,Z2495⟩,⟨Z3546,(R Z7753 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z895 90),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1928,(R Z5625 u96 96),Z1928,Z1928⟩,⟨(R u117 Z2755 117),Z7189,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5036,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6209,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7342,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z500,(R Z4427 u96 96),Z500,Z500⟩,⟨Z1385,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1385,Z1385⟩,⟨(R u62 Z2367 62),Z6884,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3380,(R Z7597 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R Z701 u94 94),(R Z4749 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1738 u36 36),Z5301,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2547 121),(R Z6996 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z7788 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3868,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z961,Z4932,Z961,Z961⟩,⟨Z1963,(R Z5720 u107 107),Z1963,Z1963⟩,⟨(R u62 Z2792 62),(R Z7217 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4170 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R (R Z5068 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2160 u44 44),(R Z6738 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z3059 121),Z7412,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4542 u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1484,(R (R Z5181 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u63 Z2409 63),Z6903,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3433,(R Z7653 u31 31),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z745 71),(R Z4777 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z5479 u107 107),Z1763,Z1763⟩,⟨(R Z2608 u122 122),Z7030,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z4815 u76 76),Z758,Z758⟩,⟨(R Z1788 u36 36),(R Z5510 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2619,Z7042,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z4955,Z969,Z969⟩,⟨Z1971,Z5727,Z1971,Z1971⟩,⟨(R u126 Z2816 126),Z7224,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4182 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5092 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2171,Z6751,Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7420,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z609,Z4558,Z609,Z609⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5209 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u63 Z2418 63),Z6909,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4861 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5542 u107 107),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2655,Z7080,Z2655,Z2655⟩⟩,⟨⟨Z290,(R (R (R Z3979 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨Z1082,(R (R Z4982 u96 96) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5763,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,(R Z7258 u31 31),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z418 65),Z4231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6788,Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7459 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z650,(R Z4614 u107 107),Z650,Z650⟩,⟨(R Z1605 u127 127),(R Z5241 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6931,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3501,(R (R Z7736 u28 28) u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z4887 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R Z5600 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2687 u36 36),(R Z7142 u31 31),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z310 7),Z4055,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,Z5014,Z1121,Z1121⟩,⟨(R Z2052 u36 36),Z5821,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2941 57),Z7295,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4359 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1369,(R (R Z5143 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2346 u125 125),(R Z6843 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z679,(R Z4734 u76 76),Z679,Z679⟩,⟨(R u65 Z1700 65),(R (R Z5282 u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2504,Z6975,Z2504,Z2504⟩,⟨Z3574,(R Z7762 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R (R (R Z4918 u20 20) u84 84) u120 120),Z909,Z909⟩,⟨Z1939,(R Z5633 u96 96),Z1939,Z1939⟩,⟨(R (R u117 Z2766 117) u125 125),Z7197,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4151 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5044 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R Z6497 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7357 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z519,(R Z4439 u96 96),Z519,Z519⟩,⟨Z1390,(R (R Z5165 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u126 Z2384 126),Z6889,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,(R Z7604 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z5424,Z1744,Z1744⟩,⟨Z2572,(R Z7003 u31 31),Z2572,Z2572⟩,⟨Z3620,(R Z7796 u31 31),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,(R (R Z4823 u76 76) u120 120),Z770,Z770⟩,⟨(R u100 Z1794 100),(R Z5514 u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2632,Z7048,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z4963 u120 120),Z1051,Z1051⟩,⟨Z1975,Z5733,Z1975,Z1975⟩,⟨Z2832,Z7237,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z366 71),Z4195,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5096 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2187 u122 122),Z6756,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3115,Z7441,Z3115,Z3115⟩⟩,⟨⟨Z625,Z4567,Z625,Z625⟩,⟨(R u62 Z1509 62),Z5224,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2431,Z6915,Z2431,Z2431⟩,⟨Z3452,(R Z7696 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4869 u76 76) u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1860 100),(R Z5552 u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2659,(R Z7098 u31 31),Z2659,Z2659⟩⟩,⟨⟨Z294,(R (R Z3999 u76 76) u96 96),Z294,Z294⟩,⟨Z1093,(R Z4986 u96 96),Z1093,Z1093⟩,⟨(R u71 Z2013 71),(R Z5791 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2891,Z7266,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1328 90),(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2319 u61 61),(R Z6808 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3302 126),Z7488,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,Z4630,Z654,Z654⟩,⟨(R (R Z1630 u31 31) u64 64),Z5258,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2482,Z6940,Z2482,Z2482⟩,⟨Z3517,(R Z7741 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z4901 u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1909 117),(R Z5606 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u100 Z2695 100),Z7155,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4086 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R Z5022 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2057 100),(R Z5840 u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7325,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z484,Z4383,Z484,Z484⟩,⟨Z1375,(R (R Z5149 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u62 Z2354 62),(R Z6851 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,(R Z7589 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z685,(R Z4741 u76 76),Z685,Z685⟩,⟨Z1706,Z5287,Z1706,Z1706⟩,⟨(R u57 Z2516 57),(R Z6982 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,(R Z7769 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z4924 u96 96),Z935,Z935⟩,⟨Z1953,(R (R Z5650 u96 96) u120 120),Z1953,Z1953⟩,⟨(R (R u117 Z2771 117) u125 125),Z7202,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4159 u20 20) u84 84),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7389,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4523,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u90 Z1424 90),(R (R Z5170 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2393 126),Z6893,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,Z7620,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1751 100),Z5454,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2582,(R Z7008 u31 31),Z2582,Z2582⟩,⟨Z3641,Z7848,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z775,(R (R Z4833 u76 76) u96 96),Z775,Z775⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5519 u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2643,Z7069,Z2643,Z2643⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u117 Z1058 117),(R Z4970 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1984 7),(R Z5740 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2843 63),Z7246,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4212,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2210 u44 44),Z6762,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z3191 62),(R Z7446 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z631,Z4582,Z631,Z631⟩,⟨(R u62 Z1520 62),Z5230,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2451 u127 127),Z6920,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,(R Z7700 u31 31),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z4874 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5560,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2663,(R Z7119 u31 31),Z2663,Z2663⟩⟩,⟨⟨Z298,(R (R Z4015 u76 76) u107 107),Z298,Z298⟩,⟨Z1102,(R Z5003 u107 107),Z1102,Z1102⟩,⟨(R u71 Z2021 71),(R (R Z5799 u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2900 u64 64),Z7275,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5122 u20 20) u84 84) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2330,Z6813,Z2330,Z2330⟩,⟨Z3319,(R Z7513 u31 31),Z3319,Z3319⟩⟩,⟨⟨Z663,Z4651,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R Z6961 u28 28),Z2488,Z2488⟩,⟨Z3531,(R Z7749 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4908 u20 20) u84 84) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,(R (R Z5617 u96 96) u107 107),Z1924,Z1924⟩,⟨(R u117 Z2746 117),Z7181,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4130 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5031,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z6029,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2961 121),(R Z7334 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4399,Z493,Z493⟩,⟨Z1379,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1379,Z1379⟩,⟨(R u62 Z2362 62),Z6866,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z693,(R Z4745 u76 76),Z693,Z693⟩,⟨Z1732,Z5296,Z1732,Z1732⟩,⟨(R u121 Z2541 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7780 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z943,Z4929,Z943,Z943⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z7210,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4163 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1184,(R (R Z5065 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2145,Z6725,Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z7398,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z548,Z4532,Z548,Z548⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5176 u20 20) u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2404 63),Z6898,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3427,Z7631,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,Z5465,Z1755,Z1755⟩,⟨Z2596,Z7022,Z2596,Z2596⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,(R Z4853 u76 76),Z782,Z782⟩,⟨(R u100 Z1850 100),Z5535,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2647,Z7075,Z2647,Z2647⟩⟩,⟨⟨Z271,Z3967,Z271,Z271⟩,⟨Z1070,(R Z4976 u120 120),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5755 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7252 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4219 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z5107 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2280 108),Z6782,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3201 126),(R Z7452 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z644,(R Z4599 u107 107),Z644,Z644⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5237 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2458,Z6926,Z2458,Z2458⟩,⟨Z3489,Z7730,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4881 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u53 53),(R Z5574 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2667,(R Z7134 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),(R Z4042 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,Z5007,Z1109,Z1109⟩,⟨Z2030,(R (R Z5814 u107 107) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2936 57),Z7284,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z455,Z4343,Z455,Z455⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2339,(R Z6830 u31 31),Z2339,Z2339⟩,⟨Z3333,(R Z7532 u31 31),Z3333,Z3333⟩⟩,⟨⟨Z667,Z4686,Z667,Z667⟩,⟨(R u65 Z1692 65),Z5269,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2497 108),Z6969,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3547,(R Z7757 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R (R Z4913 u20 20) u84 84),Z897,Z897⟩,⟨Z1931,(R Z5626 u96 96),Z1931,Z1931⟩,⟨(R u117 Z2757 117),Z7191,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6245,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7344 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z503,(R Z4430 u96 96),Z503,Z503⟩,⟨Z1386,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1386,Z1386⟩,⟨(R u62 Z2368 62),Z6885,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3382,(R Z7598 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1739 100),(R Z5310 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2548 121),(R Z6998 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7789 u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3873,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z964 u84 84),(R Z4934 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,(R (R Z5722 u107 107) u120 120),Z1965,Z1965⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7218 u31 31),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4171 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1206,Z1206⟩,⟨Z2161,Z6742,Z2161,Z2161⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7413 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4543 u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1485,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1485,Z1485⟩,⟨(R u63 Z2411 63),Z6904,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3434,(R Z7654 u31 31),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z746 71),(R Z4778 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5482,Z1765,Z1765⟩,⟨(R Z2610 u122 122),Z7036,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R (R Z4817 u76 76) u107 107),Z761,Z761⟩,⟨(R Z1790 u36 36),(R Z5511 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2620,(R Z7043 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z1972,(R Z5729 u120 120),Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z7225,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4183 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u108 Z2175 108),Z6753,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3103 108),Z7422,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z620,Z4559,Z620,Z620⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5213 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2420 63),Z6910,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3445,(R Z7692 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z806 u76 76),(R Z4862 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1857 100),Z5543,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2656,Z7081,Z2656,Z2656⟩⟩,⟨⟨Z291,(R (R (R Z3980 u20 20) u76 76) u84 84),Z291,Z291⟩,⟨Z1084,(R Z4983 u96 96),Z1084,Z1084⟩,⟨(R u71 Z2007 71),(R Z5765 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,(R Z7260 u31 31),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z421 65),Z4232,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1316 90),(R (R Z5113 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2310,Z6790,Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7460 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z651,Z4623,Z651,Z651⟩,⟨Z1620,(R Z5242 u96 96),Z1620,Z1620⟩,⟨(R (R Z2479 u44 44) u64 64),Z6934,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,(R (R Z7738 u28 28) u31 31),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z4889 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5601 u96 96),Z1902,Z1902⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7143 u31 31),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z314 7),Z4062,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),Z5016,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u36 36),Z5823,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2945 57),(R Z7298 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,Z4362,Z473,Z473⟩,⟨Z1372,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1372,Z1372⟩,⟨(R Z2347 u125 125),(R Z6845 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7579 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4737 u76 76),Z680,Z680⟩,⟨(R u65 Z1701 65),(R Z5283 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,⟨Z3575,(R Z7766 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z910 90),(R (R Z4919 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1940,(R (R Z5635 u96 96) u120 120),Z1940,Z1940⟩,⟨(R (R u117 Z2767 117) u125 125),Z7199,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5054 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R (R Z6533 u28 28) u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7364 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,(R Z4443 u96 96),Z531,Z531⟩,⟨Z1391,(R (R Z5166 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u126 Z2388 126),Z6890,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7612,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R (R Z5434 u96 96) u107 107),Z1746,Z1746⟩,⟨Z2576,(R Z7004 u31 31),Z2576,Z2576⟩,⟨Z3632,Z7826,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,(R (R (R Z4829 u76 76) u96 96) u107 107),Z771,Z771⟩,⟨(R u100 Z1797 100),(R Z5515 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2634,Z7050,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4966 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1976,(R Z5735 u120 120),Z1976,Z1976⟩,⟨(R u63 Z2833 63),(R Z7238 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4199,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R (R Z5097 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z6757,Z2200,Z2200⟩,⟨(R u108 Z3116 108),Z7442,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z626,Z4570,Z626,Z626⟩,⟨(R u62 Z1510 62),Z5227,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6916,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3456,(R Z7697 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z4870 u76 76) u107 107),Z811,Z811⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5556 u107 107) u120 120),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2660,Z7100,Z2660,Z2660⟩⟩,⟨⟨Z295,(R Z4010 u76 76),Z295,Z295⟩,⟨Z1098,(R (R Z4988 u96 96) u120 120),Z1098,Z1098⟩,⟨(R u71 Z2016 71),(R (R Z5793 u107 107) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2894,Z7267,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z428 65),(R Z4318 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5119 u20 20) u84 84) u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z6810,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7491 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z655,(R Z4639 u120 120),Z655,Z655⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5259 u107 107),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u108 Z2485 108),Z6945,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,(R Z7746 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R (R Z4904 u20 20) u84 84),Z859,Z859⟩,⟨(R u117 Z1911 117),(R (R Z5608 u96 96) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u100 Z2700 100),Z7158,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R Z5023 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2061 100),(R Z5850 u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2955 121),Z7329,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4386 u107 107),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1376,(R (R Z5150 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u62 Z2356 62),(R Z6854 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3357,(R Z7590 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z687,(R (R Z4742 u76 76) u107 107),Z687,Z687⟩,⟨Z1712,(R Z5289 u120 120),Z1712,Z1712⟩,⟨(R u57 Z2521 57),(R Z6983 u31 31),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3593,(R Z7771 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z4926,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,Z5709,Z1954,Z1954⟩,⟨Z2772,Z7204,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4160 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7390,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4524,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5172 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2394 126),Z6894,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z7624,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1752 100),Z5456,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2584,Z7016,Z2584,Z2584⟩,⟨Z3642,Z7852,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,(R (R (R Z4835 u76 76) u96 96) u120 120),Z777,Z777⟩,⟨(R u100 Z1847 100),Z5532,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2644,Z7071,Z2644,Z2644⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R u117 Z1062 117),Z4971,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),Z5741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2848 u53 53),(R (R Z7248 u28 28) u31 31),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z386,Z4214,Z386,Z386⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5104 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2212 u44 44),Z6763,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3192 62),(R Z7448 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z632,(R Z4591 u107 107),Z632,Z632⟩,⟨Z1590,(R Z5232 u120 120),Z1590,Z1590⟩,⟨(R (R Z2452 u107 107) u127 127),Z6921,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3471,(R Z7702 u31 31),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u1 Z825 1),(R Z4876 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1867 100),(R Z5563 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2664,Z7122,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z302 7),(R Z4023 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,Z5004,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5800 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2902 u64 64),Z7276,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z440,(R Z4334 u107 107),Z440,Z440⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2332,Z6815,Z2332,Z2332⟩,⟨Z3322,Z7519,Z3322,Z3322⟩⟩,⟨⟨Z664,Z4652,Z664,Z664⟩,⟨(R u1 Z1666 1),(R Z5265 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2491 108),Z6964,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3533,(R Z7751 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4910 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1925,(R (R Z5618 u96 96) u107 107),Z1925,Z1925⟩,⟨(R u117 Z2748 117),Z7182,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4135 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5033 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),Z6097,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2962 121),Z7338,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z497,(R Z4411 u120 120),Z497,Z497⟩,⟨Z1381,(R (R Z5155 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u62 Z2364 62),Z6869,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R Z7595 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z696,(R Z4746 u76 76),Z696,Z696⟩,⟨(R Z1734 u36 36),Z5298,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2542 121),(R Z6993 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7781 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3864,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z954,Z4930,Z954,Z954⟩,⟨Z1959,(R Z5714 u120 120),Z1959,Z1959⟩,⟨(R u62 Z2789 62),Z7213,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4167 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,(R (R Z5066 u20 20) u84 84),Z1191,Z1191⟩,⟨(R Z2157 u44 44),Z6726,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3046 121),Z7400,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,Z4534,Z551,Z551⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5178 u20 20) u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2407 63),Z6899,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3428,(R Z7634 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4771 u76 76) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z5467,Z1757,Z1757⟩,⟨Z2602,Z7024,Z2602,Z2602⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R (R Z4856 u76 76) u120 120),Z783,Z783⟩,⟨(R u100 Z1851 100),Z5537,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2649,Z7076,Z2649,Z2649⟩⟩,⟨⟨Z287,(R Z3974 u76 76),Z287,Z287⟩,⟨Z1076,Z4977,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5756 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2879,(R Z7254 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z395 1),Z4223,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R (R Z5108 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6783 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 Z3202 126),(R Z7455 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z646,(R Z4602 u107 107),Z646,Z646⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5238 u96 96) u107 107),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2463,Z6927,Z2463,Z2463⟩,⟨Z3491,(R (R Z7733 u28 28) u31 31),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z4883 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u53 53),(R Z5584 u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2668,(R Z7137 u31 31),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4050 u20 20) u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1112,(R Z5009 u120 120),Z1112,Z1112⟩,⟨Z2038,Z5817,Z2038,Z2038⟩,⟨(R u57 Z2937 57),Z7285,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4350,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5140 u20 20) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2342 u125 125),Z6837,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3335,(R Z7534 u31 31),Z3335,Z3335⟩⟩,⟨⟨Z675,Z4702,Z675,Z675⟩,⟨(R u65 Z1694 65),Z5271,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2498 108),Z6970,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3550,(R Z7758 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3826,Z87,Z87⟩,⟨(R u90 Z899 90),(R (R Z4914 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1935,(R Z5627 u96 96),Z1935,Z1935⟩,⟨(R u117 Z2758 117),(R Z7192 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5039 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z6269,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7348,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z512,(R Z4431 u96 96),Z512,Z512⟩,⟨Z1387,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1387,Z1387⟩,⟨(R u126 Z2377 126),Z6886,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R Z7600 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1740 100),(R Z5418 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7000 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3617,(R Z7790 u31 31),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3874,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z966 u84 84),Z4935,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z5723 u107 107),Z1966,Z1966⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7219,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2162 u44 44),Z6743,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3071,Z7416,Z3071,Z3071⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4546,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1487,(R (R Z5185 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u63 Z2413 63),Z6905,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3437,(R Z7655 u31 31),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4781 u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z5485 u120 120),Z1779,Z1779⟩,⟨(R Z2611 u122 122),Z7037,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33642 ok33642)
