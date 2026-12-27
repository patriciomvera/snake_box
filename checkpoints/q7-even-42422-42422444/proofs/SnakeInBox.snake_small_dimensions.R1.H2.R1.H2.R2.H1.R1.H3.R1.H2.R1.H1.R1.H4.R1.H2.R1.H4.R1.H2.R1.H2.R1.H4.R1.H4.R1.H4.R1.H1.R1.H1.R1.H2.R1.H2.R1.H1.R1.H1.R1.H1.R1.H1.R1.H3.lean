import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266664) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 126458468450406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131956832239816) (lf 7674737324360576057356) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 614411) (lf 119859653435456) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 128655074705448) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 1053958874459701320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 122056528871456) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1080990363466727526) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 8264961094718503436332) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 1080987070501879904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522857)) (node (node (lf 1279039888305635340) (lf 981890282084106264) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575601) (lf 8265042165009354391606) (lf 12953575601) (lf 12953575601)) (node (lf 193520556818512) (lf 6125039683181291503624) (lf 193520556818512) (lf 193520556818512)) (lf 3244399))) (node (node (node (lf 1597579) (lf 15704580136) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 7822284264148849655836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 1117024661466447984) (lf 13490512009) (lf 13490512009)) (node (lf 16175177963) (lf 7305703369191469744150) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552835717) (lf 1008916276754251848) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1008911876090232872) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 981870490874511384) (lf 1237015) (lf 1237015)) (node (lf 12819292311) (lf 7822284272944942678060) (lf 12819292311) (lf 12819292311)) (node (lf 122060220809414) (lf 1117021365750136932) (lf 122060220809414) (lf 122060220809414)) (lf 3522871)) (node (node (lf 10805829787) (lf 8265060162915189489688) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 128657491673142) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 91268592222216) (lf 15369789635) (lf 15369789635)) (lf 3473785))) (node (node (node (lf 13221568645) (lf 102266796335158) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8855355975473992138780) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 1053958873922830400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 7010483408616565243930) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302663) (lf 1080976069815566412) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1008918473160097832) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 1053965471798001740) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211535) (lf 108863462883376) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 1080947480969150488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276699) (lf 8855392013067104190508) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 1359910) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490121)) (node (node (lf 87045020344130017658339344) (lf 8855446045267516456984) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 128655746875456) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 6051207673089068548108) (lf 125909316706469) (lf 125909316706469)) (lf 83571943735320))) (node (node (node (lf 40134926082057) (lf 112162669387852) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 1117021360918298652) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849541) (lf 8855464081656258527296) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 6494001599448057430048) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 126458467762187) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 125358956118056) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 8412724220483030745172) (lf 132506252353681) (lf 132506252353681)) (node (lf 3277083) (lf 122059079008326) (lf 3277083) (lf 3277083))) (node (node (lf 10404098780955983101962) (lf 1053942378563813400) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575607) (lf 918836590779400246) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195735) (lf 7231754255613330292744) (lf 123710025195735) (lf 123710025195735)) (lf 3440993)) (node (node (lf 7084274890716363292816) (lf 1116978477548240924) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8412670172895966150788) (lf 1008918479200059468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 7010483400919983849484) (lf 131407143526599) (lf 131407143526599)) (lf 1116976279532273688)))) (node (node (node (node (lf 286739) (lf 109960223064104) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 864793393506025500) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1026943872825852000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407546245347) (lf 5903651740395191353366) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1663115) (lf 1035933474257109003) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 112162668904488) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 8265105225299742343240) (lf 7449747535) (lf 7449747535)) (node (lf 3080313) (lf 7305676355290286866468) (lf 3080313) (lf 3080313))) (node (node (lf 12013756563) (lf 131957099913328) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 9150404810258172526636) (lf 12550824099) (lf 12550824099)) (node (lf 120960574963908) (lf 8486529217773582450784) (lf 120960574963908) (lf 120960574963908)) (lf 3309867)) (node (node (lf 87971467575436) (lf 1053947876122034200) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115624206496) (lf 7822338321638029361206) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556703776) (lf 7453205256490795139080) (lf 193520556703776) (lf 193520556703776)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 102266125213740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 8486367050803601473564) (lf 56628540153895) (lf 56628540153895)) (node (lf 936859236700815496) (lf 1053952276852965440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177957) (lf 7453367393773962166294) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 128656283328584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1116998268757737512) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 1080992566852059208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 8855139800492854706200) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581239) (lf 8486367059599694495788) (lf 1581239) (lf 1581239)) (node (lf 999917328870719638) (lf 96766418878476) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375425)) (node (node (lf 10671579287) (lf 8265096191712208519192) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 8855446061760190873654) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 104462731952136) (lf 15504007331) (lf 15504007331)) (lf 3219847))) (node (node (node (lf 882795696314450053) (lf 918834388870463542) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1333088032240467976) (lf 128657491460124) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 1053959973434474560) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 87971265249306) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695903) (lf 1026937272333533268) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 1080976068271767592) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 1053967670821290060) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326223) (lf 130853695766576) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 7084324427007554584600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454618) (lf 1053965469650518060) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853197) (lf 114362363281476) (lf 14832853197) (lf 14832853197)) (lf 3457357)) (node (node (lf 123705863954589) (lf 8855464059666025971736) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342661) (lf 954873084648259656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1062975421309026468) (lf 7453160222693544607756) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 102264783069208))) (node (node (node (lf 84122371432581) (lf 123157785698400) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913991695816810634) (lf 918828887084204072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301381) (lf 1080992566315188288) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194349) (lf 91270202834976) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 1026943867054456872) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906966672) (lf 1053967671358160980) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211553) (lf 130855843250256) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 918836588766134296) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 1026922981836488758) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 5682272789415183171592) (lf 15101321423) (lf 15101321423)) (lf 3539297)) (node (node (lf 8265006124671624741008) (lf 7379472334386467536924) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 47834058006599) (lf 1080976073238118476) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128805) (lf 87970325725196) (lf 16175128805) (lf 16175128805)) (lf 102265051471900)))) (node (node (node (node (lf 1204357) (lf 116557292929064) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 119859250954268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120453641) (lf 1117015865373425760) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 6272631657866327261206) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 128655746490432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 125356808634408) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1026940575230492744) (lf 7449731143) (lf 7449731143)) (node (lf 1933532) (lf 7305766427282834440228) (lf 1933532) (lf 1933532))) (node (node (lf 5704491027) (lf 702645107438092312) (lf 5704491027) (lf 5704491027)) (node (lf 1499191) (lf 954865387127341100) (lf 1499191) (lf 1499191)) (node (lf 14765695172) (lf 8855473106447699329120) (lf 14765695172) (lf 14765695172)) (lf 3522861)) (node (node (lf 120957017759884) (lf 981894680130682904) (lf 120957017759884) (lf 120957017759884)) (node (lf 5033746499) (lf 1053954475205165110) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 6272631650169745866760) (lf 123709890896033) (lf 123709890896033)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 954857688062918700) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 7527172387765978988572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 8412634137495366893632) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676909) (lf 108861718052886) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 1080973869248479243) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 119860189790248) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 1053958874728136780) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 7305703380186586021930) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 864774695634141208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688375) (lf 1053952275510788140) (lf 16711688375) (lf 16711688375)) (node (lf 121510733373595) (lf 96767761055776) (lf 121510733373595) (lf 121510733373595)) (lf 3506497)) (node (node (lf 14966579351) (lf 1026940572009267224) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 1053968768856539190) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069)) (lf 85770966892555))) (node (node (node (lf 319495) (lf 1026920779659116598) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 1053965468576776220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 128657491755072) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 7305793443383040573466) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 1080980467862077524) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1026937269984591912) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 8855473095452583051340) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162391) (lf 111063425695806) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 8855211858086892765208) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 1053967668673806380) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1704016) (lf 15101304989) (lf 15101304989)) (lf 3424597)) (node (node (lf 123705863938201) (lf 774704900767809564) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377247941) (lf 1026930678686318664) (lf 125908377247941) (lf 125908377247941)) (node (lf 196819964190758) (lf 7010456379322219577356) (lf 196819964190758) (lf 196819964190758)) (lf 954846692946640920))) (node (node (node (lf 7379382255801213173892) (lf 15704998027) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 1026915279751708712) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 981896882375196744) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191877809) (lf 96767761055776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940553) (lf 1117015861950873696) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564880044) (lf 128658162090024) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 9150621005030519259220) (lf 14698586323) (lf 14698586323)) (lf 3227941)) (node (node (lf 8043492070650799079562) (lf 1008908581313708056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 7527136373262611120182) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099679) (lf 6493929528659879837704) (lf 122610245099679) (lf 122610245099679)) (lf 3506533)) (node (node (lf 2885984291) (lf 8264916049926136627228) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 1026937275756085332) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175128777) (lf 91268860657676) (lf 16175128777) (lf 16175128777)) (lf 954848891969896476)))) (node (node (node (node (lf 1335431) (lf 123154362794024) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1080966175620202524) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142137864) (lf 128658297012326) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1071986469458690218) (lf 6494001593950499291158) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112710479126669) (lf 119860189790215) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 900825483422728232) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 1117012567778066504) (lf 14966989007) (lf 14966989007)) (node (lf 1818814) (lf 114360215797796) (lf 1818814) (lf 1818814))) (node (node (lf 1243008891927805956) (lf 7084252369413516525592) (lf 1243008891927805956) (lf 1243008891927805956)) (node (lf 170428463505430) (lf 128655344107564) (lf 170428463505430) (lf 170428463505430)) (node (lf 188022797295638) (lf 9150666047623862812768) (lf 188022797295638) (lf 188022797295638)) (lf 3309873)) (node (node (lf 2080595991) (lf 1053952274168610840) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1053958873251741750) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 7231871349203642138632) (lf 123709957996704) (lf 123709957996704)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 128654403534855) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1053952274437046300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 9150503900445091135552) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143398363182) (lf 114359276273686) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 1035940073541779532) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1080973869248479272) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 1053959974239780940) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195149) (lf 111062083518506) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 963853888912687128) (lf 100615985488019) (lf 100615985488019)) (node (lf 2039961) (lf 8486421102795223040044) (lf 2039961) (lf 2039961)) (node (lf 120410684874907) (lf 1310752) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 35736342732825) (lf 1117012564556840984) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342723) (lf 918839889582719040) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848296484) (lf 122054918258696) (lf 195719848296484) (lf 195719848296484)) (lf 117656804573195))) (node (node (node (lf 1368199) (lf 1116992772206690358) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 8855464061865049227292) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 1053965470992695360) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 6125057710773940551712) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 128657222852694) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446929) (lf 1026938369496236072) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178579089) (lf 8265105231896812109908) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293463) (lf 114362363281476) (lf 3293463) (lf 3293463))) (node (node (lf 10268893321) (lf 7527091320773662916632) (lf 10268893321) (lf 10268893321)) (node (lf 1432179870104141854) (lf 1080992564973010988) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 8265136760400524181660) (lf 6051162634893771505672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490135)) (node (node (lf 106113677861009) (lf 1008892084880736284) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172896167502018) (lf 1117002671233892424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 7674539165976971395084) (lf 15504007335) (lf 15504007335)) (lf 1026904286984699928))) (node (node (node (lf 1138699) (lf 900825487650652224) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 918834384642424872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8117504253868195217548) (lf 9150503904843137646664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 107762877497376) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 1080989263955099748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080969475564863632) (lf 1117024657037197352) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134467) (lf 8486529212276024311894) (lf 14430134467) (lf 14430134467)) (lf 3326247)) (node (node (lf 1286173) (lf 1080966175351767064) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 1053947878135300150) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967038111) (lf 8781325793804024987656) (lf 14967038111) (lf 14967038111)) (lf 3424615)) (node (node (lf 12013838499) (lf 8855211860285916020764) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1117009268303659092) (lf 127007486189767) (lf 127007486189767)) (node (lf 16711983305) (lf 96766418878476) (lf 16711983305) (lf 16711983305)) (lf 128653330538524))))) (node (node (node (node (node (lf 155653) (lf 12483354664) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1053942378832248860) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 15705260218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 108861046964236) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1155211) (lf 1008911878707740736) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1080963973643681832) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 8855392028460266979400) (lf 5436465227) (lf 5436465227)) (node (lf 15168323762) (lf 130852622024736) (lf 15168323762) (lf 15168323762))) (node (node (lf 10403111059) (lf 1080990361923141643) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 8412535047308448284716) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 128658163056740) (lf 1744981) (lf 1744981)) (lf 3162411)) (node (node (lf 88521223397517) (lf 8265006119719660945432) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575585) (lf 1053952276181876790) (lf 12953575585) (lf 12953575585)) (node (lf 193520556818464) (lf 6272613635771236352008) (lf 193520556818464) (lf 193520556818464)) (lf 3285391))) (node (node (node (lf 1335443) (lf 131950455947304) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 981890282352541724) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 7896107289032050409536) (lf 14027399365) (lf 14027399365)) (node (lf 15906726117) (lf 96767089967126) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552966797) (lf 1026930675263766600) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 1026926274868150312) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 1053968770064498760) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 7674728331454972461094) (lf 3227907) (lf 3227907))) (node (node (lf 30238247673875) (lf 8412417942723020161048) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282290327) (lf 981890283426283564) (lf 12282290327) (lf 12282290327)) (node (lf 122060220809366) (lf 1117021365884354662) (lf 122060220809366) (lf 122060220809366)) (lf 3162431)) (node (node (lf 10805829783) (lf 8412634115505134338072) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1117012566570106934) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 864791193073483830) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 8855392024062220468288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090831) (lf 7231844337501482516506) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 1117004866834595916) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1026932871938015272) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 8855446073854818779212) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244303) (lf 111062486171696) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 1116976278524985368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911211163) (lf 1026940573351444524) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 107763951239216) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195211)) (node (node (lf 87046200935750735069642768) (lf 9150593950447406153752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 1080969476168351808) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 6272568601973985820684) (lf 15906676933) (lf 15906676933)) (lf 774702707851493400))) (node (node (node (lf 79790579942186610048679940) (lf 116560715898964) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 102266124468264) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871749) (lf 9150611986836148224064) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713616) (lf 7231871362397781671968) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5436219409) (lf 15705260167) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 15705260072) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966728) (lf 8486511196778003169364) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3391773) (lf 130855172161606) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 8855256894083166552088) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575599) (lf 954865387798429750) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 7453115184498247565320) (lf 15101321435) (lf 15101321435)) (lf 3473761)) (node (node (lf 8264866511433774596240) (lf 6715389547731715719196) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8412670172896167501956) (lf 1026932877709574220) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 7231844329804901122060) (lf 131407143526567) (lf 131407143526567)) (lf 85770966990876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286634503) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 900822190525055004) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1035951072080609376) (lf 1646665) (lf 1646665)) (node (lf 131407546245323) (lf 7305604289999667413014) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1155085) (lf 128655745875975) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 116560715481128) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 8486466154184659615816) (lf 5302214727) (lf 5302214727)) (node (lf 3080313) (lf 93469494558756) (lf 3080313) (lf 3080313))) (node (node (lf 14161240211) (lf 136355146424440) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 864793394579767340) (lf 12550824083) (lf 12550824083)) (node (lf 14765695186) (lf 1053967672163467360) (lf 14765695186) (lf 14765695186)) (lf 3326251)) (node (node (lf 120957017759898) (lf 8855301930079440338968) (lf 120957017759898) (lf 120957017759898)) (node (lf 1597507) (lf 981896881167237174) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 7674566185375712411656) (lf 123710025212113) (lf 123710025212113)) (lf 3408241))) (node (node (node (lf 1089541) (lf 102266125246508) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 1053947876390469660) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175202411205714526218) (lf 9150485886046581620800) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177933) (lf 7674728322658879438870) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 128656282812427) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 918844280247222312) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1117021363871088712) (lf 1712209) (lf 1712209)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 9150287705672744402968) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499289) (lf 1053947877464211500) (lf 1499289) (lf 1499289)) (node (lf 122610379350227) (lf 1228822) (lf 122610379350227) (lf 122610379350227)) (lf 3408193)) (node (node (lf 12819095707) (lf 8486457120597125791768) (lf 12819095707) (lf 12819095707)) (node (lf 46734143692867) (lf 9150593966940080570422) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442819) (lf 7453367386077380771848) (lf 15772442819) (lf 15772442819)) (lf 3416479))) (node (node (node (lf 1105927) (lf 954863185621057590) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508168) (lf 1080983767806246940) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921925) (lf 8855401031261475225664) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 7305649328194964455450) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695919) (lf 1035944471588290644) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 1117004865827602472) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595529) (lf 8855464088253328293964) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195157) (lf 107764890763326) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 7379472332187444281368) (lf 1253401) (lf 1253401)) (node (lf 104466155389082) (lf 8855446056262632734764) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853149) (lf 1605700) (lf 14832853149) (lf 14832853149)) (lf 3539277)) (node (node (lf 123705863954585) (lf 1053968766843273240) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 963880283903017032) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 7674521151578461880332) (lf 1892455) (lf 1892455)) (lf 864774700399067160))) (node (node (node (lf 110510650499205) (lf 125356808921188) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633913990596238000266) (lf 954857684640038952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 1117021363334217792) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107185) (lf 7305676353091263610912) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14026940557) (lf 1035951066443415563) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 128657893621800) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 9150611997831264501844) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3244321)) (node (node (lf 120409073885339) (lf 954865385785163800) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 128655344189494) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 5903633718300100444168) (lf 15101321375) (lf 15101321375)) (lf 3375461)) (node (node (lf 8265006124671490523280) (lf 7527046286976412385308) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56630687899719) (lf 1117004870257147980) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999717) (lf 90169349013516) (lf 16711999717) (lf 16711999717)) (lf 102265051504668)))) (node (node (node (node (lf 1335429) (lf 116557561364520) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 1008908581582143516) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 128658162794596) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 6493992586751244533782) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 1080969472745799744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 15704997928) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1035947774485250120) (lf 7449862223) (lf 7449862223)) (node (lf 16040845503) (lf 107763145932836) (lf 16040845503) (lf 16040845503))) (node (node (lf 5704491033) (lf 6346382606463792283672) (lf 5704491033) (lf 5704491033)) (node (lf 34638307581975) (lf 119859251085356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 2214846491) (lf 8265042148516679974936) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 8855355989767643299894) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095056) (lf 6493992579054663139336) (lf 123709958095056) (lf 123709958095056)) (lf 3506545))) (node (node (node (lf 4630585349) (lf 963864887317676076) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 981894680399118364) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 8486421113790339317824) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 8191246163922941165590) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 1117002667811340360) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1008916274136809512) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 8855392030659290234956) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 96768432144426) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 900803493189976088) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711606425) (lf 8855337969871575646252) (lf 16711606425) (lf 16711606425)) (node (lf 122610245066955) (lf 107762877497376) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 14966841503) (lf 1035947771264024600) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1080992565644099638) (lf 55531042054213) (lf 55531042054213)) (node (lf 23891583044) (lf 7674755336560062316552) (lf 23891583044) (lf 23891583044)) (lf 9060024331))) (node (node (node (lf 581639) (lf 128655075369014) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 8855446047466539712540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920104460) (lf 1117012567241195584) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994799) (lf 107762474844186) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 128657088217128) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 9150621000632472748108) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211543) (lf 114361960628286) (lf 3211543) (lf 3211543))) (node (node (lf 2214797321) (lf 837769596450029592) (lf 2214797321) (lf 2214797321)) (node (lf 35738356211759) (lf 8855464070661142249516) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 1949806) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 106113677893777) (lf 102265050693660) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 1035937877941076040) (lf 117111747289221) (lf 117111747289221)) (node (lf 196819494158374) (lf 7231817308207136849932) (lf 196819494158374) (lf 196819494158374)) (lf 963853892201398296))) (node (node (node (lf 900799099506311300) (lf 131953878687856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 128654403534888) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 8486421118188385828936) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177937) (lf 7305766425083811184672) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879587985) (lf 1035953267681312868) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1080989262411497512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 1080992567657365588) (lf 14295916739) (lf 14295916739)) (lf 3162407)) (node (node (lf 8043618172539944263818) (lf 1026922979823222808) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 7305586267904576503816) (lf 14967070927) (lf 14967070927)) (lf 3539301)) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 1035944475010842708) (lf 118210990497987) (lf 118210990497987)) (node (lf 16711999689) (lf 7453250294686092181516) (lf 16711999689) (lf 16711999689)) (lf 963856091224653852)))) (node (node (node (node (lf 1597575) (lf 125353386082344) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1116994972639232028) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 1080990366889279590) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458493610) (lf 91269531746326) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552868493) (lf 119860190306376) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 918839882200645672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730831) (lf 1053965471529566280) (lf 16040730831) (lf 16040730831)) (node (lf 15973728446) (lf 7305703377987562766374) (lf 15973728446) (lf 15973728446))) (node (node (lf 10182981046451145162756) (lf 7379400274593406222360) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819292339) (lf 1080966176693944364) (lf 12819292339) (lf 12819292339)) (node (lf 122609976631495) (lf 1053968771943546980) (lf 122609976631495) (lf 122609976631495)) (lf 3359031)) (node (node (lf 4228112407) (lf 8855337958876459368472) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 8855392018564662329398) (lf 13624729795) (lf 13624729795)) (node (lf 123709823778976) (lf 7305658325498614562824) (lf 123709823778976) (lf 123709823778976)) (lf 3408249))) (node (node (node (lf 565253) (lf 1080958477629521964) (lf 565253) (lf 565253)) (node (lf 1035927981531652230) (lf 9150485866255372320796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509461699) (lf 8265096213702441074752) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143398363182) (lf 130851950936086) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302667) (lf 1035940071326973963) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1117002666804314152) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 1026940575498928204) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244301) (lf 7305766433879904206896) (lf 3244301) (lf 3244301))) (node (node (lf 118208171532435) (lf 119856968302616) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711688345) (lf 1053954474534076460) (lf 16711688345) (lf 16711688345)) (node (lf 999920078253867210) (lf 130852622024736) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260743)) (node (node (lf 53328528777241) (lf 8412724187497681911832) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853827) (lf 119859653853248) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 130851011411976) (lf 15369789637) (lf 15369789637)) (lf 126452897726475))) (node (node (node (lf 1630343) (lf 105565599653952) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 1053968767111708700) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301387) (lf 8855446067257749012544) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 6493992592248802672672) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 1080981567373705302) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 128657222451240) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353737) (lf 1053959974776651860) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326231) (lf 122058944790596) (lf 3326231) (lf 3326231))) (node (node (lf 10805780617) (lf 7822239225953552613400) (lf 10805780617) (lf 10805780617)) (node (lf 106115691405487) (lf 1117021361992040492) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 123705863905425) (lf 1026906483658653724) (lf 123705863905425) (lf 123705863905425)) (node (lf 7822338331541218279556) (lf 954875283671515212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 84671790792716) (lf 16040911047) (lf 16040911047)) (lf 1035911486239457304))) (node (node (node (lf 106507) (lf 918839886160166976) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 119858981683240) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707800064226900869260) (lf 981901280421773384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 7674737335355692335136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 1117018060974129252) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 14430134419) (lf 8855464093750886432854) (lf 14430134419) (lf 14430134419)) (lf 3408169)) (node (node (lf 2214830107) (lf 7379562404179991855128) (lf 2214830107) (lf 2214830107)) (node (lf 1441187619047604256) (lf 8855301946572114755638) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 5903651732698609958920) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457383)) (node (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1008923976758198358) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081609) (lf 104463000387596) (lf 16712081609) (lf 16712081609)) (lf 1080949681536499740))))) (node (node (node (node (node (lf 286725) (lf 12483387432) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8855256896282189807644) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 131956026589296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136355549855944) (lf 114358605185036) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1269899) (lf 1026926277217255488) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 105565599039528) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 9150539933640156676168) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 6494001601647080685604) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1080990363735162982) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1053942379905990700) (lf 12282388643) (lf 12282388643)) (node (lf 22817710148) (lf 131957100593264) (lf 22817710148) (lf 22817710148)) (lf 3195179)) (node (node (lf 121506840682651) (lf 8412580072309605793816) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691323553) (lf 8855337975369133785142) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 6493974564656153624584) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309935))) (node (node (node (lf 1597587) (lf 136348502523944) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 8265006121918684200988) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 981894682815037504) (lf 13490495625) (lf 13490495625)) (node (lf 15906726093) (lf 104463671476246) (lf 15906726093) (lf 15906726093))) (node (node (lf 6346382602072256233604) (lf 1035937872303685643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 128655745876008) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8855473093253559795784) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163))) (node (node (lf 47830433718291) (lf 8486204919017992585240) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642841255) (lf 8265006130714777223212) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211594469526) (lf 1117024664687673456) (lf 118211594469526) (lf 118211594469526)) (lf 3309887)) (node (node (lf 12819112095) (lf 8486421091800106762264) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 93467615510536) (lf 15772475619) (lf 15772475619)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 900819990092513334) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1053958871506911260) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478226456714) (lf 9150539929242110165056) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090799) (lf 7305631313796454940698) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 963886877550231636) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1035940071326973992) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 9150593979034708475980) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260687) (lf 114361021104176) (lf 3260687) (lf 3260687))) (node (node (lf 7896026202252887867526) (lf 6715389545532692463640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 128657491591212) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1441840) (lf 15101305051) (lf 15101305051)) (lf 3342667)) (node (node (lf 88521357631641) (lf 8486529178191163850776) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747322053) (lf 1116998273187381312) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 6493929530858903093260) (lf 15906676901) (lf 15906676901)) (lf 819738704125280280))) (node (node (node (lf 79791760533807327459983364) (lf 117660227526742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 864785690750451752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1053968769527627840) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713584) (lf 7305658338692754096160) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 9731940489) (lf 136354072682616) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 131956025983016) (lf 132504104607919) (lf 132504104607919)) (node (lf 8265082710607389065360) (lf 1053965472334872660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3473693) (lf 122059347443786) (lf 3473693) (lf 3473693))) (node (node (lf 120407194837147) (lf 864793393237590040) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575583) (lf 119859251167286) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 7674476113383164837896) (lf 123710025195679) (lf 123710025195679)) (lf 3490145)) (node (node (lf 8265006124671624773784) (lf 837764099160244252) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630279) (lf 1035940076964331596) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7305631306099873546252) (lf 127008828350631) (lf 127008828350631)) (lf 774704906874748956)))) (node (node (node (node (lf 1106053) (lf 112159246352424) (lf 1106053) (lf 1106053)) (node (lf 10773096719422698307588) (lf 918836589034569756) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453701) (lf 128657894359136) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245291) (lf 7305631311597431685142) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 42334217805837) (lf 128655746457664) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 14631256104) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1053959973971345480) (lf 7449731147) (lf 7449731147)) (node (lf 3080313) (lf 7010555471708161441828) (lf 3080313) (lf 3080313))) (node (node (lf 945853788618670227) (lf 136355146457208) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466533) (lf 900822191598796844) (lf 1466533) (lf 1466533)) (node (lf 14295908548) (lf 8855464099248444571744) (lf 14295908548) (lf 14295908548)) (lf 3391789)) (node (node (lf 990879889489084556) (lf 7527172385566955733016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 8265060179407863906358) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 87970057289736) (lf 123710025212065) (lf 123710025212065)) (lf 3441009))) (node (node (node (lf 872488965) (lf 864785695515344940) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 8855301932278463594524) (lf 56628540137507) (lf 56628540137507)) (node (lf 1486230763019452426) (lf 7822338327135587500096) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16175177901) (lf 107762206408726) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 128656283361352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 954873077803057192) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 9150666034429723279432) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 774702701744554008) (lf 47832447049751) (lf 47832447049751)) (node (lf 2039991) (lf 981894681472860204) (lf 2039991) (lf 2039991)) (node (lf 122610379350219) (lf 111061009776666) (lf 122610379350219) (lf 122610379350219)) (lf 3440961)) (node (node (lf 14966579355) (lf 8855392002071987912728) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1053967669344895030) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 7674728314962298044424) (lf 15772442787) (lf 15772442787)) (lf 3383707))) (node (node (node (lf 73735) (lf 119858982346806) (lf 73735) (lf 73735)) (node (lf 1333091880732491784) (lf 8412724189696705167388) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388921869) (lf 1026940574693621824) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 90170288537626) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842271574581133446) (lf 1035944469373550603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055115281) (lf 119860995194920) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353743) (lf 9150611993433217990732) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227925) (lf 7674737351848366751806) (lf 3227925) (lf 3227925))) (node (node (lf 2214797335) (lf 8264916047727113371672) (lf 2214797335) (lf 2214797335)) (node (lf 102816283967642) (lf 9150593961442522431532) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305045) (lf 1622086) (lf 15101305045) (lf 15101305045)) (lf 3178833)) (node (node (lf 123708011454623) (lf 8855473066865280729112) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 119860190724168) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 82472767504396) (lf 61029808136231) (lf 61029808136231)) (lf 900803497418096664))) (node (node (node (lf 110511187435657) (lf 125356808953956) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913991695749628042) (lf 119858310512680) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 7822338331533634011208) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 93469226123296) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805715081) (lf 128657893941344) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607889) (lf 1080987063388209192) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609772716176) (lf 1053968770869805140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3277089)) (node (node (lf 120409073868947) (lf 963872585039921176) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 1080966177365033014) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099727) (lf 6124994647185017716744) (lf 122610245099727) (lf 122610245099727)) (lf 3391845)) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 119860996030548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023753) (lf 6494001588452941152268) (lf 15504023753) (lf 15504023753)) (lf 900805696441352220)))) (node (node (node (node (lf 1597573) (lf 117656804573224) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1026922980091658268) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477224663142154308) (lf 1080989267377651812) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 129207851638955) (lf 7305649325995941199894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95117487743109) (lf 1116998269764829248) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 131953878499368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 128657491820616) (lf 14027448523) (lf 14027448523)) (node (lf 1949918) (lf 7674737337554715590692) (lf 1949918) (lf 1949918))) (node (node (lf 5704458245) (lf 6715317487938654404632) (lf 5704458245) (lf 5704458245)) (node (lf 1396149973036613654) (lf 1008908582655885356) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 52232641372183) (lf 1080992568462671968) (lf 52232641372183) (lf 52232641372183)) (lf 3211569)) (node (node (lf 2214846487) (lf 8412616101106624823320) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 9150503894947532996662) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095008) (lf 90169080578056) (lf 123709958095008) (lf 123709958095008)) (lf 3539313))) (node (node (node (lf 106501) (lf 1026915282100977708) (lf 106501) (lf 106501)) (node (lf 819750800901554310) (lf 8265042150715703230492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 1053954475876253760) (lf 129206375243971) (lf 129206375243971)) (node (lf 8855504637150434525356) (lf 7674755344256643710998) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302673) (lf 963882479503720524) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1026930672914726952) (lf 11879702695) (lf 11879702695)) (node (lf 44535388905489) (lf 9150539935839179931724) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293449) (lf 7674737340853250474026) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 918817891967893528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581209) (lf 981896880496148524) (lf 1581209) (lf 1581209)) (node (lf 122610245066907) (lf 108862389141536) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 1318945) (lf 128657491427352) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1117021362663129142) (lf 55531042086981) (lf 55531042086981)) (node (lf 23891583012) (lf 111059801817096) (lf 23891583012) (lf 23891583012)) (lf 100064618266635))) (node (node (node (lf 1122439) (lf 128655075401782) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 9150593952646429409308) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495237412451287052) (lf 8412724209487914467392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 7674737332057157451802) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473613) (lf 1008923973335646294) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446953) (lf 1080980466318344232) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 1117021364139524172) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227927) (lf 108864805060676) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527685128) (lf 7084369463003828371480) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356211743) (lf 8855473077860397006892) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832803997) (lf 5682227753418909384712) (lf 14832803997) (lf 14832803997)) (lf 3359063)) (node (node (lf 123705863938193) (lf 864776894657396764) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 128656283746376) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 7305604284502109274124) (lf 16040911075) (lf 16040911075)) (lf 119856969080856))) (node (node (node (lf 900803497552822404) (lf 136351925198968) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 24741897609229) (lf 1116987273641295912) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1053954476413124680) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177905) (lf 104464342564896) (lf 16175177905) (lf 16175177905))) (node (node (lf 14027071633) (lf 1035953265466703883) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 131957099724840) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 9150666041026793046100) (lf 14295916691) (lf 14295916691)) (lf 3211559)) (node (node (lf 8043618171440365453450) (lf 1035930179077980184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 8265006136212335362102) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 7453160220494521352200) (lf 14967070879) (lf 14967070879)) (lf 3359079)) (node (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 128657089052756) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712081637) (lf 93467883945996) (lf 16712081637) (lf 16712081637)) (lf 1026906486007955484)))) (node (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 7379562406379015110684) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 131957100331120) (lf 13490512069) (lf 13490512069)) (node (lf 1062978719843958954) (lf 6494019608349008805910) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293049477) (lf 119860189790219) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 954868679756480552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 1053967670552854600) (lf 13893198023) (lf 13893198023)) (node (lf 15973728446) (lf 7674638259462424887334) (lf 15973728446) (lf 15973728446))) (node (node (lf 1243039678253383684) (lf 7526974227183351070744) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 12282388631) (lf 1116994973712973868) (lf 12282388631) (lf 12282388631)) (node (lf 122609976631447) (lf 8855473108646722584676) (lf 122609976631447) (lf 122609976631447)) (lf 3408183)) (node (node (lf 6375596055) (lf 9150485864056349065240) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 8412679167994082541622) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 7453232278088559411208) (lf 15504023779) (lf 15504023779)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 1116987274648551468) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8412634117704157593628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 8412670166292385923136) (lf 129207314800843) (lf 129207314800843)) (node (lf 1648378493358686254) (lf 6125039693076896153626) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433739) (lf 1035940073810214988) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 954875276826345512) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192721) (lf 128657491853388) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293453) (lf 107763951239216) (lf 3293453) (lf 3293453))) (node (node (lf 118209782145171) (lf 1008889885857480728) (lf 118209782145171) (lf 118209782145171)) (node (lf 136352328237208) (lf 8265096202707324796972) (lf 136352328237208) (lf 136352328237208)) (node (lf 999920078253867162) (lf 107763280150566) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408201)) (node (node (lf 53330676293661) (lf 8486511163792654336024) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 1008911882130292800) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789605) (lf 5682272791614206427148) (lf 15369789605) (lf 15369789605)) (lf 702645113813434392))) (node (node (node (lf 1122313) (lf 109963646132296) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 8855473069064303984668) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 8486529200181396406336) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855513644349823500462) (lf 7305649331493499338784) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957257) (lf 1117010364392734806) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 1080981565829988392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085524113) (lf 1008926177526284372) (lf 123709085524113) (lf 123709085524113)) (node (lf 3522841) (lf 130855037943876) (lf 3522841) (lf 3522841))) (node (node (lf 87971199107208) (lf 8264961083723387158552) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115691405471) (lf 864793395250855990) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001999) (lf 6272523563778688778248) (lf 53332690001999) (lf 53332690001999)) (lf 3342687)) (node (node (lf 123708011454617) (lf 128653329760284) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412634141899923931268) (lf 963882482926272588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 6125039685380314759180) (lf 16040911015) (lf 16040911015)) (lf 128653062103064))) (node (node (node (lf 221195) (lf 954868683179196480) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 1008906378532012072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132620) (lf 8265096218100487585864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 108862389141536) (lf 1859795) (lf 1859795))) (node (node (lf 188435) (lf 128658296594534) (lf 188435) (lf 188435)) (node (lf 1532083) (lf 7379517379178834346028) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 1035951074228093024) (lf 14698569923) (lf 14698569923)) (lf 3424553)) (node (node (lf 1946378253) (lf 7527136356769936703512) (lf 1946378253) (lf 1946378253)) (node (lf 1441187619047604256) (lf 7527172402059630149686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 84671522357256) (lf 1843297) (lf 1843297)) (lf 3539303)) (node (node (lf 11476983971) (lf 7084369465202851627036) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 123159933567072) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664420122824) (lf 7305793435686459179020) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 1116978478555529244))))) (node (node (node (node (node (lf 155659) (lf 105562176487464) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 136354073100408) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136355549839560) (lf 122055186694156) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 109963645616168) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 981902379933417544) (lf 6376005711) (lf 6376005711)) (node (lf 3080313) (lf 91270471270436) (lf 3080313) (lf 3080313))) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 8855256905078282829868) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 136355147104376) (lf 121510330785989) (lf 121510330785989)) (lf 3244331)) (node (node (lf 121506840682637) (lf 8486367048604578218008) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953460897) (lf 9150485880549023481910) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457250336) (lf 7305631303900850290696) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342703))) (node (node (node (lf 1597603) (lf 819749699241558060) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 8412580074508629049372) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399305) (lf 8486403099391829803072) (lf 14027399305) (lf 14027399305)) (node (lf 15906726061) (lf 7305793441184017317910) (lf 15906726061) (lf 15906726061))) (node (node (lf 7526974222789667537028) (lf 128656282812423) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1080969471201902632) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 7674737338654227218470) (lf 3482023) (lf 3482023))) (node (node (lf 30238650343447) (lf 1053928084912439320) (lf 30238650343447) (lf 30238650343447)) (node (lf 855784546461073558) (lf 8412580083304722071596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060220711062) (lf 1114120) (lf 122060220711062) (lf 122060220711062)) (lf 3350935)) (node (node (lf 14966595743) (lf 8855355973274968883224) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1053965470321606710) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 96766150443016) (lf 15504007363) (lf 15504007363)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 918834388602028086) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732508196) (lf 8855392004271011168284) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8634058124478159274122) (lf 8412679173491640680512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 7674566195271317061658) (lf 16175194343) (lf 16175194343))) (node (node (lf 1433759) (lf 1008922874092453972) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 128656551280680) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 8486529206778466173004) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293455) (lf 122057602613296) (lf 3293455) (lf 3293455))) (node (node (lf 7896026205551489900678) (lf 837764098891808792) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466155454634) (lf 8486511174787770613804) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853205) (lf 1556542) (lf 14832853205) (lf 14832853205)) (lf 3391821)) (node (node (lf 106113677910173) (lf 1053967667331629080) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840344261) (lf 918844287629230152) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7231799293808627335180) (lf 15369543845) (lf 15369543845)) (lf 102264783036440))) (node (node (node (lf 79791760605864921497911300) (lf 123157785665632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 900814488306286632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849485) (lf 8855473088855513284672) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317723467824) (lf 7674593220167616217120) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10805715085) (lf 1026943869403299936) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 136354072559656) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855378520966094717072) (lf 8855446078252865290324) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3178785) (lf 122059750096976) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 900822190256619544) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 1008908583326974006) (lf 12819325111) (lf 12819325111)) (node (lf 15101321431) (lf 76974940848136) (lf 15101321431) (lf 15101321431)) (lf 3514795)) (node (node (lf 8265006124671624773776) (lf 7084324429206577840156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47833655337027) (lf 128656552181836) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071983720075411622) (lf 7674566187574735667212) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 819740903148535836)))) (node (node (node (node (lf 1138821) (lf 112155286634507) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 954865386053599260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1080987068354396256) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 87970996813846) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 128655745875979) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 123157785346088) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 1008926176720977992) (lf 6375989319) (lf 6375989319)) (node (lf 1941725) (lf 96768029491236) (lf 1941725) (lf 1941725))) (node (node (lf 5704458259) (lf 1117024658043895920) (lf 5704458259) (lf 5704458259)) (node (lf 1458340) (lf 918836590108311596) (lf 1458340) (lf 1458340)) (node (lf 120960574963908) (lf 1053968771675111520) (lf 120960574963908) (lf 120960574963908)) (lf 3440941)) (node (node (lf 120956816408716) (lf 7822320290746845429784) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033730115) (lf 8412634131997808754742) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 8781370829800298774536) (lf 123710025113761) (lf 123710025113761)) (lf 3457393))) (node (node (node (lf 73733) (lf 900814492534374444) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 9150449837458353291292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 7674737329858134196246) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 1080973870792310856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 963880277192015912) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 8486457149184428113996) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211529) (lf 122056931524646) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 102264782258200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953510041) (lf 8486403088396713525292) (lf 12953510041) (lf 12953510041)) (node (lf 122610379350171) (lf 91270202834976) (lf 122610379350171) (lf 122610379350171)) (lf 3473729)) (node (node (lf 12819095703) (lf 1008926173499752472) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8855464076158700388406) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 107761266884616) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 83571943604235))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1035947773948379200) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 7231871359099246788634) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187857) (lf 128657088667732) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1008922871206674472) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 1053968770332934220) (lf 123709085556937) (lf 123709085556937)) (node (lf 3277077) (lf 108864402407486) (lf 3277077) (lf 3277077))) (node (node (lf 1677910025) (lf 8486276976612030644248) (lf 1677910025) (lf 1677910025)) (node (lf 855786745484361882) (lf 8486529189186280128556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1654858) (lf 15101305037) (lf 15101305037)) (lf 3391829)) (node (node (lf 88521223381137) (lf 1117021360649863192) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571875973) (lf 1008916280176803912) (lf 125907571875973) (lf 125907571875973)) (node (lf 196819964190790) (lf 6125012663782550487052) (lf 196819964190790) (lf 196819964190790)) (lf 918817895927611416))) (node (node (node (lf 684626317392527492) (lf 126456320278539) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 1008900880973791272) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 7896125307828606435400) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194289) (lf 7305703374689027883040) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456905) (lf 1080987064931844192) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 1117015860944044072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 8855473099850629562452) (lf 14430150867) (lf 14430150867)) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 119859250921496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292319) (lf 7379562420672666271798) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 6272568599774962565128) (lf 14967070935) (lf 14967070935)) (lf 3424613)) (node (node (lf 2617548835) (lf 981879287236100124) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1008922877246570580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081639) (lf 7231871351402665394188) (lf 16712081639) (lf 16712081639)) (lf 918820094950866972)))) (node (node (node (node (lf 1204359) (lf 14630838312) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 128655343976476) (lf 15369281699) (lf 15369281699)) (node (lf 1477224663142154248) (lf 1117018064396681316) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1071986469458690250) (lf 90170020102166) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95118293082253) (lf 954873081225707592) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 136351925076008) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448519) (lf 1080983770759037000) (lf 14027448519) (lf 14027448519)) (node (lf 1949886) (lf 108862657576996) (lf 1949886) (lf 1949886))) (node (node (lf 5704491013) (lf 837755302798655512) (lf 5704491013) (lf 5704491013)) (node (lf 170428463505446) (lf 1026922981165400108) (lf 170428463505446) (lf 170428463505446)) (node (lf 188022797295686) (lf 1117021365481701472) (lf 188022797295686) (lf 188022797295686)) (lf 3244337)) (node (node (lf 6375612447) (lf 8486403077401597247512) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 6494001586253917896712) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1035922479140667403) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 8412616103305648078876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 8855355995265201438784) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 111060741341206) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1008918475777507404) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 128656282812456) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 8412679180088710447180) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 108863060230186) (lf 3178765) (lf 3178765))) (node (node (lf 118207768879251) (lf 954846689523728408) (lf 118207768879251) (lf 118207768879251)) (node (lf 2040001) (lf 8412634126500250615852) (lf 2040001) (lf 2040001)) (node (lf 122610245001371) (lf 114359947362336) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 53330676293663) (lf 1080983767537811480) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021381) (lf 900825491073204288) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848296484) (lf 114358336749576) (lf 195719848296484) (lf 195719848296484)) (lf 109960223064075))) (node (node (node (lf 1237127) (lf 1080963975187660854) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 1053967667600064540) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920055308) (lf 8486511185782886891584) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943791) (lf 108861986488346) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 1026938371845161046) (lf 5435957261) (lf 5435957261)) (node (lf 62125695639569) (lf 119861129429032) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085556881) (lf 9150666036628746534988) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277079) (lf 111063828348996) (lf 3277079) (lf 3277079))) (node (node (lf 10805780631) (lf 7379517368183718068248) (lf 10805780631) (lf 10805780631)) (node (lf 11732417495893667069982) (lf 9150620983040286703660) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832738461) (lf 5903588682303826657288) (lf 14832738461) (lf 14832738461)) (lf 3424599)) (node (node (lf 123708011454621) (lf 918820090991149084) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 1080973874214862920) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 7453178237092054122508) (lf 15504007367) (lf 15504007367)) (lf 1008889888475185176))) (node (node (node (lf 900803498022609030) (lf 136351925231736) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055082509) (lf 900819985864507432) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 8855355999663247949896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 7305793446681575456800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 128658162409572) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880016) (lf 136355146301480) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (lf 3309863)) (node (node (lf 8043618172539877081226) (lf 128655343943704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 8412580088802280210486) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967038159) (lf 82472499068936) (lf 14967038159) (lf 14967038159)) (lf 3408231)) (node (node (lf 11476967587) (lf 1053936881274028060) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 1080980471284629588) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175112393) (lf 7305703363693911605260) (lf 16175112393) (lf 16175112393)) (lf 1035913683047514123)))) (node (node (node (node (lf 1335435) (lf 126450682626059) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 7527136358968959959068) (lf 15369281669) (lf 15369281669)) (node (lf 14027399367) (lf 136355146842232) (lf 14027399367) (lf 14027399367)) (node (lf 1071985919098699946) (lf 93468555034646) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479093893) (lf 119860190339144) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 119859652853800) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 8855464086054305038408) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 96768163708966) (lf 3162371) (lf 3162371))) (node (node (lf 1243039678521868292) (lf 7822122132363240767512) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 12819292327) (lf 7527136367765052981292) (lf 12819292327) (lf 12819292327)) (node (lf 122609976533143) (lf 1080992568731107428) (lf 122609976533143) (lf 122609976533143)) (lf 3424567)) (node (node (lf 6375858207) (lf 7822338305145354944536) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1053959972763385910) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 7674593206973476683784) (lf 15772459235) (lf 15772459235)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 102266796302390) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1053954473460334620) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 8486457142587358347328) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 6493974574551758274586) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 128656551796812) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 119860458258472) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 1080983771027472460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162383) (lf 7674737344151785357360) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 1035911484024356888) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911276715) (lf 1053958872580653100) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 114360350015526) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457353)) (node (node (lf 53330676293657) (lf 1053965468308340760) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 1026926280639807552) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497681061) (lf 5903633720499123699724) (lf 130307497681061) (lf 130307497681061)) (lf 702645114081869848))) (node (node (node (lf 40133852274697) (lf 109963646165064) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361715875) (lf 9150620974244193681436) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082829) (lf 1053967670015983680) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 90170691190816) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 125358956404836) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 123159932829736) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178546321) (lf 128657491918932) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162395) (lf 114362497499206) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 8412535036313332006936) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 900822192269885494) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393488019486) (lf 6493884492663606050824) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408225)) (node (node (lf 123708011454609) (lf 1080949679992406044) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 119860459159628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 6493974566855176880140) (lf 15503777959) (lf 15503777959)) (lf 1080947482513244184))) (node (node (node (lf 352267) (lf 963875882433953856) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 1026920777309929512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854107422429315212) (lf 8486457146985404858440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 114359947362336) (lf 1859763) (lf 1859763))) (node (node (lf 221203) (lf 128658296324107) (lf 221203) (lf 221203)) (node (lf 1466531) (lf 7527091331768779194412) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 128657894621280) (lf 14698569875) (lf 14698569875)) (lf 3457321)) (node (node (lf 2214830093) (lf 7822284261949826400280) (lf 2214830093) (lf 2214830093)) (node (lf 175926222913568) (lf 981894682143948854) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 6051252706886319079432) (lf 53332689952801) (lf 53332689952801)) (lf 3162479)) (node (node (lf 12013854883) (lf 7527091322972686172188) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 125358956822628) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549855972) (lf 107761535320076) (lf 136355549855972) (lf 136355549855972)) (lf 94567060045864))))))
set_option maxRecDepth 524288 in
private def p32357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c06d8153048600bc0bd8fbaa027039401e806e9f9b01647e64f5d810e3d727aac0871ea93d5e0438f568883022422040ad810602b2054c083015108d602c823488870224221423d80b208f211cc059047108de02c82368477016411d426d810e09b2132c08704c9099e043826684d3021c1344f03810e3c0a135c08704d5100e02d84028283015c0a0414780ae051a0a4c057029101c602a807080ef015403b40a78106029a052c083014902ae04180aa828b015c0a2414380ae050a039c05500e53bde0428ef682e302140b8416f810a05ba0bac08502e9101602d8404880f016c203440180b6100279cc39b1e713c7e01f8f1e9e5303c47944ef180b23bc2808c2c51f7d403e37581c0a01b18bc348500b80ae068c0ab81409f773eec0314fdf8b5600a27d8c0db1fbe3ec2804c0db1f61401e2388f14a00b1a4431782209e63163c79850038b8e0f72204c05b0811400631382989fff190434d4ffd81ea139a392c75b0e491d1639387449e2f00fc78b46df8f4e1b7a7fdc0fd029a04ba7fcc02507c13fde0fa82209feb0fec2924f05810e3c127f9c055007e01ca362c4a30bcd02be36280ae9e5b00fc7964ff181ee3fbe24c80cc9e333c6404946cf8f061b3a7f6c0eb03211d0e3ca87350e660dfa39bc7370f521d0a222c08908893fae17580cc8e3302bc38c8130888f02242234005862600127f4c0b905ed3f9e01680928e9b1ac438344c18e9a13027cbcf97015d1b2636480ae9f5f01340a881309f470f042e446bf8d7e02ba7cacf9504611c4e38982de8e2f19e417b46f7809a0904018806280131ac438b4005809a3ebc3ad86f7045e00240028fa29f5f013435a86d91f5d3f9633c82f29fc709bc1774fa7801602bc7d386a08e131d6c3844fb58cde3c6a78ccfb5015d1b0636080ae897f02bc25f8f190d7d3f86017804d01b205ec0328fdf8d9604627eecfd106fd3eee7dd81c09f3f07d47cf4fdb809a034404780651fb31ac435d4f8d80b23e32128c07f04a13f5e12386ff0f413f56165837e9fa71c243ad86bc8deb020c074828d0de93f463ce872c9f9f08241874fcd856a08d237fc7910dfd1aa635487529f1b0ad47c64fcb89da160a7e4c41f09cd3f1e16a83768f3b1e7c3ce46c78d8e02ba3a7c7ab0e9d3f160eb83889f87008c0088fc184420c3a365c6cb0f521aba7dfc49b01993ef602b81af06420502381c7a70e053eee37586b18f2e1ac27d8c05104863ec238ac15103811c16382871505b53ec601780628d731ea435c46f580860292129c07f00a207cc7d882530dea3ee63d487049f6f02bc0488fb58d7e1e9c35b4fb381aa09dc16d46c38d8602ba39cc7970e713ec60f982309f5f018c001812e9e5300fc79442dd85ba02ba7d6c6b90e2b1ea438a46d78dae02ba36ac7970da91c6636a87970d851b5e36286d7025d0b7636382dd0d4b1a9438c46d18f4e1b427d5c04f006203640a880631f2302bc7c886ac9f3f0b0402c831f04691b863c186e08de73e7c3794fa98f4e1bca037c05500dd3e9e3d486c08dcf037c3734f979f2e1b1a373c1c1015e3e443734173810a05ca7d2c0b505dd3e8e09780631f431b447cfc7a70d593e760e08f9b82321ba47ccc7a90d953e4e0438f929e6f022479b4f97845e1a9437b4f958dee02bc35286c69f270af41344177810a040c0bb4f918f4e1afa7c7c05905823e360fa823480eb015403a478f80b20b040fa82368d4f1a9c3c74f8b810a05da7c4c6470d2d1c861e285530a111aae355872083ff07fc10086829eb7155c7ad4f87825608a470d46a98d521e8a7c2c1bb0b053e0e04c84809f030b241bb4f7f81ea079a7becf3b00513dee16a8b529ef307dc02182209eef13bc28547298e521c6e3d6871a9eeb13bc7b9c5550a153dc62a486909edf04ac18c4f6d84520c5a7b5c4d90cf51d463cf87509ed303cc17747558f5a1d527b3c34906960c241334f659ec21a0a7b1c2ed05ca03327b0c023004a16ba7afc557013207540c64f5d840a0afc1334f5b83a602640c64f59825614627abc2bd04c93d5615d82669ea7154c31783d108ed3d463128549086e11da7a7c6870b0213b63ce879f0ec1138e27180b909d93d36008802507b507e60fc81f706993d2e1a4834d1e93021c0fb82bd04cd3d1e1af83489e2f0154077806e8e470e6c78b47138de61e9c3894359854a0b741ac87130f4e1c8a7a2c0b90192078a7a1c5251e5d1cee39d86d78f061b5a7a0c4031e7f175c3414f3d817e03140144f3b83f207ec3414f3980b612742004f37893e111a79ac54f08f93cce33e85229e631264797c1a70af53cb6076805502b601ba795c54f090107ae05980c103cd07960f580b503c93ca602a842700e53c9e31986909e4b12642754f2385ee3c8606381e69e3f015407780729e3b015421280729e3703cc1c382f69e331e9c3a64f17811212742204f158b221a42789c58b0d213c460d381e30b1a1a42786c089072a3c32787c49700b6106c1c984029e1b116424a84409e17087c10b80289e1318cc783c5570d213c1615f82689e0707f413246898d1216d4780c79b0edb1eac3b64eff8c663bf62a786909df7042c0c54ef9899213740664ef7821605c277ac4f309ea00a2779c2d10ccd3bc60fe82bb04793bae2588eea84f30b4413c4eef8452091a776c4b309723312775c3eb0829) (ReplayFast.packedGroup 6 0x104c716510b834a0dc478c80b703d105860cc810102c1442615b8370a20f021c15e80cca20b0b0411a51038a96063a880c109068215bc7c550ff88e2435a87ec5670a4543ee0848f8aa1f31a843574719809e1c623a6c74d04a143de0f98250a1eb011c01450f38b4e1a0a878c1a902060522877c4a3080d0f8e24e83e2a1db06ac1a182bd06e143ae1a18f5685f30a4407480a885e30be405b82f0a1d3155c0518190a1cf1d743b550e58eda16d2871c5510b2943860a98da8a1bf153434850dd8a9a142286dc4f70a794366310869087c70e6c20143d987b200541f150d781d602a286ac04508ca0e541ed50d38cfe1722868c54709e2142a867c76d0b654336278850ea197086c18750c982d6063a863c3d10a1d43161e590c389de1432860c3cb0a2142fe26d859aa17b0f442e450bb84ba0d3285cc59f0c2d42de2a484370a7542d62a590b0a1671d7c2c050b182d614f2276c4ed0d0d42be3a990ad8f461a1a84fc3a70b653fae2d185a1005137ce28283a7032212040da84ab0b1134b6278853a920718dc34a48f58a8a1a42475c54f200d23861718fea90df06d42ca474b8c9a192c06681c909c2165a13ec64d019901e603c827d11d61d2c43748cd9fa20de20e4c1d503920332437d09f0d21182e162865c80f309f4475874b11c2158c305853f0d321a54162886f03560b1413e88eb0f7601e4040807b00fe195406686910c1a37cc075909d0b2d182e13e88eb0ac6182a45dc6230d21229632e8889858a1a62437c65d0fef126c2c9460b8d321a5416284a10cba182c348474b8a8a23823a4c2e907111b9612e861888ab086c229c2fd061d09f613e869108a642b43fb445390de222485186e50e922384040807b0a8e152446688bb0e96114c22a890309620ed445285f711e921be03e808110de0d7c34c88e10a5e14b469650ad8a962382855c25d21530bf41a350a785d219ea13ec27d213e240a47fc35f0d2e0d1c1878837857e207e0fb826684fb09f43a5881f11751d2e040807b214d09f613e88f50c4623fa13ec74b0e2201ec03f88ff0c4e09f441b481f8c4a23fa13ec27d0416207a853c4b708a5429616481b50711428e03e807b030306f40c050a18f3a1a1a84fc62111fd427604180e701991ba62a4854083830704374808ea13701140535099888a111c1ca8f2a9fdf069c07a8feea12f00d402780d3212e1dfc36886b6a12f05fc04750958b4a185a849c55103214246760908f881e3af2846c2b707021c5a845c03d014d19c615c867109361972844c0850ad2158c066801702e115b62b684f70a75421e0d4810302dd4216319847ea10714d477b508182120bf40b7507f81de3c760208f1ca0fb066c189812ea0f7171c1f085470a1541e627b85450ac214ea01cc0d70072114404950318c4640c283bc16f02e6042c29d470584e207c4382507585e6032c27350738b5a3f7a838c5af0d0541be2aa8690a0db404c0c4506b8ace164a18ec31d20d30e7c1ce8682a0cf11bc0c380a6a0cb0e641ed5063830e1a42830c4970805417e3258694a0bb0adc079838505dd1bce02d80cc845f07bc37b86f3045d1c5e07b8716a0b7128c2045059883a100a82bc58f03d141562b38698a0a700b4209845100ca3f64048505183620502827c6250c3941363948376a097189478350498caa1a52823c621208b190430d504388de1a4233bc6770d2141060d98370a07f154c348503d8c561a4281dc62d05353fc615b81b31fe140e63158f06a06f169430e472189de1c8281ac643019940460d7805720211ba635c86e8a0670e641ef50318b3e18727d7c0df02fe00d47d7502f8cbe1802816c5530a153ebe1398fae841b083435d502b892e1002814c49709c91ea607387a8a04f19cc348502585261a42811c02707b9408679d822089831afc2604f9b9f36070a80fc2fd069938de0a78e36a03b12941c98402a03700fc037501986e20b1434a4f2386423c8a382c2a10e0a094280bc393083a0f7a803c6250d213fee3178f069fcf171c1ef46df8202064c35b86df02c13f8604786bb0d9a04627edc0eb08da02a27d7c08f1fa609427d5c0f503c53e562a781e687330e641cb86829e83010c149847501513c8e7de8147020a0d3478cc371058a1eb62b38694841b1bc410647ab81ea13923d4c4eb200e139a3d3c07b1e311e7e0288f948f2f016c7a04791832a3eaa3c3c0ff1fc11e1603d8fda8f0703cc791477f832a3fea3bdc1951f5d1de603d8fe684a70aa41294067809a019a031c04d00c50196026806482c301f40b0422f80a208ba049c07b01250fbe02983ee811f01ec04743ed80a60fb2118c051046104d602781348263013c0984133809e04ca097c04f025d10ae040842a812301ec048442d810210b23b7c79f0ef11d5e3cf87568e3f1e7c38f46fd8f3e1bf23b3c79f0edd1d1e3d587468e1b1eac38646e38f561b8a005c79700151bc63cb86f08d9b1e5c36646bf8f4e1afa34fc7a70d3d1cd63d3877e8e671cd439947118e6a1c42380c7350e011b7639a86dc8ecb1d9c3b247598ece1d623a9c7670ea51d063b387408eeb1e443bd47498f221d2239fc7910e7d1d763d687748e4f1c9c3c3475b8e4e1d72377c75b0f091bb63c186ec8d431ea435046a38f521bba005c6a300151a86350800a8d3f1a7c0054fbb81b201347dd5015809a)) (q (ReplayFast.packedGroup 6 0x36840258dbb23ba0abc36351e18a8e1a426aacd551aae05f46bd4d5582fe05ec6aa51d78036003431585c307b9473e315862108853a0e741884ea38343e403251bf8c5618944844e838972215a465c8cb10213a0609381231f4d39d6318869090030cdc8f38339239e030c06080b300ae07a419691bf0f82200440491d3238a17ec7078e8105ee208c1898e710cc239d43498e82a37f0cb40608339016607a48e091e700ae47843e691bf23ad478606180b300ae17ec2f982f723c2474c1218e2302a239c28f0c0b301860bdc02c87cb0fb647943ef51c1a3ce0ce406180c10166016402a8da1066e07a46c691bf0bf617cc17b8da7065a1f6c8e091e12389479e19c91cf066e0cb406080b303d2016402b805523d235dc6d08d8d029a479a8f4c05b00b210448f48ea923cf479c2f787da9dc3016c02a8db908223b828f4c05b00ae104471881511cf9479e3eb84b90fbd479616a8e9ea3c70b541bf51e192020b5444351cf8672473a8efc23f0482369a8eec05b00aa36ec2e68db0a3b7002416d4ee980b6015c71c8edf0626173476986931dd1473e19b91db00b20cb48ee91cf1d5a1f5c3e580c1016607a402c8e69037a1ef43e080c501861c5c74f82cb05aa1f0c3ef85fb21d213928e7c7c1018602cc3ed82430bde0bdc8e78ec4a3bb016402a8db71b42473c3ed51db81820cdc8ecc0b303d2015c02a91d91aee05346c651d9818202cc0f4815300ae475e0a78e0ea3ab0d4419351d380b2015c02a8da11c36054473451d180b6015c27785249197232c114884aa39f031405985ef0be613aa8e6c84f11d208a440c47db8f821f6c3e251cb8aa6401a8e4c0551b713b1e1218ec6a38f031405984eb0c5613928e0d1c10452471640c81bf100d470e2a5816b0315470642781bf108546fe45087cd037e21e23edc2290fb546f62348690a3771a442aa855707b546e614082eea36f0d7c1c451b58a961a428d9c05900ae0d9c1818326a3631f6c3e683eb0fa546be3e08815025620028d6c2430f8142ce8be90b2a2c703140599162a35719f43408206a35309b48d3c303069146962a58190a34707bc157823080e300f40728070a343005400d8021004e3bd4286519f894a100a8cec5a50c3d3ee61ca84408f3f14d47c5470b83fe08d237cc0e703060292360c4f90c730e8c341456d8a9210bc2b642d781ca01ca169c0530b9a0b3604081f3059a1e7c11882530df20b4c3938638859b0b34128870b1f721c9c36082d70c710b3616782cd0d8d2336466868ca337025c849519983be135c2cb519781ea16528cac0eb2125464e250860f0746110a8c8c1c92309077602b805503ba05728c7d0cf0f3546363348696a317191c34a518989de1a0a8c3c4f307b946162a88596a3070d8434c5181876216ca8bfc1a5220d45f61d990cea2f71a3c0c55179886e11fa8bbc301061d45d631980a3053145ce1de83cf00513fe60088ff8a2e3082c165827ea2df011405650378112021c81b516d8ee61c04123516b8ece1e328b4c3a70a19459e6e88870a2cb156c2c24e2b841616e26e5c65d0d29371e7158dcb0896371a715c44d089e38aa8b1c66d09d5451e267859aa08b18dc34d4dd18c4241126dfc3b50b6536f6314869090ef0ed4282486d8b4a193c30f48418c6e20ae1a88696900b020c0438631228d1fae436882b10b60cdc43b884122c61fac05e8083010e007c11a88050d0e1e8437f91670412459414c82c907020e1c1238dd11b7a0c4c0bd817d1b7d4536041808705d245328b3c083010e0a6c8b2c62710e1458e0418087010a06240c7838722c31a3c14c486d866e21b443b515f810602142aa818ea2af020c0429156a207020c042910290db2014044808710e240c4436915d84161a228acc54522b11bbe2a68f768d8f18ec37786c69b7b020c0428dbd1ba1456e340830ea2b3022404285630a7d455e2a881d7031945562c1855b0d31454627885409c13020c042818e9b7b45441898e0902fe36f28a9c5d50d05454604180851c7a05fc6e7514f8c4e1a428a6c62d0531452e10585b4a2930a6405e80b105ed451e10d829aa217442c34351378112021489b50458112021c82251458cfe0c3a8a1c3771bc342843964dd1810602146f08dd09c830d4434c4de182f605f46f04dd19ba239028a0c5670b2944fe275847ca27b022404284f70a8144e601680651fb21de242dc01d10b61fac0418085201606226ecc17f02f63762434c6410cf5216e00e80bb0282055c0a480bd066a0dc442d9139037a21a26e8c17f1ba144e60419139227705f46f45139810a392289bc4f70ade150a434d05510d144d615d81fd046d2b4602280a8955b2b4455e83b1155944ce2518796a263080c1028682a25f07d411b512d8e6e10b2895c0f709d141661c99058a25303cc1c382eea24f035406f8d56a24b06ac1a1816ea24703cc0d280cca24303cc0d380cca23f1294203511d85660a0488dc1f704c94466076901aa22f16e47808686a227015c88950b189ee42c288ac0472065444688380cd010a0d32885c66520231a9c3d0449ba2160bf4808910b034a07a40f08551069a02140b3900b09351bce30f86250881126e1b485670d2a164c293849b0de540460d281e903c2154404385670d2a164c80891112227016c2935111834a07a488385670a4e443e2528694a21b) (ReplayFast.packedGroup 6 0x12b61c383ab85521a421d4c19b1fcd0aa606080b30aae3e52002cf9700b601641d58e650eb239bc00283a905220aa41468e5d048202cc00680a700b6102c0628691101a15442728819096239ea154c3a90522016c348846f08e60aa21d4c0c30166003405280a90aae1a441abc67505e5001602d84ad005e3794068800506ae1aec047826f00b6015c70680591cca030c05982ef066a0ca41c087c5062639ca1abc00500b6379406880571c1a03f402c8e65095a00bc20586b10d9a1b5437b811b20fa39742818e730f224234154ce77082639ea002c05b1bca034402b8e0d01fa016473284ad005e030c05981790ef60ea4739819b055a0c4c83e80050db209043928e5d06ae0dcc177826f05020aa473543a9802e030c059805b070244947358fe30553016402d8e6503e60aa4068807b0816012c00d800d04a21c1c38486b100161af437b87791cba11241d490031ced1d667cb83ab00b601647328243095a015402b815d0f811be6281811a87570eac0038f970df2054c06c802f0e9a03f40ca8f9a800f15f4003474d80b6015c71843ab8756016c76f47038aaa0f6a37cc3ab1f2e054c06c80b300b6016402b800d02f205fc0bd86f91d4e38bc7008e55032a029413787030dea0a0c74a8eb50dee07bc154874c8e07005c02b805b1c5e01647538ebf0eb2402412180050d5a3b34381912521ee3ad237cc1791f2e104c37c817f00b61ec47014df78a9211f23d8c0b3001a029c05286330182005c7b881708eb3016c00b82a3055a0aa475d91251d611be60bd817900b602cc006877b1ca2029c23986df88ea1a422bfd00905463e4228bc5170eb242b21d5c3ab032a015c02d81971c66064c7058f9702a60154205857f1e26162c90d815d242206443de457f8816031405984e5238e13ac37c902687573e5c017840b018a0304059805b002e15fc27284eb089247b482190270aa6155c2a4846902e21dec3d887f10dbe0eac6fe86bb243219e46fb82430fc537f60a980d9005e016c02b804b0d62018c8048dfd0cf238826fec6d501fa1dfc112800a8dbf016c02b8dfd1c4e394436f9218a0870314059840b238e410c272457f9f2e4874375921f0d62016c02c8ea90afe054c02a840b018a02cc02b900902ba1ef4910855123f9488606180b300b643a426a846d05e6424290fcf9702a6015c02a9093243605743de521d8afa3e5c0a980d90386486e7cb857f02fe016c701457f82f605e40a9805b018202cc00b800d014e11b42bf81711daa02cc00680a708e2117c236854f014a015c02a8f130a76057428886810fa20c3c1d9821b0fb115fe02d8e56800f15fc003521982fe4862350c07f03e61a8290cc0d3012147fe00d800d0a9a47fa90bc67d0a1d485632785e6a42719d478d5211818a02cc23891fda3fa139a907cf0703c547c606280b30ce647c2906c2770125482e2e3830ea18f431c3484eb78cde36ca354c6a90a091ee61398eb68007123c025819d0a2a1ee406d824305461afc38c86ad0006018a902c0c5018602cc33c920509cd48263489207818a02cc23591d709cd481679382f2a407208c1688806a403066c00251ff8a9e0f6a8fec00d21ae47ee3168690a3f3030c02a801904de09948fc8d5904e235728fcc27304ee36428fbc8db10fe0b4441951f58c9e1a5a6d9c0c301660bda6b2cdb3089e35928d3c16b234d47ce00d800d07be18bc1ed51f189ce18bc30351ef803600341ef900d07b547a68f48e98a3d7103c208840b018a02cc02c8ed91d4a13ac33c91eb211d47b602d80591d5147ae1218818a3d3090440c51e7836a05728f2c67d0a4946fe30386050b3a1722863c0c3016619d4303863105e53f9e15680049c8b3b648b18edc9bab375412082451d5a19e474f4dd59d0e3a6412186791d1d1eee8e386908f67154c7bb4791803600347f3477b8ef639140be8de48ef705fc0bd8dd4800f001c06280c11f963b842bd840b097212c43d9805b08263b543bd8549237e1a423bdc05b00b23aa400d800d07ba171c74b82411019001e0038fcb0f66016c02b814f1c6112b602d8057029e3832003cfcb08261ecc25884bb0816016c00d800d000e1dec25683df1da91dee062805b00ae01542778ee102ba43447a144ad895a104c02d8ed4895b16c428985c709591be62a487ba895b016c02c805700aa00347188ea902ba3a5c01780fd03de090437b86ad0d5e1b4435c86a3026241f410781991d9e09bc72b83830df207ac70181790121001e28984130f6612b425d880100b61f84346879b0f461db43b285830b661f640038ed4826713bc2a990c6820310dc30b400780ae016c718819500b23aa400c85b10b8e3a5c12080310dee07bc35686af0da21a8c3bd8133041e001c080831304de1e4472b8ecf055243ac75b4fcb8f663e5e02a805b1b61230631980a309011ece25c8801081a1ecc487868d0f361d3c460850511a1230640084b90f6612c4460840d0822102c02a8daf07a2181a3d9c40d082201543d98dae8f77030400b8f0702e11ece00d800d081647941ef85c70bd2104425684bb0972200402a8ee11b2a015402c8da100ae35dc3d9869323ba1eec48386c70d1a06547e547b380b201546d081ef00ae35dc0258da90d2e066c18982ad0cde369c11f87b31f2d479620591d7018a030477091d123c215ea363c05900aa))) (q (q (ReplayFast.packedGroup 6 0x2c8f58469204d002e06280b308160584275865f0002053c0028411081e016433c800b211e3a947229009054612442e686ad0e6a18ea005c00500021a343d1876508160314059816109ca1124275814f0822030402c804b042211a40cd90d11eee15ec09783e70a2a0fa47578e070016161a0cdc05900ae01543c88dd50f8205740da858882c300040028411081e102c02d80571db20584293855b23a23d3c02c8ead0f2247a20b0c005000210442078ed900b23ab420580c5018204bc28a8ee70d0e15ec3d190d10eca1e4474c82410b022062097c001029e0014208805700aa23543e9868d02ba1e8c0da87650b1102be2b38526800f0ce446e400181fa0014205805700aa12b40008d8d02ba0654003848507d2122c6db87d3026236d48e886d308b21f4435c8daf075e00ec3e7921908be359a003c4ad00aa015c000815d0f5e363402c8da1000a102c09783131b5202bc02a805702ba3634002840b1b6e10340038daf0fae47fc2cd40af832a016402a8da101fa0314059804b211a369c15180df015e1c6437685152392058427591630cbe1b1a0b0c0c3018202cc02a857d038605e40bd90891af904be3d7819500aa01646d080fd0816030c059804b0efe1b4c09786d701c2034c06f8db71ace369c1088daf071a00ec3508da50cf20a0c179412f80b201546d082a3055a0abc6d38da91b760e0475b4001895a00142058055091e36dc20684851b5e12ec0b091ff096a1b6c000819b0a2636a2000c0fd00aa012c09786d70da601ec04080011f32359c6da84650ded1b6e02a80c301c61a8c6d345138a26058402a848f1b6e030400b819d03323b846be91b30ac63e2a289c4b508160154002848f1b6e10346d7816123fe12b424280c3018202cc3e287b503a21b6c2c990891b4e1a4c6be81990a2512d62058055000a123c6db840d1b5e05848ff848500b2368406180c101660c4c6d485930d2612d48448d7d00fa1b6c0cc85131b4d1b6e2058055000a123c6db840d1b5e05848ff86b581861a8e90986908a2701546dd80e30cc21b1a25ac4ad00aa123c6db800500b236841898da902c2102c2068daf23fe164c2b3869300b607448d886910bce47cc1d5c67d0a150586002848f097603f425680551b6e1214351840d1b5e031406180c10166012c0f381790db60eac6d484b50d6a0c441b886df015e1c6437085130a2a47240b08f2f02d635f236fc0c100aa03f42568005091e36dc242840d1b5e1a8c35a80b303ce102c0ce8199025a3f2c6be88d5030a3dd48f746b5800a123c02a8db7081a36bc07e84ad090a1a8c25a80c10166079c36d81e90976012c36b819d1f960cac42744bb80b201546d080c305460abc6d38fb51b7512d602a84bb096a035c45b8d6705521b7a1d5c055018202cc35181e70db601646d0804b06a20ab4189819b0d6a1b5c25d84b5075622da36dc07b00fa359c0c18d7c8d47016402a8da100960e1c1c18da71b520a8c071831303361b5c3d7832f0f69123e25680050816123c36d83350d451b6e00280b3095a123c20580c509ca0aa43dd46d986fe1b562c4855f8eca1cc2247c0fd00aa15f42c78db9033a123c28a80910db61d6c2af44ad80aa001420580c10166052c0a68d8d095a36bc2068db70daa07a40f085910b1e14448898db90a2a23141d783b3116a3fec46b46d58d461c2478a46a3818a030405984e5238e483a256c055029a36340a580591b42102c06080b3003600342568db70d46078c0f483831b520c4c8dd86b58816016402b868f23e6475c2858e830d020c9a351c40b00aa05346c680591b42030402b801b002e003400c91ff0d460e1c1c181d71b4e36a4348831323e6170c868850b07ba05c43408eff08ea3d1c193900523f2209a351c40b23fe001402a814b029a36342568db7090a01646d080c3018202cc025801b001a07840bc8691242647cc8eb85c31b4e3ddc1ee82a301c63c24224847523ee359c094807b006a3eda256d2071e2a481c06280b3045746f4272400b806a01ec07e81952432034c35d86b70daa002c35f822b025d084690380c5016611b4272811ba3fe1a42048c19d0a2a04c2002c0051f2e016c2568ec108161b647cb802f00b6006c00680db0e9a053c07e809123da090c15190090d5a1abc35a8fa91f321a8c35287251d2e07bc11885cb02360f7c2d8821082371bdc059800d0a060f4408d8179014a09bc81782da8def02cc00d800d014e0f6c0bc86f888b3006c00684591e1a43441ed40918e9a03f40a780db005e102c02d91ed0486402435686af0da21ae47cc86a30e4a3a5c70181ef0036003404882770892083c2d883dc8123016c00c8091012605f4906826f04e61bdc72590eb1d111c963c8850302391bde02d80571c2a3a4407e907c8db300147cb805b0dee1b62383c2d106fd1bde256805b0816031406180b30032424437b85910a221c1c908867309ce18bc319862504ce1c9441a883107663b52392c05b0f72380a384c33723e11c1e78a86f7895a102c8e386f70706016c20580c5018202cc3488f1509ca155c0f1814b2122036c02d805900ae38c47548ecf04860a8c90046f7881603140598f1507561392256c4ad0186484a256c4ad070e030c7da87170816031402d801b001a47b436c83db07ba43442e385bb08823a5c30b824110411b6676a84131dbd) (ReplayFast.packedGroup 6 0x47ce042801f21113e0e07a8f82a3af44941eb83cb0786155417e8e09061e085c77491d6a3e31114801c49f200547be8dd834923db06940c551eb86920d2c0438308a3d30214043834aa3af0c2401491c982ce4222845d0e302ce438c84581630285471e05c857a86130c241858028a37b073c0c880e502b906360f4818c9ecf0d2c0438f66a377062c0c780e703d146c63d286868903120423f51ad892a111a8bcc2b304cd3d9e1af8f670696458e15f8696a1170c0c1b3908b064d44ee1a387b50d05449e25b84b1192d2cd659a82cf157d44962aa8510a247074c1c451018e1e1cb41bb837f06a206d41a38191049e022c13d50f785a21c3c396827904fe093c045834703220d440da837aa1c70c0c1b38348a18f0c0c1b38346a17318dc33250b18eae3d62856c4ef0a41429e0a08528a11f16a4341508b865e0d1a844c34d06920af413350838c5640fa83ec4b10b0141ee2a384f1008e143a833cce1167a452c56750538c5a429a821c637059219ea7c1c5571f0540be11a85e698eb0ed41d98c74a0231d9c3965009808e0f7a802c3b5219d400e25086949fcf0dac34c4fe586a23e0229cc5390d053f8e06381e09fbb010c05647918a961e4231cc3a10c713f2e02180a69f6f03ac0534e55892a39527dac4ff02da14f2354c6a90d0d3ec63a785049f5f12542214fa9876a00127d0c3670d313e6e1cd849d08853b3e7698ecf081a3b2a7ccc1a1034a0d2a7cbc1bd037226ea240c447092a1202710ce21144d3e560de89269f2313b42c14f5d8aa60f4c2874f5589721622781c001116521e600088789dd300044544ee1856609b276dc55f06fd3b3626980cc9d7f13e40144ebb9fba1a1a75bc1c501993ad61b3869c9be7155c3cd87a30e9e1d946f94eb18956198a74ac59d0bcd3a463a987709d1319f42904e838352040c0b84e7b81ea13aa73bc35f0d311b0636084469ce71e2c3314e6f81ee0bda735c1bd14c13996014830b1cbb13ec34144c181c6130272ac4a10cf539461fd86ca9c970ecc2824e498bce17cc2004e45899e164a719c3c70b9138be1ea821d0b91389e0d080cc9c4306ec4c24e1580021fb244bc001112d0b4e20f85e70bfd0a8615082d29c1b011c83d4e0b83664402700c2a11f5d1bde07986f6841f189c1074dfd806e4832350c0510d4137962a491789bb707448714dd5856e448a46ac0f71fc90aae06b905284a30aac128478782a61e1a3c2c02d0f091e7e2a5879e895b011c25640d3835a034a460c557118122de15c8fb4916b036c89348358a9642c23ebc0e720cd1dfe027877e8ef303443bc47bb8c4642e225dc1ad09750b5e01e82d68f7306b484147b58c223d723d8c2bb1e051ebe222844309e20e54287479f82d614fa3c8c16b0a7a1a041a6475b857e03323acc4b70b011d361a183888e6b0b241c4472583ae461238cc1f504691c261b08696856b0ad411d4703841609242da876d0df51be6008802507be1ecc1ee46f7870e079a379c1f504711bc637986188ddb199c808868c8dc33e84032449b8706126a36fc38704551b6e17e83488daf03ac05546d389420afc309865c8d9713dc2b785208d8f15bc86d412f825e44ec72446bb8a9a142a35ac9c9134e0ed44d646a381de0bda2c3c34d05023d2a2bfc3b507662aaa289c5b922d6199225dc10b0f3d12d6072908a895b0a042e3848f83ee0882242c4f10a79117e341839908b316a401443e9872640aa1f3c5db233d0cbe0fe8f54855b042c29c8f8a8507040c7de42318c4a16ac21a8616823f0f741f0840b0a060194365811e845f0bbc31682f6845703cc0f081e905de0bdc108c55123f5083e12e8296838701dc03a80b9002a1002002d18f0d0d000606280b300ae102c00280010386103c2088e2d1c72481c1158001000a102c02b81c3081e38b402a84111c7208446e6820f02ba383c0bf815321261ef2107c40b0386015c2088e39081e38b49038f148387015c02a8d768383155c0c8419b8d761bc4107416185f60c3a098c183014d04763178efc823704c43698f990239034e29b8170801705fc06981c0800f11bc81340038a021a0a000c0fd000a102c02c805700aa0004017840f0822053c00380031d5a3b648ff800b02ba1ad476280db2012090c15186ad0d5e1b447d48f990e4a3a6411781ef046202447748ee68017102c00380050002104420780031db247fc061859b00161a8c762400b80b23ab40a791ac8007001c000814f000a015c02a800302ba002c08d81610ace1f4a0b0c0070002053c002805500ae000c0ae800b0236162c3d7840f0816016402583e902c23a949028e79211e03640ca857e82c300140038001029e015402b800302ba002c08d840b240e3c4a097c17f02f6376a08dc40b000a103c76d92070235002e2ad851522261f4a001c00b000e163c88985910002053c002840f081601647528edb240a000c847400b800e16442059208800f00040a78005001604bc2ad85152226001c3e9412f800a002c2058001081e053c208802f01fa0304059805900ae015440087e102ba04bc7568ed90336079c0b08179218e3ec4762419b80b23ab41c38ec5048620920b0c0c10166006c00681e705521c0a097c8010816103c06280b309ca471c3488059055211a41c1832f1d4a3b2c18988588017102c0028001018a02cc0b084e509d6)) (q (ReplayFast.packedGroup 6 0x13fc0b4929d241a150294ec54b253a14f422181691e794b2e0b2853ca593395422252c7a5761a0a962c02f00c94b0e1c992baa58318a413592bd0f754afe0838682a57b18743228264a5770bfc1808028860f0f0c9564305860a0c1a7edc0451fb54ae627b929c860f0c1c01452b78932139274dce9b0a2a386295ac001101108de1618236859b0abc16652b3837e4ac2950d2a123754ac62588588a55f0c3c17d833ca55b45dc18782ff005107160b281c503154aae27d83070d054aa610d829ca54f38940a78da8a54b152c0b28540a54702e406481e89d6f073c75b52a1834e062a842c55721094a7e7c58188a53b152c29d529b83d2062294cd0390d22152c2205297820a1492948c4b12521466e0e4919b01994a5627f853ca5270ae417b4c718972449c6385291875e3b62947c09705314a3604b82e705314a2e006801b00aa016c1f08428a51342d43cf84fd08854a1e22e8690a50b43c40ae52838a4a41442904c2398462dbc095897a905f0004417528182d61502929c5930b3615a40e45241872610128f9c4cd09c244420c1c6d50aa20bf4187818303ae064402192410441422e1af83468307060c8f986d520720bf42a892530bf642fc0e8908aa3e7060c17e830f23e61b542a886910c6a144494083d308d615a42cd8ae1044200640e452818a2211ac2c9527f874e00120c1c2fd030531e61da8c78a4fb159c8c54ddb8ace376c82a52798ac642d20c1d279030549ee0eb85510b3549e636a856720aa3e846edc5511bb616540ea849aa4ef1b54927c5510d2148d63bb85cea3930dac0b1834898f30ecc63c5185876a4612471c3690e97193434b4183830648d44719235249e058c36a85510d2218d48f9874b0ad2463481383690392166a8c2c3b318e11d2e2a8874b0d29060e91a88e30daa47cc8e49235249e46140b1923523e61b54570830f1e76088400a80470306400c223518582c6140400d83990742060c26bc36922c60d1a0c1c551098a11e40c18099230a15a406644c589ae131406646d585fa1b5293ac68308b3169c22c524b82d60d228ebc3bf0a1d440602383dd11ff009c11046d591fe0c3c8eb86d4a117422c19e46d58daa0c3c7a5816b0aaa2d146288ae30d160b2c88051d7a3ae49061af81f7068d1b5636a830f1e9605ac683508b8aaa3ddc84550f789f243ca47fd0f711fe49046814837906e1a7287bd0f724e2492a939d039172149c6344820908a549b62bb8694a4971b5441a8d06a2031e7488050f7a1ee3d9c0b3816b06be42a492591d6a1ef490436a90f7207249b287bd2410daa43dc936d26d1a0e49be35483b5197943de92086d50aae341c62882fd061e08245a2868b0f3a43dc682526da482337a935c64d1ec647be89180cc98ef0ed41d98c7699ff1dcc3808eee8dab0cdc36a91ef19fd49a63b9876d0e661e2c1bb88410cc9472601191c8a4cf1a64909d2130af5499604f81c0a4c7128c34a51ef8a9605ac17e833923dd1d063a08770a4c30b543324769829e388a36ac3370da91d0e3a186668dbb1b743b4525f85a23bcc92ed23306ed495e8b586668dab495c36a8f070c56341436a8f070c560bc45718b45059e3512859c4b921653f0601380151f8145f607681909ce745f4739525b8a36179a92bc33905fa1b542ab9256a4b30b545ac523f84521742909c69722a3129c34c4dcb8af6372a1fbc57707ee149a766c49f0af532ee2508639088d130e2618ecc9687009c2804ae186d21a5c15f90a88dab0cdc36a47678aaa05ac8a846d5a47e23fc17e83390ece484c92c9255192226c45708b43197612c436a525985fa30f492c8c4ca42723fc28183d9199232741d78d4a8ecf0ce417e923f2426496c92a82fd192a2b8c65e8b4519be0ec41658e2b0aaa1d9c880525b85fa310492c8c50a4270ce417e923f24b649549098b44a4b731d46148989186a2a942588061219e1cf420c52598a8e495e0b591eea4ab05ac2a591eea4a71554288830f008e49461cc83dca47f23fc2fd923ea49f42241a68023249549368348408a497009c2809130a47f18d4348923f066e0bc40c2854b067234146288ae3136a06fc16a8d30a4933a442dc524784523a7a922d23b0b013b5e1d78ed91dae11346ff523582d648d2921c1b50b0523fe47f924182d648fe17e9234a44f12dc91348ff9ff623fa919c6a70e5d47e606484e4a3af0d7c91990a891ff475c66f88ff0bea341c343879b0bee47e291ec2cb1ddd48ee31b9206a44312cc91048ff91fe33fa91cc4f91e1548d67a5830e91ff0bf447f92351a0a32f462884b715c648de16a86eca46b33fc6838cbd168a341419c8337096e26d45718c510dab06fc36a8fd4a467458c1335231820e0512917c0f503d20324274522d849e42a2915cf0b061d48a616882cf153d489e1678666a44b13e43415223896e488616786eca43f057c36d521d843e0c3a3c9c7650f2539062ad8e40a43747fc90cc045031d484e65e91f9192a1cac3af84b10b02156c34c835123ee2b8a908c2d10cc91e263ae8788a41f0b441678aa09ecf0d7c7b3520d893e110a904c3af0a09481e2ad8694a40b06fc1bf520189623d3a8ffc18b031e039c05443db8026009c1ed51f98e9e47e428251fd8b3a1a0a8fcccbd075e325241ac56f106947de1658376a27f020c04480b1017e44fa3e6c0010f99) (q (ReplayFast.packedGroup 6 0x4de64b88ec9137d4dde32789bea6eb4a5c941537386524aba9b6c543210e14a2910c2c10e15408e1d08533088d210642083769387176c34a43258ade4da20ffc6830bce07fc19249af8026408a192c2c1064a08d2295c2c1063e1c2a20bc5e9138217b42f58993127a270c910868d0f421a9c20b936d13421a4425986630c6e1a5429589aea6e312cc333536f88263af220bc5eb138624f42f489c10bda488420b89a126db1a442a489ae882f17ac4e1893d0bd227042f6868d0f321c6c3d086a70e7e264c25986ed246e198c4c186370e121a5c4ae835106c61c2c18b8e9504860f9420b5221932618c4317894d2442268297fd2ff00514dae2f29308a243129c89053698c9e1a5292bd2570b711e7e21b879ea6cf15e434c5365894e127c84a4eb3835a3aca6b5c4f725a92b4683184750c622b420c9c199032635aa072c5450aa205c201ec03d01c9435e02190d68a7314e41a653638c4e09741a583470cfe0424069861ca503169494053618aaa143a9afc63f2129373e0bf817b1b9d4d7621983a4a2a3454432e535b857e09b29acc497080d465e98b86989c87154c2884de3a32e164a6e9cdd302fa05ec6f14dd39ba605fc721419b806e09dc0cd8dfc883700c420d53578486386a9aace2302a2369a9a9c02107b94d468988264a0ef06ac1a19076a69f127c7dc534da2623d5a20dc24500c50fa620d83e8a6970e4424583eea69300b40325347816a03242735345820e052299fc011267d4d0e0d6816ea68306c40a3533f804a0f72527c627249d28a65278925037e28a2500ca0113b208a452741fd83fa0aec11a52eba376068c0c5410382064baa24ec0ed03d10e6e24e839b0811124e24984890b014ca63119328a67b18b414b533b886e1ba229ec5450ac614f2161c2c304754ce60d78146a3b7036c8ed8066a41b19f429e85410746483299bc6950ade4cd624f8440a6671a0429153318cc645ac2d9532f9dea142272ace550c86185a996c4fb0a494ae602383948e8b15bc95c442b84c2095436a40538722122c029808103321b243a2842aa65718ac31982f087db03b42cd426989160e441f6420584d209941028616a653167c30c53218c821862242c547090939ce25c8e72a4c31d3c39e51cd81b6019a87cc55b0b051dfe02d80571c1e145473e46e181b21dfc01786e09d93169437248f18a0a22842c448ef81fa1462476c0c50186189c316865c91cf47ec36a48a1874e12ac214488380b6015c433c4f70ade14a2427d0e70ba520ae87c806690332064441882b11e200042fd88a09057219c476882b11ce1a1c3cc871b109e473418b48ed9106190447648e98c821eea473c883000217c4450488391ce220c32788ec910723a444188f111ce0cb442791cd1002156c34c83510c6e17443be86ab062d220e47788e70c6e1a1c3d086a71d9249844414ec991d2239c34387a10eea18dc19491cd0ba1239e99088e71d921a1c3cc871b0e12213c8e6932790560c5a98fc52d0d211b9631386e49d93016402d85e70b4a23b2473c05900b63b2474a88e7000222842f9931f11e14c86478920710013b26477888311d202cc06182f705aa016474f82d500b63b042e68ec8a63f16c434288ed0bfe016c02c92f58b4a179a94ac3a70851219e8d988669c8b153c72252818c424bd2842c0a32109451e2a79146a1b7152c9404e2f8c6638ba85ec62f217937f606a8dfc9bcb18946f250cd8a8a436a7bec54b25293c8e2a390cc823f00bc08f4e81809e3a0223dc1af1e4511e623d868f08f10b9e01f8f7c85c30b9c17080cca6271514989531986a23f1a444c8890d293efe32d86968fef1fdc98c931f0b29258691b8a808ce319c434d4855834a0b142c980f51f7d1fde3fb896114051fde98f86990d2a0b1498c885510a61fdc0e44961a63e1a640d28695058a4c9c98c885510a64c844b081db0fee0332990c17902964c840f05327a63e4c961c18698a64708242dc532181ea164a98fc56317414c760ef9316a6373f54540437b85a20dea13ec64b04f94c662a28ba0a2430ae4890531786ca0d8c066531583be0e22989c5630b2d4c460de85828083010403a530f808a0622986c6190f62179a0c6c08501060632985c083011211fa984c13d23c94bfe1828e5c86130c24014816709f64bfa072c0e501514c1e0eb9092a60b1254272430787ae0c1a981c1a11f154c060d28188a3d700a40b391eaa5ff04dc08652fd85360a74171826ca5f70bec87952f98c8a4bbc33d50db8ac2436a97bc3c309e6143a97ac63f0c31063605880bb03190e5604483949d6706cc1a44e8b9d163acc6fc82751d1d3a2e745827104ee37d2745cdeb04e63a2a979c0b301860bba94ac16925294bc627b8682a5d3032c97452ef85660ae430c52ed856609928fcc0b523f14bae0d48142a53f0c0494f4fa5818e3e92974c0b905dd4b9e0fb826aa5cb0e0c36d52e38352040c0a052e189ca19ea763c1ab1f153b0e6dc8ec71d5d3aae7558db504863b0a1cac39500514b7e1ca8e5508814b76567822919c54b6e174829ca02b40546bb81531c1d40560a6814f1b19394e73c8ea51b5e3af480a8e5285bb064c16e52d985d20a5c1c492d7857a09b296ac3a108813afe02b81af020e3afc0a45239a5a2397491c52d38946100a968c2fb0d054b3e2198476a59b10fc3dd529d8a96) (ReplayFast.packedGroup 6 0x4c8296dc62d25b546662a79198835318849af4177835205da96cc0eb271d0b4e169860685cf015417352bd8c5a4b6294cc6212579473e31692fc88f7473c94c4283850611ea94ec0112539458e1b191628543124415042cd80a20b32967c549259d426e31092f8838b152c0e2475b8aea3f9a252c6170c3a12943ad4f3781ce426a098c0e702613b3629b8ecc9dbf153c2cd4ed58a6e3cda6e0cdc11dbe3b527e7c54d0b253e567e785b89f0b3e140dd81bf14553e167ca898889db13b47c2543da0fa1d7c3b691808db306f436c543b8aa63c9a696c56f0a8e1b2c7cd8d2ca87312ac33347418e823baa748c8771d2236fa473c54b11cd4fae316906ea7233c2436a501187d608a42e9500f8d0239dc29a8f4691df191c38447558ae6417a28cc6871f221e6c3cc87a30e9e1d543b285050a3223bc2c0803b032a053408c80e10d9a403a7d3d14b20223f52094c5512721049609481251f4d3b7e9f58edea0f713c483d9020a86f158c34a54359bc6139c2c954338aea1a52a18c0cd285f15cc82445718ae24b2aa16c64f212a187c31387b09b8735ac34145a98b4a16a4136427784364aba138c27704e2370aa15c0f303d150a6365877d27663c8a160c2c304760b0434b423d858208f2a13c4ab262550962e18600a847167c341522b8d0213cc27a922aa843190430b523985f648e2394c729062d4f1e0de8742a3ab1bec395824706ee088c8ea4fbb8c464f1a659c56f09ee42da641c78d0ede48fa63bcc7719060ec46594f8382a206547dd4de58b3e4f6431793c71bca07dc02182871f054b0e98b936704f90b0e2ee82c29c5315a470ec6590d29384602d92c29b5b05bc0ba81ad0a7536ae6d6844d1b552ab66e38e288aff15fc5568ac284ef022c1388e1104ee3872a0fd06908013f8e1609040956b02dc7f14aad955a15fc1d78ab48aff15fc55640ab81ce02aaa0ec6410e11506e0778f17066a46e2a0cd0190d31505e3919413085150565e781bf176d504e24a8440a823107c814540f8086063aa06c0b706e1502e31691e0a8133fac10d93e0a80f41a420251278436434e34783071cc3434c1874cbf89fe13f47854c7198e2449c65f41018c4a040272dc02704ca09ac15f82309cb310dc8234d818b5a4f626bfcd7f1b0236141208e609b03091411f8d809aff396c6bf82431cb1501601180110441500e01f8074a80306cc7c453ff896e198a9fec0e50d214fee3158efca7f3087c22953f78c821a5a7ebc68705aa3f5a9fac63f1d9140d63229034a7e7169400a80130bce08d40fe80cb0de1497692e8664a7e30864229523383b616621bdc2d106f648cc3324ecd835a3b329f7c1ad1f154fb611b8618a7d737042098db0a7d306fc2c153e7837a34e29c5d3ad271603329e7c059279d4f9618090caa7c70f1472153e18c6217229efc167069a0a1c0c45323861e0e9c99153dd802247fa9edc62704ba18729ecc437209d4f5e10c830e9f07029405b80eb1ea2099a1dfc0291dea0efc9b0447d81663e0c07a92b908f94f5607580a48d7f121c0cf86bea60306ac98053d3808a0e529e8c62521294f3e0fa90f4a79b0f9421453cb861a43d28dcc2b323713e360fe8f8d05354a4e3379292a793107c1f190610f760e7c30086730c2d4f1e2cf85c8a7670e4c9d9473b8c4e0a72134c15900dd04d609a873b04d1178e2f18682a78b184434146c3883e40aa158c48905621b0a1f7c5cd07dd473612191cca78707dc1408266a78344c4136441b81b6106a9dfc4a508114ef60d78148a57f41a420144c18cc21302166c48d0599041608292bea777015407780cca1eb0e6487a53b98362050a369c1a50455184e2138076888b0afc25086130da6110c22280270a6247ec1335023893e408a9dbc5ed276b18c48df53b3883a0f9a9d8c09703214ebe066827d20be126433d4dc19b8236bc2088ed89b8310342078db68e2b036438a42719b8209d41388dc49b8337041398e12a597152c96553ad8ad2417a9d5c04707c144e60689138a7530d340d58346a74f072c2cc53a5839616529d1c1ad0a5e05ca9cfc0eb08de4ada9ced39f27394e8633f830d05fe0c041d2804900514e7e9cf81bf037627529cfcaa1037227629cec93d126206f4488539b821205ba76dc1bf1db6160a9ccc0ef00ed4e5e230852d269d4e562a881d1217d4d0e25b8588a33b18bc8ce530b810e411a90bc62921bd46762a983d1261543062a690c0a077020c043903aa03f020c04390009c7f0224043919c9bbf377c0be8e3e9bbb020c0428189017602c419c81e90aa238226afc62f227e0f1c9854d5d82fa37726accd5d203e35641388d5ea03f09cc13a8d929b4702f405d87eb06e136460438085203d35766ae8d9104ee368a2a1c4f70a8542f62a983d1242e42f2374c02509fa1ba49a1853a8e9b1d3414c5393810e02248184fd98536168e07480a6842b168c10a90bc8efb15bc34a477980ce1aae7ec8778862b0c54355877ca3df0b848f7539183ae16529c7c46d21354e362bb905ea71713849c3538982ae148a9c3c1db0b354e161ff8526a707179c1fd8606a703189c2d28618a6ff09741318220a6fb069c73b4345868a1ee489d53798c9e18627f2c2971fca42a29bbc0970539260e0d9857a882f4ddc20b89bb127a1a5c1a89379129a082c4b8835f130647dc9bdd0e50e55))))) (q (q (q (ReplayFast.packedGroup 6 0x157e0da831506fa3f541a8883d10ea18b434881850db50aa6281887d036a074440c86870f461d942c484ab2072212a048c09100ca20fc06180b305ee044618a805b00b2015c02a815d036a074440c8ec11d3e388c28a83130b06157c1be409181220ce408889072936242a088c09106721fd441f409180ca024446d86870f421a9c08888d72872016c02a84290b8e114c432411180b6015400288a10dd9024602d805700aa149c440855b00ae015443f881880cb01941548db31a89019602b805523ce20fc2db831505521fe43e58819062a052c000805b00b2015c02a88cd0ff621e47548da11c36045c088883100ca1ab436880911d5e1aa42c7929490f3015c1898d2a8ff7016402b8e690626383a3e5c31500b2015c2be81bd03d639a43e58e0e8ff31f8c16a87fa8b6f0aa441f85b70fdf0ce43f787f5818602cc02c882505ee491a3f7c90f062a1fa616a88248b6f0aa42db8339120d16de2f98db3121e209418a82d51a890aa643c85b705511f969fd888c8553015c02a85f11172057447e82a921b116de43c883f0b6e0c5402c87e509b6134440c81eb101a06f442c47e58a060304059805700aa212c0ae93fb03cd16de19c87fd00b6015443c87ef0bee1fd431584d1062a1a1c3cd87a50eda1ccc21483a70fc638ac2db87f90fca08243f4825d1fc9223626d884a910b3e4472088cc90f70d447ff48798892140c02b80551096136c0f5815c90b308a4734484b8bee4a2a41fc87b110a0ce442c888d10ae0c54059800d1b661a1c3d086a7109612ac2678ef3014e209c4299001107d212e3cd874f00b6015421483a70a0a21e4425488d90b2016c02a84db085217dc1d3800510a1221643d805500ae22060e8815c90f721ec43ec05500ae057243dc1b5103221ec19c885890f7016c02a868b0f361e8c3a78765109a4344478884a90f33f3c2b1884c9063036406d8eba905b0bf49254807841220c4344821b11911f2e18988cc862b21e418a88930f9617ec44a47cb900e21e418a88930d0e1e6c3b685f7110a452c416862d0f9621f48f088808f9721e418a8893100e1a1c3cd876d0bee22148a5882d200a21ec9a48880862b201c3e580c30cbe02cc17b8315110f016402a8ec28f971f2c2b188808f971f2c18a8819112a015c02a8f5110ff479c7c847cb862a20043e5887f1087159c88947cb90f217cc443805900ae0cb419c88431f0e1f2a18ac8071c76221c2ad888d112a444c43f86950c6e1a641a8832d0672210c3e5812b247e08a418a4e3b90f222342f98894911b38ec443888d2937016c02c92158b4a4852718c5cd1c6138ee91d8e3a9ea303042be80b303d21f2c771c05700aa405271dc5cb1c761a1c3d086a70f361d3c2ad8f511dc620627a8c65f0186031432e855b27fe21ec44090b709e221f428283a71d623d4271dc55b00b6015c293887f00b6015c71d4ee380b621e434387a10d4e1e6c3a780550cc612ac2148593074e1534282887c9c773b8c28a8e3aa93309146d054978a9a42faa4ac4f11ded12162b98484857f185c30e82bf26a1524e15e910ea9234adc34a548fa91e2f1c25b8bd6a91f12c425c8be8a91b1a04286548b9e721eeaa44c10b23fd1e263c48664a90f0dbc9b352c3a5864c5c34b548586ce4fdaa41c1b30d2905f60be817b1bcd389e0428e269baf062436a8f8a80f701ec0408dd6a90314cc24f92d4a8ff0d1c7c5463b89120a9c330863a826b145409a547d85aa0b444e8547b8a9a144297fd22525fd4a1e22d92869b9351ec379832b1b91034e01280d2a8f7372419581f5046a3e3c7df54798d064bee27f92faa88b07442a8818aa5f713f401440ff81aa00d407f4eb987424bea71ac67d288937267cf803f00de02dc8978dc78bba1a5a556cdc7155a37242288e3480ff01fc0408eb8a8ef2be453a82d1155151d673780cb28c951ce2cd81a70b25215634c88550b2935ee270867a9ad30fac3bd4193832635ec0ca8d688b5b189c2d6825b0c31400612e9000a8e305b4a37c4ff02194e6e0d58341273551b605a80c909d5512ea258f32a8d713dc29144c1891213027f0c03501aa09cc07fc0ff02fa3f82890c69722421a620bbc177031151a60c481910a963b1aa33d39b021203042a48433257505de8d28176a8cb03dc2755261a6ca15ea20ac50524c21052a31d41f0bcd51861e386048e531ca41bc545f82ea05cc741810b004a03242018528a8bb055c0f2545b835a05ca977d2ef1cdd3ece1c98ee708053eb625b86669bfb37f47d68fb2a8b3156c98854578c9e4252a2ac1a526cd0c1618280290b5a46229a9c00f26a542be8578e4aa8a70694a0c545184ae186aa27c3b5182d513633f867d027a0432a25d2d323c9512639192d50a49511e6f181e10b29184e0788612a88b043422c544385ee0a52a20d39b1eca05baa1fc67f0bcd3e1627b856f0d8e421c29149bf9f0a316452881b9137d50b64e0898b037a24a28c9d1930a754e7e320877ca21f1a049e04ee78aee443a772c64f0de1381e7728ee71c0e36e49c8c44d227115066d68540821304240ba538f8b4a50b26eed04b27211ba619b8ddc886710cc3744715832a1c5282bc1a720ad39563108e54a53b008c94e41838b62060a9afc4dd24654d263198f709ef30a1c7bc533d8b164e7a8ebc55323ad4c860689348a5fb0ba499e52f98c42) (ReplayFast.packedGroup 6 0x1c5e34587a10d4e12ac4818662862b231400b872502261fca158ce2b11b2189c4194277811a09fa115c329002d07ae17e908a81cb156434840658ffa234c02581130fc1012e19a80168037151486c4017803607ac025831501860304059805700aa003400c801701ca019480a81e104561c5c16a8277044208443c287cb0be6493c48088ed05611f2e00c804b03d6005c032805500ae006c80a80c10166078418a80c3001a08ac38b82d504ee0394110821111f20824344890e8f0b006c02581eb0186030402b8055202a08ac3ed471780ae015436fc7691b4d01960f5804b0186030402a87171b2a019436f8da68e2f1e140f5804b0186030412187d30dbf1b7c38b4785803607ac02580c3018201648e98e870456019474f427783d60c5416582d5009617e42fb827710751c5e0728017018636cc38b85f7217e525c2a7928a81cb006c060804b23b1005e00d804b018202cc02b80550f96012c00080c3018202cc00b800d0f0a1f746d98717042208ac3f6859b0a9e0394053812e8fbb07ac02580550fba1e1400d8001062a03040598da705aa22bc10881e10fda06e46c647dd803607ac3edc14f0f7b016402b93571c451e1600d81eb062a030c059805700aa0bbc41782cb26aa39c43c287bc8fa707ac02c8e8f04823a7a3dec1eb062a20bc16580b301860bbc000800d00320884451820b1d1d1e1606080b300960784927831b8c463ba200dc78500961f8c3ec87cd03d60c542fd87df05aa006c3e192692295006e025801b0c4e1f7200dc04b0f9a1f8c3c2801b06a21a642ad87e91001006e3c2804b0fc61f643e681eb062a030c059805900ae003400c801b0f860bbc11082cb04163a1474685f30fb616d418d876d23a9006e02587e30fb20c5406080b3003600343e9881903d21a443ea91e10a9615243e883e10f7a1f3c1da81bd1a651f4e02587cd0fc61e143f287d303d60c5402d805900ae17cc2fd87ef1b661f7c16a8e9b065a1f6a3f7c04b0f9a1e140f585fb1b66221c02587cd0fc61fa63488f130a9e153494547e5a22647442ad88011e263bfc945478580961e123f1c04b0f9a17e43c2c33d23661f1a3bfc6810a1d1ac6054818883d71ac400081eb104620743f2878509561f8c3db868b0f421a9c3bf86628fcb20943f1c5f310111e1600081eb0f6e1e123e5c1e920291ede40e85ed10111e16000880900b6015421483a70f0a526c41047858d0e1e6c3b681eb0b6623ca3bfc6370d62016c02c85ff25ea2082368c12b1c1d1ac60f5881d0be24ad20f5c1eb104a4ad4358804b062a030405985fb0f82206c36887ff0f0a3c240f087e3228e06e4400855b22261dfc40a46d19046030c05982f700961f0418a805b00ae015490186d126aa1d0c39584ab0eda427c2144785a56a1ac42fd8821018602cc17b800d0f0a029c80088028f0b189c06280b3149e13a4837928a8d6307ac00088090bf220920f5c04b0f821ac46d988230d0e1e9439986d103d61ffc10d8821041e200a0f5c1eb10351b4618a805700aa0b449aa87068d6307ac95a85f7103507ae34387a30eca07ac358927f00b6015495a8823085212ac26d8819238a1622358c04b0f810ac602c805523ba3682122c05b00b2015c7188e1a83d7197c2d886850b9617fa032c05900aa091411f8da080970cac000806500960ce4459409185aa3bba025c065009602440008809062a20bc06180190d0e1e9439991f706a2217485493f704cd0246000806500961a1404880010436180c45493f510b9012e03286850c0e019400088af00020194422814b10121a2c3cd87a10f4a1c3437f86a70e66012c048c45310b9012e18a82d500021edc025820904360934417827f24223bcc8fb80d726420d5435882b080cb019404882090da21e142fb87cb079607ac43e47cb862a20444688fd70bda232a3c2c6d10bee1b4441f85ed0bf21fbc48346d180ca0ce436888d321a22392368c09104121b4443e90d103d60e9c88b88de83d74494a3d81ea8da3003400c8091044209bc0328806845f0e9c791409190fa024406080b303ce03fc1178065062a23440da881105aa0dfc396879d0d160ce4469422f862a0244032822f0fe20ce4469805900aa20443f2881903d606f46bf82c91d7508be04880c10166015c02a815d03ce03fe8ad86ba81230194229830f0d023dcc4314065812208bc032845310060c5416a887280cb08bc07f809100ca114c2fb886b062a3ea440182cb10523c24430422f80ca08bc9ca822f001a006436885f704411b46117862d01fe206434380650abe03fc11788190d0e1e8c3b2850300ae01540ae81b50b1212ac425455f814637ca117c0ff062a1a14048822f10460b2c41d821b1212526c2ff422f84120c5416882d50ffe086c344881a81ff024407f822e855318cc14e422f862a0ce43f4890e822318c492740ff90fa0ce404880650a0620fc0a58315104a0b2c41e862d0be2241c11480ff1e0e212a07fc5f711f620f4316805909a2409c21188c320c606141da8def01fe393a048c0910672019441f805700aa157c0ae82a9104a05e40a58001018602cc02c805502224bcc117826f0be2241c83182291be21e146d0455f81220ce441f80650552209402d805700aa2374293939502ba031402d80570be2220c4838f430d020c3c104855f0d5b1cb42dbc6fd1ddd)) (q (ReplayFast.packedGroup 6 0x7640da8bcd03e22f3c00cc545003107c642f8bcd17aa07c45db823d05222f6400086210c8250bc9fb869506ca156c7b1877f0cf50a460f88bb717aa08f4a0e8b5f0c8217bc34b8a8717a60d8c114823b1a8108f65ea8bcd047a09463128f70847b523c2be84e31aa107660f88bb717aa2f3414881d90d320d9411e8bcf06360e0c12843578f264ffa18dc549086e189485b853f1e0e13fc0b7425189c6523c69b423d800207c45db81d910be2f345ea942f232e0a448cc8545286907660008291179a07c45db8bd5285e217c2b18575179e0764a3282510d2e448432b8d37019a523c074823c84a3000498b838501d234dca47823d886e18946fb41d9979a15bc5e58563179e156c14881f1176e2f540ec8709047a2d7c312948f0b0a0cd43b090b112cd07660008bcd0ade2f2c2b18bcf0aea156c0f88bb717aa09445ec942f10be195c34980cd063607644b385830ec21d5c7ac833116bd0c6e0f88389176d08f65e6856f0ac60a445eb81f1176e2f5434b8709070634c469d86611a6e138c21b9095179a2f54a178bd3080e34d42e68d2f1de2360411e429180022f340f88bb717aa09445ec942f10be507432086210bde4fdc5af8a870d2a2f4c1b19317045208ec1768d2f1fde19ea128c6870f421dd40f88bb717aa09448c18b5f0d2a18dc3278bd3247e2a1a128cbcd0ab6158c7c88bce83e32f545e681f117b209442a582910d2243643138bd7161a37843834291950e06d45e682510a96064404581f117b22f548d887110d22188c3138bd122e22c32128cbcd04a22f3c2b1854510de07c45ec8bcd04a22f3c8d887330ac62f5475d837906a23ffc5eb82d5150d094650581bd150e07c45ec8bd50d0e3aec46687a305aa0d443b28bd721f23ffa0f8c339179a07c48688bc883e309445e78bd5179a0a442a588bb03e10a464b3825106e6505413ac1e51a7109465ea8bcd0a8a09448a78b0c84a32f342b1943717aa19045eb869906a218dc1688377048b1cbc353921083e32f442be850317aa43643488625178e523c27183d9076a35220eec6210cf5041601980d9238103160008791216a096497d40b3a6060642047c62b1e55016e2b1899280b30d0c0b94037806e09d40f8808f1fa6094202bc3850da501560828142809736ac6b04017881e3a8a000c017066e000200cc5630b290036850870e800300340008825003212ac00b83290d0e1e8c3b28819066a1f0402b8055016646bc2c481531aed00360008825002e0064255800d0816136c26784230096208c40683290d0e1e6c3d086a70cc618dc02c8811200a206c3db82450f5a46ba02cc6370002016c02c90dd23a219f48d785e7048a207200cc001001a006402d80550852031440883a70d5103161d383cb000a206a059c883102d00660008824801b4ad4000c00d1e06003400c8001112e02cc40c81131c2a154406240b386ae0062000c001001a02cc8f0889a818b1a44059c00d01660c6c006860681671884774404b83ba005a00cc04b0f9a003600c804b0e2e00342a387d4801b012c38b8785001a2064345879b0e9e006406280b300b601543e88505074e10a42558f4f0ab61f5434a854905211c5e38b87858096006447287e10a8e152c46981130ff91dfe2558f4e8e2f003440c83578d161e8c3b28ee3002e06d42c1855b26490c563ac923b27fd0ac629786da852319b4274422b8efe0c3a0a8c30f0d024d82032c12b1559006600c80650181030e868857a81830c3c340850a80cb006428882090032003400b83a7079643447bb833500ca0304062857b002e1a641c18ee280cb1f8488b87d8803302cc00680c10032019402581e280cb003440c80c50166016c02b805510fa40543f087d10d520e9c21484ab204e13a47a787d526920ac200cc065002e003406280c100320d7c061882d0af5030e73b80168033019400c81b5001a2064061868b0f461d9400b835f22a9030e44188e480cb21d400b8019036a00341c188190d32156c7c84019802e0cd406180b30d223b8c3f087d10d0e1e6c00c83570c623c243ec90050f9d006600b91b70f8d0036032800d23f6136c31690df0031003603284db001a153400cc54f1095003603284db001a00649fd8dbd044203fc9454065802e0ca400b806504561f9c0eb831502a215441489025260d0a46032822b0fce0c5400b81d702a20a4416483890bfe04a402d80590d2645142f34291802e075c2a886910e2e0a44849471780b201546bf801700ae015419a93550f89054642b8851002e030c059805900ae0154006801905e6209c11082cf041635fc7098d93066a05443e24315802e1544059800d0d2218c431780a9260d08ae1158065062a1c5c348862710a51c5e2a2884c862b0c5403280170d221514194884c862b005c19480c301660bcc0068179014a019442b8827059e0c54423808d1bf10c56312885280cb005c19a80650fc21a2c3d086a7062a158c3ea43158fbe1a5431b80170d320e0c758859885631f7c2ad87c3059e240c8854065862a019400b814b0166016c02a8ee303ae163c7888429074e170c42188dd11ae1a2c78082b0862735dc1898da8862b005c02b80550e2d019600b812922260c5446e812b00ca15342ca838700ae01543de8d76862b444c00b805700aa0c5438bc12b1aee1ef41c39014862b236c38b8fcf0629) (ReplayFast.packedGroup 6 0xe461c8934b091644b21f7c12d05620c94302859d03b213dc17e8682871b06f451c4325995607649388c9c85630c942cf8319025a0ac432085e925f24e7c3dd8f391aa6353424891351a820abc2e6863d194e31fc3c086870e721e6c1f7874f071a1412158c325025a0e3c15886230d264c7c3dd438f80b61a621a5cc8518f23282192c319025a0764244854907b20c942b7852f0a5a438c6a78d4b071e0d2c32081a9208e354c8778ef1091a35346a0842d0e6e0fba192c32509ff190434a4489a1b20d2e2fe864f00b61a5a192c5fd0c9e016c34e4319a1a204b218bc00120e5088e000856322b2083e42a943680b707641b58367025a07c417e834b00b6083c6158339044613dc2e8877d25c64f141a642239846051c695420f8d0a07c402d81d906ce2dbc1a582fd06a204b454c86870f321c6c18b82230452083c613405b8696076417e836b06ce0d4409681f100b60c642e5864f0b4a3b24a1b81010d060bc427184f7268a46c46958d451aa63544399804f0c76122415380e30cc20de439388b1032a1b2218cc05b0d0a181202dc34b03b20bf41b38351025a016c5c38cad15760b541bb872d0e3e0c5c1118229194e083e32785a50d06179c30384f72915016e1a581d905fa04b40f8825100b62ae4107864f0b4a17ac7648683193e0bc459984f118ee0b2c1ec8d42841f2ae40ec8367170a0d2c17e836b06a2329411483170e520ce438f899b0e5a06fc8fb84ff1665016e096834b03b209441b383510672083c4ab8933131a0b541bb872d0e5e1c7c35383171f5a08a402d9369132d083e09681d904a20d9c1a8820f05aa0ddc396872f0e3e1a9c1928319170242e4a1b431986a204b418b83191ede08a409085d11912322c2b193688ba315bca35432586a20b541bb872f0d4e1cb438f81d906ce04b47d681bf16fa1ca47b7822918de0c9463944ff825a076431390bb23c205ac0b693fd146a044c63e420f800204b40ec82511b220bf455584ff05920b44533820f21760864109816d1fbe51e227fc1d906ce29dc1a8812d06ee1cb4397871f0d4e0c647b78fad02422abc55984f721f90dd63278ec8869707641b38351025a07c46148b8319520d2c1ba8cab0efa323455b82d506ee1cb438f8f6f067226621bac1f118520d4455b82d522850d2e65481f118520d4431b8ab705aa497217ac4b7266104b664a834b192e188417a812d191e07c461285d10e5a1d8427f82c90cf612ac384835106ea45947ff47098ba21cb40968c8f03e230941bc81bd1466351c64a834b192e188417a85d10e5a13fc164867b095604b464787091932481c7a7470983b20d9c5bf8369192a0d2c64b862120de31ec2fa85ef20723244558823b19260f648c286a9845234f22e8c34b192e0bd40ec879d0e3e1a1c64c86970bde0d441b38ab119263db45bf44ff992a0d2c64b81f1184a0ddc1a893f6869707c461282f50d2a0d2c64a81d905920b44596862704ba1b9434890010c3616ac23393348697076417a869706a21a542ad865f025a323c0f88c2506ee1cbc39886a70eca199c6388ddd262228ca17ac1f1184a32540ec86370c9e19046498c9705ea0d9c38442f58d3232543208c970c9e324c32b8637025a323c0f88c2503b21aa42e880b5034e06b41a5825d09fe2cb417a91c905a234c40de8a3286970d2c0ec46a9992a076430890a88ba304b49338699192a190464b864f192618dc0f88c2503b21aa412e8b2d24221e343b785d1044613fc341851d064e1c2227fc4ff03b11aa664a8641192e193c649863703e230940ec834709ff0c0c384412d992a0764148812d0ad24122148c369047b195c34b412d83e2309427f8c97025a0a4411e80010c6e06d464a81d9116e0914596825d20023e6484e4245848a1c1a096c4ff000207c46128c97192a189c59682d1113e076435487ad0d2a1a5c643856b06a20d9c0668b7f019e04b2354cc950c46193c300429189fe325c1488c99047a32543278c930c6e1c5c19986a913211c5e0f88c250e132dfc55886d385aa1e2491f46a983e230949278a33037234e211ec00109fe325c44f87ad0d2a1a5c2b580cd019e07641b38b7f06a2321c0f88c25047a04b60f88c25113a22641bb872d0e5e1c7c3538319062e1994333812d055e12243648ab10e4e08a431e44ff80020a4464c81f1184a325444f81d90c8218849fb85ef15620d441b3836b19262dfc06682291af60c5c164904c852300040f88c25192a227c0ec8291192e190431093f706a20dac0668d7b0592450a148c00103e2309464a889f03b21a1c3d28733052218dc34a869703660d44066837705920b44596862704ba4004372861b01360cee2d59334852307c4612910b047b0b5455841f1800207641af91e9047a07c42b1856b0ad2325419b8c990d2e4fdc31b8657192e033488581df0e6907c60f8833719323254647823d0ab607641af869727ee18dc64b910b0d0e0b243d183890eca490a0f8c33703b20d7c0f893f70522188c8fa85fc852308f40ec835f052107c6000823d0aea15cc2b7855b03b20d7c8f48c9b067607c46558f91036a0e247b18604867708f42b785750ab607641af8f890d2e32a431b84ff195607c619d8331133232345c1814703e113fe18d90a522150c6e7c88c9a85630764311829185621a4211ece7703b107c60958d2a83b3))) (q (q (ReplayFast.packedGroup 6 0x179633e85e50a510d3e3cc883b01990c0e18183671f420c9c2b5810302860d3c01191a8910f22543cc8886916f0c0c45b834891730c0c8718367116f040c19348b386ce469a458c16928dd22be32c80cc915b13e4404472785fa4fc485d81670e4d22ae21f861691534b8c291485d90ba028c43946538a9e4d1a328c6510ca6033231dc63b2129229e898826a871b1904310838d27ed228e55a8370914333fc8a5489f8af6506244ec64127ee1a540d98371057a0cea44dc2ed1ed520062a688009133128ca0f4801912a200244bc0470f2520064718800912b15ac9d24893a3165004930438d871a0cea446d1510d2d221e9c380cc9107151c7c2484185a2210490848818a1e08ac27a84f30432084c014487f816e3c8243ec64f0d3921e605c80c903c121d62bb80cc90e71554868850b09ea02ca025c04b1aca112c2288d6286c30d846d187e290df3b1c7c5886b8ad61a62432c5771c3902ce059818e90bb1554868850b0a2213d427983dd10ba011405948639d8e4d9c7c5484b8caa212a3d7c3a722491d9e70480cd03923fb438b43bf8aaa028c0c781671c124fc42298213077d12162aa816b0ece12148a787ae90c3155406091250d76011c8c3485f86da3efa42ed21907b9215ea0c93010d31215632e869c90a703a417b485182064baa426c055064d067633e868128c504d60ce80fd0269212e40681c9232a0332423c1ab23d920864108694908b3e24301484382e2501422947fda71a1ff241fc35f23d20e2489181c704fa1a5a41ec35f242639da41dc1df0b3520ce3dc8171061644ea418c5631ced1c5e2a88716905f082c8a582cb19fd20b683486ca8003000499748298002389a413c00128f1209600092fa9047000471a48218002215240ec00125fd0c1600083049037000489044a58002129240cc0012455205e0009126902b000465f481180025022406c0012321116600084589013000493a48078002434a401c001258d2006000938a8fff000481a47fd80024b0a3fdc00127a51fe600090f48feb00049e547f380024ae21dfc001077d1fc600093ae8fdf00048f747ed80023faa3f4c00127411f9e0008e648fcb00048cb42e180020b823f1c001262d1f86000931c84fb000413e47df800247aa184c00106111f760008eb6872b00041ca47db800248e23ecc00125750c1e0008306898b000426247d5800247ca3e9c00125591f46000919a8f9f000493544c38002130a22fc00108bd1f3600091728f9700048bf47c78002441a3e2c00122211f0e0008dd48f83000447047bd800242720e4c00103911ede0008fee8f3f00047f8479d80023c2a066c00101991e660008ef880530004014479380023bd2372c6410dca097433f9047069a3b3434a4791876a39e23c0c0010f011e26320825d06761a523c2c36720a91e062b390550f5a0dac13e84e124651dfe00082fd271a159c82a88e306d647cc91991108edf1d949a1476188a60a24863833c8eaf06f4383473985aa3eb239bc2fd0e6b0dac7598698841f0004107472f8b564892394c3b513191c9e18b86e48e371c1c77981b5284d1c5e000925283073c9c82581828a7f3e6c2218529004a050221bc0010c5619046e88e590a7e10dca19825711c23daca1844378c56190421b8e59040a1c2615e93f68d93180c31ed4570b4a18ee79c85e68bfb152c86c453f8002032c05c80c9286114ce19093388a2f158c2c944c1800238a48cb4315876a433c3af878b062912363158f70891719fc17f93f71eae4be2244c001229a0ba431586410cf61364263931727ed10b6136935b057a1a5a1f7c5a526190e3e3129378871b0af4102829126990cee823833b25f10c6e7c486470b4a0c6c0d443258c4216940d493650e461104013902e86371c8c14881fe86330a4434142b180462d0a148d2d529024122111c72303fd083e2b388550f5907c6056916f00863eea09bc30b026e51c20ecc1d906864cea0ecc625086e1a4c30d412da16e1e7c33e822280b70ed46a5400583b204b4002805b03e21a5c34c856311ce42a436d852f23f60d120f8c1f1000a30a41a8820f19360764096805b11ce28e40de83790e621d9414894590d290a460ec8005041e326c1b38b8306a204b402d875503e230a4349864719460a4451c81bd0e5208a455b4291a0724a22107c001000a22b409685630a8a083a02dc12d03b2016c14886990d2e0bf441686db0f72454a148c00500b61a5c0ec8ae122a100160ec8005052204b41588641273e4fdc34a85ef06ce43bc11d90d90a5a354c6a68d4f1a8217341c842b1871e04b40ec82fd00b6492c1a483470d2e4d8c1a242238a9210dc9ec90770a7d06de2a28222800b0ac46558319190207c461488a7115604b41928005194617a4323918b1f123274a1b855b06a2326c850868706363d3c6a9872d0f3606dc1bb874f054e21dc2604005864a0ac46558319190207c4614812d07de156c2b18c9b000a32748508dbd0ec2152c9888a38800b001463a8f9120720e321f7c2b1195607c461481d91f422e0c34587a10dfe0fbc64e82fd08a6432c1048b31247a2ada1f7d27103b10c961588cab025a076419286050b9616741f78c8d071e156c216851707ca0e446a785330a6e07fc36d442d87de04b41c785730c0a172c0ec8693085a0e446a785370db510b66a682fd283d) (ReplayFast.packedGroup 6 0x15448a086870f36324404e944503a2424c3a78861018a065c43b8c12832f0c2c64840c5818a2fd204ec197013a0876343879b0e9e204204ec197043a1a1c66088bf0f461d945f3809d19110876343879b0e9e065c10e88771a15087634387a30eca3ea447b8c13013a340a0cbc197043a205c6728cb1054e33cc25b923715a50a9e6de854b19bd087634387a30eca08744678ce519be02745fa421d8d0e1e6c10e8c13090a340a10ec76d0f5e16ca0cbc21d032e1544448820e832f324410e8f7518823574634888f111605e40a58c590d0e1e843d186a70eca065c61a86330abd065e25b93ff26861d643338493054e065c373421d9922312410e8c590f4e312410e8c59022230d4624821d18b2324462f88611f52310210ecd5d18d2223c448888b02f232440a586870f421e8c35387650aba30d43198557014637cc62083bf217a0f4410a821d000115769a184b70eb24ffc0cb86670aba0a9c3734d5d8c5a493c3168c590d0e357461a80a31ac237cc6204d61992e0efa6aec6870f361d3c9f58c411f52204462f4d4b82da1e742e39027259d1dfe10d8633061e1dfc33f8fa28eff086c402830f0fa619fc71741af8ace1dfc05d93a709b606ba3bfc5670efe50620d7d3ad24fa41542b38781203206bc95f85649a933afc2934d478b5e1f9a69ecf4b02da1fb43414d33a0761f049bb80cc8f4f074487444fd83a215448498d3303150316229816302ce0312243c03d02b90c2e0e885510316424c229830b09f90d5624380d506aa1e9a408c21b102134ee2ce88269a6f18bc1e0c30f0cfe0c0417f85c907820f54014433fa6b60cfc34b4d3597de3ea45f043a380fa209486d8827074600a2430c54d22be07444308191031632fc699c03d250934be85e919d0aa60f4410b821f0001217697b822b07ae1f4a3d3c3530f4d0efe9f183bf10b9204628283a7102134ae1cd8428902f205c402821b1022432c97b83d70fb132fea3d83cd042603fa656c62f237d32ae402821b27ca432c33f82ff0f9a4f82654d1f724b20dda652c1bb1649328e0dc8a52994326f425b89a4993f0ff49414c9d85363b8414e4c9b95163ea45444c978aae36f264acf8f03fa42a2649c54523f53246342833c991f18b405b82eb221e0a5a646cb4925622cea454c8a914ad322e6098fa917cd32269378d02990f154410743f395560fcc3ec48758af221d2358c14721e202d40d186b094a728b40df8a52902345dc40893e10cfe4f5a526ca4d1f2e388462a465ba2b2196a0e6c5450399226e315889a8e4f3644393436186be0d820c1c5570305243e7d99240860f0c1c8af890e9467457c519405983560162047c4d5011d32162a590c89903155406044338a9210ca23ec0f520ad01f6012929c80f701f403d433f867e524a092c4f323ad013e02781248133026423e47e98d021fa2415c04d105531fe2f493b686170c2c9ef4ad181ce2b4240cd3931031205e4028816902320144084a4d944e248c0df8a4c98f727f40dd8b74860f457c18348a9947e3ea452241afa0aa159c78c81af26651b1e2a484f70ade22a43634561a0f23e6c2b04a0b9db23af43308edc8a7b1a04505853c839307240c5499f87660ec44cf4c79a7ae494263bc09f009131d689e84f7101131c604c81c098df1a048eb8c6e90831e9439987a10d4e2102637cf5d0fb130ae8548c278db61a641a2c3450d2d30961b583690f89308ea29869897b3285c5fa811312ed0f361e687930d752f5e34794890d0513f60b180c585264ff204ec54b238643240da809d0b06156c06243b98b4e0fd41dc84fd26b92f5610b8a98947307442a89140921f05449b0821f147120362aa833d018251ec0eb9307121e1a449d88f408ac31584558465b8ac638a434a865b10192f4e0a284f50d752f461a8922d04f52f3653582d115392f2e2b39055070616625e4c7b90d052f1e0ef8bb79f7e0332338c67107112e1626484dd0fc613042b58fbf0f31182e82a860b0f592e0615191da96670bf45994b7f879a14425b7c6db2152058c21580cc96bf06bc34c4b438af21a5204ac219012a0a72599c7c105024ea2335c365038e45ec0d683890cd61a6a596c9dd011a2b1a586cdcf1aba38f22b8c5710ade5062254c3f109512aee1b59366957307dc54c4ab3879a0eec3ec4ab18ae213dc7be90a6955f009427c928295571a049ba4565836606bc29341cd839a159254cc2ff061d29de0de8fd49213151448448db91b60a5a51cc2170f2528d61eb83c3005128ce2aa92f70182142c27a879c9417158c9cd869890630d7c7b388311cee1a5c419c1ad106526660758fca932f21bc0b285632831259e3178f7092af13ec3ce490fa4f63f6c983490b90f21662484c67d0ac6464ca1b4907a77e416c34a4903a65240c4480c655088122de1b390c7226a22da47ec2e1262923ee021819091f30c8434c48f380da05723a5c36d0e9523c631892a891db04f42d048e7816e032c27445658aca165a472d13527d923861e5912491bf28a40dc81bd137923768fc8f7e91b73f2c14c48d99d1627422d0c79d0b421f6a46bc4d9098e0332181d0c7065e0c0a435c36f10d5234e7b092aa91a3009c00a82208a5313bc294457189ee15c2102c2050c35232e1b7836d0995232627886828997132c26f80cc918b501428048c382061b6a41dc9af0ff1)) (q (ReplayFast.packedGroup 6 0x31ca16fc7a71b41018e6d08ea908223ab2004c0db04860b7c0048062802f005c3734831866a20c42298bd89063218419b86070436171434885451062300a430c3370c0e18145ea821f0d7e0c3469d8c030e6a20f2420c8ff07bd20e61af8c2a902304bc729891b123e0ebc48e47f78d3234ec79747afa122090c3d3cea5081e3aa20f1c0b7018e078a3accd9105fa209a39fc4011b811c6e2ed8dc08ddb181c10d88d50d7a032c08e94648dcf367c6cc840d1b351b8e1ec8f2708e6458200bc017082610447504017802e3a9a36ec4071b8100ce0198dfe8daf0e0434d46bf865236443f546bd81ee41d2352c08d1b891626a0f85718946164a061c6950d2e0d94061455f86521f4c22987ea8187128c061455d8082124ea46830e874b0e943ec4485a1de447c34a4481a6724d0434c41558dba055220ac1a70d310efe023901686ff38a45c2859b28e60e0c5e343558fc2166a1a9c3b32492392a13cc3af082908be64193fe842b0fac20a415f8e8a0f8c3654001a1a242f48ce83d10aa618bc97b84810086000410a80a5017203ac2238f52818b30bc1da8c3a803300643fb801916f203145018ba7037a057c117868d0f4a1ccc3bf931b160908be00c8bad0d1a1e6c0888b6a82bf00645bc80c514062e9c0de8b9102be1a343d1876526864ac45d985f71705057e00c8bad17223ea45cc868b174208bc8c740c580321fdc00c8ba70d0e057c5c8835504f218bc05180c506a50d5600c8ba70d0e057c5c882790c66028c1df83539be62e620afc01902be2ecc5d38b79096e25820afc01902be2e8416dc8350ae1057e00c86870f361d3c0af8b8305b62e64904927285b700645cf815f17062e9c93986870f461d943d0873f20fa156c5d08f2323160e9c7758bb082bf0064343879b0eda057c5cc88e11ee644945d686812645057e00c86870f361d3c28283a702be134446082798daa2daa0afc01917223ea42fb8bac822f323c05391ce818b0f442a9908511824bdc79191ac806b2d8c5b48fa916c100660628117023a057c08b803504f20b6c178801906170b2c6a240198d0e1e943998ae315ea00640da870685b71a1c3d2873316b22d142b18a7319520b541a89045221509e66488035018a045c0af82790d0e1e843ba879b0e9e17a40d785f7000a0b6c9048ac71972404466742db95a6336c8088cec84f31a1c8689217168a2104682418196762cfc9048b3082bf057c08b811d0189057e01a815f022e03145158b2b186a023462885451b7a2a9463482f1059e34a405586d72625057e08b80c5023a324408b80350615045e01a82db018a0d4c249855d0d0e1e9439987a10dfe1e6c386811716922bac8fb83512152093c2298209247a09e468785e91a29045e17e8d2f0d0e1e9439984490d4a114c7a5815f022e085c10f820905fa364434387a50e661e8437f8485037a1c1c7ea8af50abe2b8a08bc6870f4a1ccc3d187650f361b8c41c89f7037a4c440c0837f119a162408b83548d4b291459f8a7715a5124e0628353006a31645e084931655157e31785491a95124e55286870f421bfc62885491b7a31a416786ed097230a42f68c650452114c104824686a700d416d83530926157634387a50e662c6450b8c0d037a3f545494493818a0d4c34387a50e661e6c386803505b615742498a5115d633048fb82cb011a2f42249c2fd1b221a1c3d287330f421bfc3cd86e327f2114c10482171e9612140af84928abb1a1c3d18765169227dc59d81bd191a4d0c00285f716b1124e0de81811faa2cb2242c9dd149248f469d8a5a86a72f0401a8b2b186a31640628aa50d0e1e6c628874f06a631049049223185217dc634435388a613c479183c31c190b6e01a86d5018a0b6c34387a10dfe0d4c64b85571526357c69b8209043e085c58c923d1832300c1868d3a86a71a1c3d086a70daa300c58c8c0d17ce152c6de819718390b6e01a86d51781065e25b8ef2818b00d40cb82db018a304c5a886870f4a1ccc3d086a71a060d4c9fd871b1a3d0d4e68185450d22158c5a886870f421bfc31a918b08a6346c104923d15e1031601a80c4861728e427e42db832e1a1c3d28733006a0b6c0628a5716a2342c0de8fd515e1031693880c485b700d436a8c13006a1b54062c6870f36439458c820b152500d6062877f018a18cc77e803481ab021c04ec083229100d604e8197006a285c60681bd110900d60cb80c5013a0c2c343879b006a044468540358d0e1e94399879b0dc606f4851837f119a0d441a986db02be060401a84530412035416a811115e10356224826f01aa024c35e86a50d6e1a1c3d187650f421bfc16d85891f221afc028804d04910c2e9388a56832f2f049388c5e818b065c0628455054f08745fa40c58d0e1e6c0628cc902222f9a062c0c50d0e1e6c0cb87a50e661db418582a7090a1514649869108a60824144868921522bc498c8d1e890b337c6df8d0286172fd46df8c12854f027406281970d0e1e6c15387a30eca1d3c371845304121a246858ce9037a1624466850508a20d4490f8180854f1db451f8a571b7e29120cbc8170d0e1e6c8688c031a060446229820921c9031606284551781031661a8c5f1f52310444886870f361db45e093f108a60bf41098f950f2645a204ecf09018a324404e944517ce05ac65e40c5813a044404e8c9103a2) (q (ReplayFast.packedGroup 6 0x18d21e1c3370c0e0f5c2e383c30abd23fe03888ff0d7e0cdc30391bf0d1e217247fc6bf066e01c430388f7843e2112470c4111c0520c641889c109662682461cf39223e1eea45ac1fd05864ca2422c7930a1920c625884b9134d02966d78d6708a236da038c071014a0b5c4188335280601dc54c92db061e114c05b867f04ca4be2418c0a500e20cd4a018041066e3eec30346c99dda335c67a92911a31037e7548ea5081a3ab2052c071014a1b24418833701bd1b2619a86c9153220c41c48533065219244678453202a24ba418c071014a1b2454c833705d219bc376845325d91b2605280710d920cdc1c380df8c824364310867b01ea3c5406f88610f76180a364c0a500e2190419a8071014a0cdc41883890a6640547cf90d90c420dcc376867b03ee1b2410d821f0b8e1eec875888f08b62042364c6210d9120c619a8071014a0cdc86c866f0cf20e04376911d095a05ec36d9015108a1eec79c85310eb337044c846eda5024ca430140df8c4218fc0d488610cf50296052845300e20cdc3038605074202947dd862301be4354376829d0e7f193c1f746ed814a01c419b86071f76188c1c08691272e1a6206fc071066e181c31194570c09029605286c30436037c1c18c2a81bf01c436183370c0a0e8406f800487433ce42ed87ba81bf029419a817b066e0ca464a86c30b8a171c0388dc10dda037a0bdc5331185037e6e083370c0a0cd417e837301be0e24348834320620e84298845b2825037e80a8e5301be1ebc20789111cfa05ec72b40dfa02a064c6bb8da71b1a35f407e803b01be05ec7ce46c3866e181a0f6c6190c36022418b40a580e207b419b86070c0a085c10d8383014a3efc13243a1a0624ca41d0915283db01c40f683370c0e18145ea821b07123d5c05241ed80e2447419b81ec8ae308a458641ed8c0e1814052c64f265101c641881ed066a029403892db153201dc1878453016a0bb4076908104d604bc74589e485cb3a2c53940a583da114c1728759066a07b454c8329106209ac1c38571119e00145398e8b01ce02ac05293fb000e00540228f450e7d15c611c82350bbe17a406381e3000a22449fd88be85cb1d640f68a99106215c417e91b705ca0e0413383468c933f3488283888ae315c40f68a99065220c432486290bd208e445a867b070a1b0c54388cf919e477c6ca82431d1d233e74f94991d0d1b0e54c823900c61b0c8ef8a92916b20c4445c66f0f8b0e0434b46c39b2a3a642088e968c9315c419b875903da2a6419488310c0600143618389220a1f141ec862b0d2219ec239864901f20d823e2c33510620e2429983731b823ce42ed867b0d1e18ac3d38401033a009400a8dad015a405440847a78946417a361c3370c061e9c4184571906219e41c4835f0ae207b419a8a99106219e41c485330ce61d641358e6125b23a2c1879015273604bc48942cd8cf20b344a28229125915c60f68453066a20c433c83890a661d640f68a9904d61f143618571002a4e6c4479015025e3a2c48947c5866e180c0f68329153220c433c8389220a19b4a1f81ed061d1d6619a81ed153220c497e862d25b61d648fd87c520a6114c9ad47c5910a3c543e24759906207b454c92bd06be1d220f6c335280607b22b8d02b092e101c2f48fc0870b17a488f41ed83da0cd4418888b061a22d41c2868f0c5218ac7e083d90dc610042b88f44870b22d41c288cf066e180c2e3875910611da646a82430ed123560a78e1a919f20c445a83850cf60c3444585e90bb6454ca028fc10a023dc4460c005117f0f646e048b583da0e0c19a88310ce619b407a8840912319cc442488b870a07b419a88310436084c10c862d066e180c348888b20a6176c18690330dc5222e78a87d7110a078c8b081a125ca09b2442cf151f550e160f6833510620bb41c286750cde2106788869a8f8b11bc8fc47a787023e220f6c88507120d7c0f64009805e0d74151800886bb4dbc76241ed906222141c48335066e1afc1868f9f0a6640541ad8f4906e607b40088015008e010c10f8603000a172c1668dc11e72100423c80c902de2042166c65f0cda409c81587a705be00b46c68da71aee36946dd8db5032a0b320f6c831066a0cdc35f830d110a0e247cf8533202a0d6c42081ed06ba180c31487598cf6447c371cdc100090d76420888b000a02940568dc10bb6226a0f6c831066a0cdc35f830d110a0e247cf8533202a0d6c420865f06e6223c00281ed0bd24d6416f802d1b1a369c6d78d771ace22d401d819502fe03f47ce41ed90620cd419b888f0d7e0c3444283891f3e14cc80a835b10823d2432f837304423f040f6902b05be00b46c68da71ace38046d2435b8712086c10982190c061b8c1ad838906ba0864109821b1122414c32485d522a61f143ac8ef701f20a1c1a6489187120d743168373111e235c3a683d910211b8e316800525ae1b8c14c888f1b82176c829488f800e3eda442c335066e0c34194883105d20e0437a82e50cde19e49e190a9111e004400a8047043e051400290151b822214200488f911e40549a0869a911f210444580051b8243bc34d488b908217a400294051b82507c442c0c902de04bc495891f215e248a430c45b260900ce4308da0805b42441518009005a00ca430cea508263ab2227c44f147d21062e388408f4f116c7d746e78452) (ReplayFast.packedGroup 6 0x1bac07e82a1029a3e72150cd851b0e36246c782a11b051bae6b98d711aea35e41508d6e8daf276c4ec943d13ad1b3e30384ef0a1e1a3c30191530cf63cec1c48221111e0a641af92d68d6728dc3448a3a86271dec6aa840f1ba502966d080a5062627fc4ac8113171100260c080330d66053c00446b3814a0c4c53c46b18d62030c18686bf066e00b4359821f042e167c31186cd0c0a1a449cf85588d9b397445680288d67180c30381a90b4a39546e146b181860c3401684ef28461ac208dc0fd02351ac6061802d0c7f0c3431f8c79218518fe88090c2878316948c440c387820cd419b8329005a18fc302830f1556176c06187ad005918fe2f48629228a17241878aab27663c3c33d43c1866e0f0430345c387064152285c6210c7e19ea26cd27d0c050f0601683370c0649f4061c0c309b218bc35f83c089b30ca4016830f066a0cdc0618aab09b2181c315869108d24ecc33d44d9866e181c19b80c30d7e136401643df804a0f7a26cc62b0c060014258871b0cf512c626c87fc8753201c42e41a7834e12c425c8ac8834f2bb42598ac081870c3c17f830108a60cd419b8329005a142c1d485c303c63d1480580c32666233c2ad81a70f7a23c41328e8b14de29a453a920114cd170e0168337066a0c3c18083890a571a041c18fbd0a564ccc80a88cf0ab6250c49a893d240224ca1d4c3d90b86030c1c488cf1e8a402c2bf87ab1b5e3b647658e2d1d4a03740a783a88b870f64340837307064e6c2958e53119e15fa285c329005a0c3c19a8aab05fe0c0433f868108a61afc19b90d10a1614340ba87230d1e201c70883930186011414e82bf04d6170c1c48f45080619467c486068b870e0c467812f11b11426284841b8d1e1722174c0f90ff900b60168071066a500c03a807705ae114c00881d301de0876a348388805b0cdc01641819c7244346bb411984da0f649a989af1902225c285402d80e200b43038ffb023104a66d38ec508223b0208cc129005a181c2e18071066a28cc92786051e9a04640c08071066a0ca40a286bf0f4d0606389899d043a263a08cc071066a0ca40168607146604a47a681450b86493c27185c70d7e05e42298031202a06041c38ad111e100c61b988311b6e38e474c803101fa046436686cf0dd61acc38a841b1cfe0e1c76241819e9a05141ed86050c0e171c2e19015038e0e1c0e98ad105d209ac74581810d1a2d6a0c0c79b0e9e0602174c3a10ca20fba094c335065201c41748ffb05d200b430286bf00e204a493d86d70d6239d434887130b8a0c3c18081450f4f40540e3838303a63efc45786968d631b5c01686050d7e01c4094927b05d21a3c8df821b043e085c18686b10e2640541c186970cb21fda389c98d133626744c989332446252a36bc2e9005a1814038812924f605e41b98dc10bb6177c01986d70d2217141878301028a1c4c1c186968e2740544188ed91b6e38e474c8e7f007609047c146d78c0a37042ed868f237e0c341c2d263283d04a61748071005a1b5c0948499023a0e1236bc071005a138c2ab900d05d10e1627380eb260d0ba6016860684db15542ab83d8805b00b4038826d1b7a0ba464088910a150ba66de802d207a0f62136c02d00e21a3c2aa854b0aae0f6c1ec838504360ba497e92df107e458c474826c870b01c42aa802d0aae0f642e38071005a0ca4445868f0aaa152c2ab83db07b217a41c285bb25be19ec41f929918050e162dd82391fb619e4786883f119e4b047458a62805b0e140168dbd23f6409c46887a700090e1601680710cbe0dcc0a883371b7a1a4481386750cd218ac00280db9b82180c2e585df119e00cc2bf8e931b5e3b7475e91a3055e036c38942cd830a4052016c0710f8a1f5c10d8329043e085c2f485570d1e0cd43588005005a0e149ac90ef0dae19ea016c5e90de6155c2a58dc10cda19e486b883f005a0e0c798869a805b370433c866d05be197c1b99015071251a40168f57004a36946b38da7265209cc16647d78d1e39823e2c7c500e2152c2aa8337061a180c3eb80051b82175c2ed868320d2414c46247d780e2155c2a886790cda0cdc30187c50a961a3c430891b0426086441f894522460e2427287d7019609b414c49458aa2155c34792d7251a524248dc5570aa247e42a5940521ae375c47bc3831f11218644986028f8b0cdc038868f0c0600141f48dc10bb61f1433d43e9861e19fc3408453066e180c2a885570a9619b433c91f921f60fa40ff8187224621821f4c5510aae15541b985df2822233c0e9857f1ca5061e33f86810d7e1fa40ff818707110f0e299810c818719240f1823480e31afc03883e90786030a448c4f3008e141e84183dc8787085c2e388f681870fa418683c30d7e0cdc03880c30a0e47ec03883c307d2030c84191008a0f011c30185530a0e4cfc22f40c380e20cdc301851107d201c42a6850d078619f4061455f825e24aa061cf890c8e030c7cf85e687d3157c48d807122ee1afc51a807122b6142c19b8603078601c4841891b066a0ca4347854d061e19fc1f489a1128a4ecc06143e987d222424d0cfcd12c30b0c33d49458c8e179a448c66d23f2179c44886488f4f37043d384009237124c03843c387860cdc48d82170c0d246e1e1855f804e004c2af46718fc619c247fc99b131a12dc4c943c380e20f0c47f43d78c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d632793691fc61a5a328cde1180a2c4c5dd8a110eae2ff22ebcbff17da3ea45ef45cf8ade17445af94188b87011421a438d8c820e3434a457f9f52283408989688ac32fa47d48bf68abf06e44f8452b837e06e452a4529818e099c9d4450f83720912285c2d11a61139e0f0859887534a9c1d444d987f62aaa115cab30455030634780c087830fec55583c08097012c0a78aac87c70f8c80e861684e309c40a78d58899f139c24a44139cf239fc2098d8c89631b241c98ed8806300c46b344a5931e1ca44ca4495a8e607842cd4491a0d23cf49264435816602a405a8f8a87ff173c87385b4838f16ac72d81c68723353c1c88d4c87d33acc9d343a99bf63b4c76893911b510e567ec829687270e4c67583af076633321c9c3b1076632d21aecfbb0c460e5415f43078a8a3ed217cc4cf0c4a3caa174c40908510b76343879b21ca2ffa163c65524d908762b7877d104a150c21f860f1005071e21a904e83531794366402d87f216943784009801200b419b83352806010403b82d700ea02dc05a80ed01de03c4229830f0026004400a86810cfe0874840818704ca071c0d486290b9106a600286030c8e226c99b850d1d1604bc0d489ea838f0cd4004940308a601d40098077016e0b5c077830f0d02061c13280b501da004410e9081002a03c405c80410d7e0cdc36183a91f7632b42218e8b025e27ac4f481a99dae27b20c3c295053a189c9e04177a0d2149207bc96b0376283a061d037055d0126271857f034e3b62018c8e11c0900ae1ae8da6801300ac0048ffb005600242ab903d0d8500ae01683350d7e0024061804900560e1c1948f751e9a0ba4229830f15563844022930f234a05dc7c581ad266500ae01683370d7e002402480c305ba00c435e927b005500c610d93b4805700b41948337066a1afc0048049070e030c16e84e302f200ac347819103160be497188fb202a00c4389402b805619fc18685c8805700ac18740db8b36165407b86770932139a061c0c30093012406d86bf005a0ba402480db00121afc19a8329005a0c1c7a68453061e2aac1c98e11008a0874805933325a600b419a800901b60c1c19486bf00920c3c7a6845315563844022821d03a60e0c0e383ff176d012606d8009066a0ca4016804903ae15447e2924f031639d442386230352061c93d41a988a60c3c2b090fa8093036c0d486bf066e00b4024830d0057087c10b802b0c09012606d8009066e0cd40d486bf065200b47dd8453061e1814340830105fe31fc55588a70bbe0ffc1fe83e7005201242958389058e071c3de41a98d7e00b46de87d7061a02b206dc0090232036a0c3d0d7260d036e01680091eea0cdc0c3927b0d7e0dcc30186070a16197c0d491230712071c37185df07fe176c0668b6f20a60b1c00292e701b506a619b86070cbe061c301850b005a00247ba927b06e60e0c37185db0cf6414c34786d5000a036c186940511f6062c63a8ec6830f00b400486bf190e002435f8337065200b40c39123071240a495b8e890a4e402c011801106021b3430141878706124427191f900120cdc01690270c0619b4339854b0352061ca0885d701d60fa41868e5d031251a43a68dd687d300241f484e2830f0e0c0048335065200b40c3830f1f1e179c8f28e8925c64cf40c4449189c6002419a8329005a12546b590270a96110439180252505113e80a855e85d30c342e0807a85bb0bb43fe40098d7e00b4004830d015a0b7213bc79b0f421c3437f824705d209dc22742e9965e08a457e400980120ca418782dd07020cd419b802d15560ba430285db0d2d0ba655583010bd20ba41c9905925a603240a0933285d319d473042dd8012030e1c083370ca2180a004c02d0d7e030c1868009015b16f403dc683244a255a004c3370c0e180c47b83370c0e002419a862b0d22180c061830d005a0e24056867b00f6176c34984fb1f7a149a056c3370c0e002435f84b1005902ae2cf86230949002600480ab0b8600b2055c02d0d7e030c18680ab043e085c10d80ad0056002419b860505ba0ba2227c6e716f90b7630284e10ff90abe2d286cc81570024016833709b2181a052c21700571674366400981860c3419a802d0056078c7a287ab05ba00242de85c5055e1a42004c0c305ba0c3435f8335066e0ca401686030c0e197c00482130432414c2ea86cc80130f6438c838306e65014055900b014a0014019800904860d7216ec30d005a13bc16e835b8b7a1a0a16ec02d09de0c3419b86030c0e3ddc03dc68f22a619ea015c0c3061a1afc19b802d0056087c10b85bd00f61b343028dbd055f4bc42ac42a18452249203dc0c3005616f41869189005900ae35880c3061a082435f8335066e0ca401683730c06181c32f83891f1e00ac1ec82a104de084c10c862d06b647ec36690150ab217542eb8e8925c619ec296933d256e394c097807b019e15fc35982df0f5e01446dd8d7d1b4e36c46c682af09220b72150c3d91f1e50144688fbd202a3f7440881ab02e213dca359133250500ae061830d0d7e00ac0c9d33f107500ae01684ef0652030c19b860707123e3c30186b1061a0cd41b98f230a1e1a3c964918922a6175c33d91f90d9e0044015804304323ef40b88f490a52156c95b8005019e0c4c0c986d700c2248c20b943d1239064e0c982a11b3236742278d5a8543) (ReplayFast.packedGroup 6 0x10dc31388f50a8e00d47d48a0d0a8e0ef43438fa90f361e8c3d28be10eca1ccc0898395066a0f2c5dc40358036122c26a825b086e0ef401a820115162fcc1148d408a8f0ef45f88c09142a1a2c3cd87a30f4a044c3b28733072a0cd41e58bbe877b17dc03885472195096e00d84d504b617fa1cac973200a25a212dc627100a086c2cf86eb1f7618141e783bd072a1f6412d882681ef2f6c5fb8bef01ee4d0a26ac4d50db1145e31386eb01c9135626a848b0036189c8fd86410ab2122437f860309a2145a37fc21b0f7611847dd46d980361b642ff86eb843651847dd46d98916135400d862701c913a6402821b1f7613a430244d589aa301a2a3c67f0dae095c97c44d589aa23ac24585d68a2f19ec284c2e30dad135600d88eb100a086c2cf8fbb0dd6095c12d84d5001213a61e783bd0fa5135610d8fbb100a432c18086d70f9a1812245c01b0c4e4784603801b102e135400487eb091617fa26ac62721be2a345fe86870f4a1ccc3d18765177628440de83cb10ba3012245d3f70c820d761b183650996414a00dc35d0036307a1aec35d00362a4c609915d163108ae83d85470455006e00d835d091617fa1aec01b061a006c26a835d09d20cd45ec44e980360c0426a800905fe1fac3e6867f0d02142226ac01b061a006c44a835d86020bfc33f868109163eec1ae83cf0c0912ee22087ba870f2c6460e8c0d24462f9a0cbc7ed104d006e00d8335112a006c19a84bb032e0e1c21fc6410d7a4362100c23903fa080497c443d95362a8c7d48a9c87974c440de855b10f60de21c3c393208d065e0cb85fe85570b4453141f185aa0b3c58541978036065c19a8894832f12ec0cb94611bc9065e00d84bb036e0cd40f88605032e2a5c50d82f1070e1bcc5e28c2105aa0aac36c84b717d50e1e178843e85572d345d58d13079633120cbc01b097606dc30281f1066a0bc40a5843d0d0e1e843538197087e08241c385c705550e1e50f8a2d144a488c4f342ab8d0e1e8435381970dfe0bc41c382d5246e34a412682ab1a8510fe45a843e832f275c4ef89d913a2065c4ea443d803612ec0db843d0c0910fe7dd8425119d10f60f8843f0c46167c2118fbb10221a4421e853109d203d4097443f8c464e4c2cf920b1f762044348839b087e14c43ce946f02b210a2263c5450a2d12ee00d83350976131c26a88ab1062225600c8c1e906318ac320860309a219ec9748fa50f6f15ec34a44d580360cd425d84c709aa006460344d58c4219041c684d50cf6180c8a3905d27ed131e25d801b180618a419a8641098e167c7dd93290f763c3484d867b225209947d2907f004605240ae44bb980e006c19a865100360cd425d8c0517761a1c3d287330f421a9c58987071de606d42558ede8977006c19a80190976175c35d854d0cfa0a442888895061e44040239419091e08842b4861f003e20c225dc01b09761eda445c651180d1ede60383350ca1165e2e3850c8977300c187811d0b3e188c233c31910210f2e114808d1bd90e1e5028a5d13f248f44ef41e382b63c5421441cd9cd6345a00dc46707960cf4004830f21a222ec44788d1003612349d581cd07363ebc221888b085107367ee90d108ce0cf400481cd0036223ca0288a90b2e078c2a086970d2a0e0c25d812e83c71a3c0f1812f274605bc1b2869a83c70e1c1c181e30cf61edc34d48a991a24eac7ee9405001219b49df866f08523cb41c4836502de04bc2cbc8a914c107362b1854509b6165c0e681df070609f434d401b8036436432088af11b31af482348afa23644741b188ae917717fc23383cb061e087c10b85bd104d22be0f183889123087c10b859f104d119e3f5833c87970c3c1e5889108cd22b66918bb514c215c457b4891867a0024448940511a2140443088ab207a300c268904707361184173842891570e346014891867a223e2fb800888cf0f2c19e830f111e21846038209067a0b74004821f115618bc3488c0518061a1c3d086a7078e40c4994839b08b6119c31b84291e5a01bc05a8173025e22444f748ab8ab222ec601488f8bfe300c19e811d061e085c44786572236225e48186392061224633282cf1519223e3119329223644747ab80b70d363c441c443cb9806472c1c683cb0bfd222e05c901a910f0e0c797869887970cf40048819079614321abc357268521868b1911a898f167c263485d85aa3aea263c38d098e4be484d911a907f131423c483ba0aa43340d58f188b8702cc2e1921a8a57193c9c093690d2e095c2954709898a3cd21eac62f0cfe1f641ea85c887271f5c38486d686970e4c1a546d78c821b5c9fb44b187b2001427184b09063195c44348118c3a185c32b911a900f3e6c55847f789f63d92295c56b06e1142e295850a8e2b414438a47d79e0a3e4c34b47c786e2223220dc41b25411f1625b86d8847b09947ab823c8f4f3d5c3da86968e9b0a4430f4729857a186430d85ab08811c6e27d851d0e2b3ef434c471382e606ac0d686988e1b15d4965443b8876195430b46eb8c4e0e5430e8619002a2402373c6970daf410434a46cf906223fa364cd67029e3732001c39900051b0ea1a80c9288d1afe0f68087062e22ac01446bd8a5a1a52359c36b0f8d131e32084d5098e4fdc4c186948d634cd434a4677862e00a431c86170c3a195c132455f837e157a2b0c5611829)) (q (ReplayFast.packedGroup 6 0x1ce6018073003600b45198365151a00242fb83c1180a1a1c3cd87a10e9e1a9c28283a71f76218499486370cca198c1678b15096e2c3a1e0cb1117b62fdc9118bee86cb32ac00440738036493c3118c02805b300c039802d00350bb664d8a9080e7301c00d80192096006400d80730b4a193c33a85e70e4621b48fa9457057a0dc4347884680e717fc00c84e905e222d45468c05162648a4600924716c900b681c889c8037006c17683350b9e300c01686d727ee01cc15e928085db00b400d938d05da13dc2b7939f23161a641e08009091a0d942fb94410a7e150a1e0c01b0b9e0bb619e87eb067a0024016801b0ffa0bb426f8c03074318844344381957210b2039c02d0c421b5c9fb864100e60adc15e93290cf6134430141c78452213c8a540c3a26210b2039c38d0dae4fdc32081df23f500b60168335003600b400481c700e61b1c26c8c0307f6193c31283ef27e616b4061422b86c63efa0ffc06d0851071e2ff807312ce300c016800900e60f1c4b3801b0fd601c4390859f0a2e3eec0e3821f0fb201ea039c02d0012006c0ff8e5100e6301a10ed3ab061d03de2d2864f271e4e0a039c02d00e6087419a8561043a006c01681ff00e600241fd838104561a2c3d187650afe03da1c0c56700e2216c293421d803600b40ff8009066a0f046968c0283ff17fc039c02d001217b400d802d00e61fac0ff821d180613dc2b7877d0d320b1432e8ee709424db210ec0090c46167c348855909ee15bc341869905fe0c049cd821d0f9a087c7dd41ffa18a0022039d0551b4601c682a83650f5a0b140048799179500b600d802d03fe01cc610801b005a01c4099862f0b3a01cc00c864f0cea515c99485e707021a3415e83710f3602d43a782f70742446c7dd83a71e3a14144678ad480e300b400d807103ff0f2c44a4071805a006c44a859d0c9e19d43dd80710bcd01ce016801b03fe01cc60f83cb8b4a193c33a938280e707fc60f802d0b3a07fc00d864f0cea17b499487bb0bce01c41c082bd06e202d417b83a100e62a5a0ffc02d003600642d2864f0cea179c9c185ed26521eec03881ff07020af41b880b505ee0e84039c2652236004c03988ce8743086c9f0846511e10e061fe864f1c7e169443e851b0d06200c10f83d483ff0064542864f0f5a17b434387a30eca2a3c4e98a87037a3d52038c3fd0c9e4cda016c071005a006427485fe805b00b4038c01b0b9e301a016c01b0b9e1944016801b1076301a016c01b20aa0d440168b1b152a2f0c3438fd123ed00b641d87ad0c6e2eec6008a8d0da62d9200dc01b005a01c48c58f890c8e47ec0d981df06e21fac10041df8c5a02dc17182bd11b60a64237867a80e301c40ef838103fe00b400d83a1183e1694313864f0c3204040fe84b10bce10745fc8c1700b62faa1d0c071003617b41aa8c1e870343440ffc071180d077e00d802d00e2088c60f4071803600b4038838103be4d240ff83948703006c01681df0c4e193ca2b86bd0d21077e60181df005a006c2d286270c9e18640fe863b0bce0fe434a89830d2d01c62f6807100320d563278355116a3a520efc02d00360e0400483a122b22e140ef43a1805a006c60182239dfe1694313864f26d2515c47a86972902088a1c0c52b003107fe016801b21a207fa115cc09142a2f8c4b9868b03761dbc3d141ff98061694313864f28ae18640fe863b0bce107479193e30e4500b60168335045607fc5ec41df8ac64c4c0ef84c086ff17b400441ff805a0024115801b0b4a193c9b486970ab606cc1b18027054e15ec0808335061621b4a4092210d0607fc210838106fe2a5a1c0c3cb06ff0e041aec30d119d0c2e132911b15310a9e32785a50915009e327869726d216943f580091c521f842b1825f004e0fd432485e6805b006c016839325022252016c895005a08ac00d82a70b4a193c33a85e706aa17b41fa841d07f2097c0808a9718420bc458e82cf1a862fe4a278bea84bf1694772823d04be4d440118500854f0bc400c85a50c9e19d42f382a706aa107c1ae8bc306162c6a1aecd451aa219846a943558742181a153ca9523621ccc5318a85151e1d5c4e9402d803622542d2864f0cea00b42f385ed074108ae1538c1f00360d5411542a7854e434460142a780360d74115c5a50c9e38fc153837f00121a5434b8365045615ec245c3f9093e4e3c2f3422b845623221e5ca8f13a613b4497437f80360dfc1c9928086ff006c32785a50cea179c153860707ea10741fc8f231dca2ae411e435d8a9a0d5400c80090fd60dfa1aac64f26d21a5c2b582a706aa0dc401685f1057a1bb21aac64f1c7e1a5c2a68e2900122e141aa402da6d215ac32794370d2e169433a83710c0e179c15e83f500590a9e31180358f760fbc2f68f38803700d460f83cb00360a9c1ae80350916223c2a3800884030cd4100454797ea304c60c8b6b1f521a1c5f387a109a21dd48298637247d0e566458bf4854f0e5401a801b06ba0a9c2ff44d597ea304c7488be6891700d454943cb806a22521dec2d5278d0e5601a8c1e86bb006c01a835d2816300a100c62d0012414c10084df10821d221aec01b102e17fa12dc7990b3500d600d86270916135447a825b1ba2190421b83bd27ee080401a8a1b182e30445fc8beb178a4014395875f079508061ae8008806b006c245825b09aa) (ReplayFast.packedGroup 6 0x9dc3dd8431073607fc6124231842e12443ce824f046109de9df824f83fe0b820edc01b0b8e114a006c01b001a076c115c3750261078e17e8d911ff208741cb845e83b7003400d845303b617a47c4918b0c8e238c05583251e91076e00d82fd0396501446880ab03ee123c00b81db0c0d005e17e80172111076e2d2864f0d064fcc280872316fe1a3ca2b41cb80360bf42ce82170d0607142f68354838b42242948ef6801b006c0e2800d0f1200643c48d06838b006c17e800d02d3432c2ff41318032341a01ac4b502620572006c0350036114c0b481c5006a0cf400d8d91100200320e2c1c50ab105a617e8dbd21b202ac7a581f7002f14a4421400d8396003400d84531fba1bcc1048035067a0bf40f18fa525d2076c7a5884302e2085c2fb8f4d22f2101c78f834706d21f5413d82c91932005c1278169011a08aa127cb5704522c22115c27f17461c3c1148751241233c20edc01b03c64ba422986f30c820d848dc941b09c2076c11584ad0686093c2fb87bb1e7209dc13dca3b140e0c6452f427786262c345c38229194d078e22982fd03c63d2c13d845305fa3d2c0fb8f4904ce14a442180b70c9a18a42fb8ff30cf63c5411541e383c643620e2c1cb00360bf40e28fa505d20d34055827702e10c66114801685d3006c6c8833d006a20040e28fa525d215ec22981f709fe45e20e2c01b08a60bf40e2834d04f74ea40558ef706b509de01289031a0d075e8fb837913f606f45a641c58036364419e80351002114c17e81f7038a3d2c1338529108602dc065864d0c5217dc97041c58036364422986210c824fdc130867b06d607120e5c00d0036114c7ee86f3041200d419e801921b219041b08261039615640f182c925d246e4a0d912909c208ac1a88343095a450c12781d70d0d093e46882e90c05075e3cd874f0bee230c0eb8a1d1442482450f41cb8036006401a864106c20984310800d08a60cf46c8880127ee0dac1a181cb03a600647ee86f304123ca49e484cb11ba180c2e386871446075e1898b0d1aaa090c13b41cb806a0064310801b27ee0d4432086870f4a1ccc0e58f810cf5072e320836127ee0dac13081ca801b2b9c00d8035067a006486c864103ae15640f182c906c2093c18c89d515362994046800d04f50d8699480aa86330b242298261283644a434387a50e6608ac1a8837684571b6c741815c83c71904310867b1af6133426d858b0dda1acc7ff41d78c8218846c8880127ee0dac1b481cb03a719ec97487b68397114c6c881c58996180c40c859681570bf41a693a9108500d600d845305fa17fc2de82170d0600d42948ef71e9500d600d8d9105fa17fc9fc8453042e16f434181c50f26171c2e28605067a039401a80ab02b907168788ebf069102ae036842707d2166417085692652098406640358396076c0f187230155009e2cf864106321eea00dc1c5006a009c9a481d7003600d4013833d03a61fac1868967280a0024115838704560d8432c83650d321f941c18c70870f0ee43868f3b05ce3cfc26187f90851074e00d802703ae0cf43f58009006a0ee411581d286cb15d429a8f5b01990d8634a86970ae614d47ad836083a7002418786810fb21c34932809f0792130c0e98479085e03320e2c335038a2252176cf3b20e1075e00d8027006a40e44b385fe838b00d41288026806b00d4013801b03ae0cd416d403583ae0cd444a801b03ae0cd41b2803482d32e541148cd2806b225400d80270a96075c86c83d5006a17fc30386750b4a07148818169029246f417085e708420bc417688cf06ba1a0c179837fa81e47fa179c5350d290bb61768a96806b006c0138169006a2f5417941698a9605a49ee42f38c46006c013854b21b2075c88181c5029246f417092cd0d7e1e7430283cf1f750b8632b86550199075e19e87eb0036009c0eb837f067a0bcc1c38659045617541ca830f0d02443c38682e1019a025c14a439584260864186882685e7006c01381d705e6152c8fd85fe870f152c34a86970ae61f8c1c193b086ff006c1b2c0270c4e46d2179c01b004e152c73a81d7804e006c17981d70ade4da41b241d785e6009c00d837f03ae0cf42a5800907961a420ebc37f0036009c2a582f321b2193ca1b90d103ae009c179864f286e006c1bf90d10a9643640bc833d06e61a542ad82ed070e0f0469a8fa90a322f721bfc2f306fe0cf201ac6230c9e00d2179c2f3183e0e5400d80270bfa17fa1cac2f30036009c2a586910c46307a179c01b004e0bcc1e385fd072a0f568688026878f0bcc2ff4387982a2f8c6049223162d0bce19e801b004e152c34882f3111e188c1c38a9286cb1d142b7880685e706dc01341d798422fac6088bf9062a305a039c07b061d009e0138c06805b455c0eb8725170a137426d84c90ce20d847e2869b0cae0bca013c01b004e155c8038c02804f00b40048365066a17c41b28073004e300c016800907f6219407b8aaf0881009e013802d06ca002460182a78c9e4da434b82a713050d9603985d700e600b400d855520de17fc316866b06ca02cc7c58151a3fe486c021815086cb50148bb402780e600b4004801b249e455c6438365078e08ac5c28e290e4a15ac3e88027079717c431a43c7803600b40398365078e15441e590d907290f2e60a8be91d222fda1e3c0730cbe17fa1b2c3351019))) (q (q (ReplayFast.packedGroup 6 0xbf426b8d9100e2159c19e802726be1e64612859902ae0fda013c00d0036364417e86ef0f5a083c2a7868f20aa0d0c302864f1e9642241ed91be801b006c17e800d21160d7c01391c9249600b441e924f050a3f12016c01b05fa0034013835f2496472441e801b05fa0034013835f2392422c0048d910aa200b47e2856905660d3a013c01b001a009c41c8eff05fa422c9a4833506be114c14083891e8a221a013c01b05fa00347a3908b06be3644086802704320a24140869107124df40a482010c9609f447e811b0ab214bc73b411b80363644006810d004e086417e908b05120a041af83891e5a05249be820104fa033c32588fd066a22147a380090be2111432f828704de43c40fe840b06e6140ca0581711e5e00949df81270752381c0cf83591b4e388c760802f0a2a046a093c3a902b63aac3b48db11b4e35dc6dc8135024e0d620adcabf0d92056c6db844d1b69056e0178e3711aa11345c08ec482930cd434882fd2116095412e835f1e8e36440a4815b0ab23d14807816d0a5e202442a415b8d22163473b4149a6fa437c8f0883c821b006c41c800d80360bf46c8800d021a0c3c0b5854b069a07e4a078827104a49e486d86151bba0e8a086c00d02924d240e8815b0032009c0ed8af7003636440a48219001a084c4128c950eb60bf419e81cd03a617c440481e30eaa00141a5941f02da04343e087af02b236ba0e9c01b04620da40a481cd0c5a47ec013833d03a60864109800d0eb60bf46c881e7069a05b4878852f0a6200a401a829905d61bdc599827d02ba3c7c26584a883cf07440ad801903a608c40a48027067a006c64a800d0eb60a1c1408343115a07fc0f34231829207348fd833d0036009c64a815b03a200343ad8d91215208c4140827d03ff006457b803d00da180a0e6c02703a2056c0e981db003636440a48219001a084c41282fd049e20240f1816d021a517400c82fd069a0a1c0ff8587039907fe5178c39188a318c1da8dd2839b006457b81ff14c207346ef424f83a217fa0edd0d10019074e00d8d910292009c10c800d0426209417e856311ea1514183853b051200a421c81d28293056c00c81d1001a006c0ed8027041209dc0a4835103af34840eb8af68293006c0ed800d02b6074419e802704ee1d6ca028149049d09de2a4875b1b22158c34c8369098a164a0edc1d102b6006401382090036003419e81db15ee1d6ca028149049e0d440eb8d20849f093c85441d7a1ca31ac39581d6849f207c247887f007e05720edc75b05fa158c47a863503b60d1c1b487d5098d08c636d852f0d3508ae33680f904f9056e0e8800d00360bf40ad90bb0c4e05b422982190455056e006825103a2006c0138c95049e1884178827704f608c425885ff0b4a193c2f38421007a056a118c24f0c4209dc17880271fba006c64a81d105fa09fc2d2864f0bce30ac169860707f210841a88c25046203e213fc1d1049e18842ff427b836e003213bc00d03a241ec013424f803600343ad81d1004e50140a48c951b2208ac01f833d049e4fdc1b4827704c23da40ae42778c8217c431e42618c8219ec2658602849f003400d88f503a2009ca02822b049e056c178803f192a00f2127c1d105e2003400d8027280a08ac19e803f23c20bf43ad8149192a17fc32781cb05e60d240ae8351046306d401e88cd087908ae00d82fd1b224dfc18b85390c39074600d82fd1b2200340138815043e086c0e88d3c83b73d2441b41d3868e378c61241d180360bf46c8800d1122009a0adcacb15f227845548aef28ee1f1201ecd451a4e090c6a0402788a6006a006c00d004e006c17e830f0262084c00d93f105fa364485d816700520c5c31c93da804f00f4013801b001a056c36a82fd23923644310864127ee224c1b486030996074a0adc01b007a00340ad904b0da9056e01e801b067a0bf400691c9004e0c3ca0281490daa234464a815b0a0217fc0e5c5a50c9e3cfc2f3415ba80a0bf48e48d910aaa056c24783170396121c0c841cb839e0b843a68f7282b7011c892403d807a23ac098403d803600342a882fd061e00f4812924f0aa21d840e88190807b072c006402780360bf4006830f043600f481c8629004e49da01ec00d1ff6006c17e800d061e086c64a81db0daa056c01e889682b7167c311864f0bda18ea01ec01b03b6003417e830f067a2f54302842b04361b542cf862305fa48748e48d910b8e08ac1a18231007a056c0c44231846205740c49345277a02a49e28025017212ea118c59f0c46073c3ee82e10876505c3dd422b85fa47246c886db0fbe43c421d87dd11e603320edc01b001a0bf4187821b039713f419e40179c661812006c00d00360bf46c88453192a076c00b93fb0bd2462c323908311c61cd42bd84a30be2235c05c85e7000a3fcc2d390091b81005e0ed801b001a08ac00d8453192a0bf40e580ab280a23440fb80170c4a169432786830c764f8c28041db803608c400681db27f61b940984231801a006c0ed823108a6364405581f71ef2123c00b8047007e4fdc130836b0c06235c69584788463006c00681db27f6114c17e8455042e08c40e2835a846319049fb87bb06d610c43db41ff85aa34920edc5ff026200340ed860500360cf42cf93f908a60bf434181ff1dee1ee47f341ff9b220bf41a6834904c20dac2618231004a) (ReplayFast.packedGroup 6 0x5014110800f007e011c0a1874b23163e24315903d06de152409a4143801a0bec30386830b4a17648a98f3f0852300c09b836f0aea1a7209bc14309860db4193408f836e21ac42f8e291dfe111c110800f0086011c41f402d812e01cc00682fb0d060064194801b1e76023c10c8633026217fc9a4802d1ec20bb424883990c061344214402d8b563744320802d0051023e46882210b5e010c023808f026e17fa047c08f05f2181209bc4371061025e00682fb0d0600641948097003605240f2813723163e240ad821923f618b429993a30262208c0aed015010604bc3df415b801a025c09b8f8906de462c039801b02920ca40f282fb211e1a0c2d28fdd280a08849dc816f007e056680a812f124d04de006809700360bec87986830b4a056410c8137280601bc20580b90886172c79f8390826f003417d868300e6025c2d2801b003204dc0ac8c03029243cc9d5860702b6454c79f8697085242344cc916082b7003419481e505f643cc9d586830b4a48348439015125e1a0c2ec8f3f064e10a4846803c82b301cc00682fb0d06025c2d2801b21e6501460181590c0e102c00682fb0b96454c79f86950a5a0e420acd20d0a8205bc06484428293003417d80970d061694034413785f643cc84790d10d7614340239153020504d608d857b05de02fc3f8409780e6003417d8683003204dc00d8f3b012e04d42ff91fb0c5a15640988755249a056417681490042180c214866d11961a5a0acc64111b104d646881350b5e17fc21f9046812f003400d8f3b00e60bec341801921a214341cc80970b5d04c6809813082930e641f080130b5d04de039800d05f61a0c00c81b71806025e04b85fe826b23442d7838d0bfd04c678b8298824f0e6410e411b816a471a081c6950d2e00b41b78f3d0af502b64738e6e812f16ac32086b1208d01ce00682fb0d0616f400d40718a1a17049574069836e300a00cc00d05f6006445b836721c605ec19380690f72177475a406986ce0bec19388b70bc61a5a00cc00d05f60c3c0fb842d0032003417d830f051208640fb820921963de4043832900d219f403882230c9e515c0f28eb90052042c083812f00e640546e480750842179a039c92b0d12248a038c01904ae003417d830f05120a04865808700e24fdc1b7826080e3003417d8169003101a600c8257001a0bec18782890502086486580870d0616a43088317005a50cc13085fe805b1a5c38983c28033003417d8019116e0d9c8718103064e0cbc013c5a5179221f200cc7b1001a0bec00c867d003607dc88d8f57018e213200dd3730019006634191310f4d003600d8d9105fa003400c8027061e00b41a6834702ce0da403493f12196084c18490f709f241a40bb8127201621d404b93b122c20bac2ff406980360bf4016800d0032376c41a8d910daa1cbc03980690cfa0b1c97c8ee50bfd01a600d8d9105fa003400c80271bb61b54039872f005a0d1c1b4834d02ce0c3c64a88350d06072c173831700e2010c80581c1058e110482385fe806b3774271402d801a0064013801b05fa376c18791c91b2207dc215803527e2097414082870612009487b84f920d205dc290900b02b215dc016822b0cb900d600c801b001a009c17e8ddb08560c3c0fb8d91006a1b5433e84f909f601cc3f38f79007e01c428e900b00d101c60ae81cf0fba21d49c683f7270a1812034c18906861a6201ac2fd1b221a0c3da87ad08561b542cf8f79005a073c43a9388805b06241a18696804f003400d801905fa47246c88453067a0024038908b1e8e0d7c73b91631bba07dc0b386970aee21d43fc87ef0f9e448c89d912b2776146c2144019801a006c00c80270ade39dc19e93f108a6084c17e8d91026e20b401440278032003400d82fd1b2201a40f5834d068e4ea4741836902e2004419e8027271a18b43e080cd0532026c01a4027803601a40f58131003601a40f582fd067a0d3400c93a9001a3bdc341834706d23a0c0138d9106ea00b4291815d10ea1e0c073900080d3006c00c825d00d20cd4098406d91ae11e2034c01900360bf4865825d001a0cf40048f4706be4d9c97181711dee3fd43fb401980360bf4006806d09ee1a0c034834d02da046c19a813500320d1c1a8802708a608240eb8d9127f21fb2036c01b05fa01a40068d91015602b4229402d82e20094741802d289601b443a413580360bf4034834706d2003409a84f70e161a0c0e5859f273e17fa09ac2fd1b2201cc0554069803604d44718069103e114a034c01b001a04d455d8d9111c64e3406681fd0236009c17e826327ee190434a845300e6501411087f900d205242d2925b0395052632086950c42098430186f70f3e057428f842880e7167c0394135826a006c0a48f4908a505260fe800d00360bf46c882630292169432782af27f24e0a0a4c01b05fa003439782631b22052433e87e727f217fa0a4c01b05fa1a0c2cf85fe826b309c00d411b8036046c0f5833c8237006c17e833d1e8e0d7c1a28e76804f003400d82fd1b2241542b3836b004e046c9f881b7005a1e041a6856720aa1eb412e8259024e3b9c834860b0bc21f9a093cd490a41046e006801b1b2201c419e410da1761fda013c00d0036364403881b7004e06bc19e40278036003482a836b0ace0bf4013834d005b3bdc7418522804f006c006905506d6)) (q (ReplayFast.packedGroup 6 0x26e1b3888c805b19b46e040278b4a0e3c0164021a3fa408200dc62300350006006832b0001000e2e0800280374e4c33b4001801a006c6c8800121c6431c1b382fb08a607dc0108327226a0aec87b802704ce08643f3936b005100868718e830ade3e8200dc00d00360084119800105f60ca404d92af0646086405e81a90ade029205ec021001a000419492af063e41540f28dc9064602140ae40a5846606a440e88230af205ca04dc0210036000400682fb01364bc42b783230bc9026e006800100360bec87b80210f62300c2d282c71dc900860d7809b0002006c01085f12806462c8fd93a3001a15bc477927d03ca3e2410c821305f643dc09a832102b9026e0d78001001a006c010874b2316446c2b7928118050086000801b0136003409e80211805026e000801b035e003417d821f014a4e4c438408fa4b64b42010c5a50c9e4e0a00dc021003644bc05e81f500020034104878f046e1a742b780c702e6050c2d0944d0fb501c604d831680db404c30984788043000400682fb065201c405f90cb061e0864109810302b2521c3a5938d23f618b40ad8381026204f42ac86c102d200841cc808f00d905a6a43815b0fee05bc0f282ed026a1c6c0ae415b8e5e37449cf813482b302fc00682fb02d104d601481351039026e058809a820702fc00682fb061e084c10c8329000221ac82a85670642040c9c685271e6641a440e84030162136c2734103801a000482a83211dfe159c43582fb061e084c10c8329288e149c799868f1dce207430580870c3a04f439140bf80e2003400080bf003604f40818c03001a000409e815b06520794a02948702e61d2c88d82091ba218849fb864103da09841a8803f00860b241908159089d056e468800d000204f43a5911b271a521c19482fb0f5a41542b3815b0c8232ec1a882831fba4eac293840309b616640da81e101da05ac66a804b137105ae4668989009630b40898a1e8207000400680bf027a006c8b3810282b3450c3448c4c817f006c10480bf02b1056e43585670a9e511a0acc00d0002050c09ec56f11f2174205fc01b001a000405f85d1226e23b205fc00d0002006c08180bf2726182c09e414385ba301a09ec00d0652006c00081030ca22432081c2fb0b4204d43ed40718002003417d9189110613bc03890cb061e07ec09a810321860e643f987f926160bb2081c00d0206000209ad44d027a05cc1b7832682070bec18793d7219613bc44191890652430c1cc82ed0e26513418280b1017a026e17b901e80e3000400682fb2312006c0fd80710442011c8614071800213bc00682fb23120ca403840738cde08aa02ac1cd0d0500b62d281030d05006611e826a802f021c04180b1017a510a000c00d0032431c00c800d06520bec016867d00e60004319830f02623bf40f2801723f60154841934902d61c4c80a81590e9644bc193835106de023c8b0812f059224ac8a18918811f18cc146809b0fe1005e00c802d0cfa01cc00682fb0002432c18786331dfa08641098017028617fa00bc55327c644fc3c9400180e600b433e8019001a0ca417d80170e964be49fd862b0002462c7c481d320460dbc2f88233003604d446484330a9217a41109009008611fa000c02d002e01cc000808f00362344a02848d0a01023e000807327c6180a000c00d065200b433e8019002e4be403993fb03ca1d2c17d85f70002501c00d912f280640f42a4816b00aa171c047405580aa06c447c408f8e964054193836f11ae1d6200bc073002e023c0cf8019005a19f40398143871e2f62047c02d00e6023c0a1801a802f17fc0478073005a19f400b8143828615246af88148287023c00683291115023e039802d0cfa0064006832905f606dc435854f288e15a40a1838f10be408c0ad81cb05620c3c468808e839700b4039800d036e21ac194854f288e15a400c867d02860e3c42f902302b6067e9f1860682b718bc000815b02d70074010850082b7131438487bd1dbd050e0db8073005a050c08e819e802f18bc00b414380e64f8c0a1860282b33e2418f81d280e7003417d8073061e0064016815b020619f46018871072901ce00c802d02b6040c33e800d06520bec0e5807323163e243dc836f00aa073c0b581e503a6006c6e48fdd02b1074e323918b0bce17c444c41cf801a056c0398f8906de462c3a581cb005a0ca427881cf026a17c434780c103a3440428841cf82b601cc0e5854d0a22006c2f8910080e70064016815b020601cc5ec416b805a06dc0cf4073801a0ca400c802d02b6040c2788073003200b40ad810302d6072e0e7800d06520794016867d00363f7410f81cb102a02140e841cb803200b40e5815a83a302c405d806f00aa04bc80a87be839f00b40db815b0032072e0818c0282b7056c0e5802d0cfa00642ff92f909a9072e016867d003213c40e592f91805073610387928397056c2ff41af82c200320adc02d0cfa003417d815b1192006c40a939317b1056e00c815b0059067e00d88d1118905ae31a90de82b7300c0a4c2912061050e860860482074da4a40886c812f4e4c170407385e2079432889cf18d630842858b5a805b00340398097005a0bec34185a5211e43cc00d808f0286454c9a4821905f643cc847810282730dbc09c8326828700340398097005a0bec34185a5211e43cc00d808f0652) (q (ReplayFast.packedGroup 6 0x5ae6aa816b08221dea0d0c0c90ad605f2054c551149e401c054419f894e1b120cbc19705963dea0cbca7105a22bca0c6c941125a0b444984003a6b2101c88f8002830b4ba433c86dc82fb229434a41739ba61dec206816b82fa37647234169921214f441341678a9a096a0b2c9290626266a0b0d0ef073610141ce853a82bb001416a84b90cce056e872878a82b325244bf82cf0766495a0aac3b10e8246020a1d02d07ba143209fc431040904b627185b107b204b43678ed8827b032c16284010bcd040632093f7168643640ef8370813f190421b81010cfa027c9fb413987ca0ffa03ec67d00f902360469170826f12dc3a1413586ea14aa096c99f094904860108140823b080c19f410b85f62aaa04dc2fd01350416196800082070ce400040f7866e000205fc5510ecd01360268104817b15440e440a5908605ca051c37311bd015e15b8056813f0764096409b810a519a04cc2d50555023e34994810c2d01f6148861680e7108c2c94027800a349c6a684111aa1008627d92970d05007e120939c80370adc17b400d8d0a0002001d2e90cf5000600682fb00020cac00d801f0006364487190c702ce00849f8825908b21b3445c83671b8d00861b391f50da9000e00f800d00020cac039855700060ca40c6400380e6000400180a30c6600341948557003e0cac95790e9031e084c0d081e9016e0264079810b22ea412c9e040038006008400d800d05f60ca400080730aae007c19592af0b42009c27b92f10ade3ccc19091530d39009e059813d00860dbc09f807c80070034194807300020cac9578003202644640e04003801a0004195807305f6000c00f8329255e006c2ab88511162026c468808f063e1ec47fb93cf0bba1a74013940f013e499476a847d08f1023e0068001065601cc81c82fb0006023c00f8329255e006c2ab88511162026c303840b064e0dbc1b691bb026e0e1c29a82ad014a270c21440a58b960efc1c84003801a0ca400080730aae007c19582fb255e21440019405016604f4021836f00fb3fdc193400380020034195801f00e6155c19492af2072006c17d8a3323fa18bc2f68003004a042c77d818f25461ea412f84470b8e11da001c5ed0c5e28cc2ab832b05f604f43ce800328da3ae423b4073803e0034000832b00e602942a591fb01ee0294039800d0652006c000832b255e0e5410c84590b4a01f2052c073003e006c0068001014a02f43a5938d231618b418d94871a66084c21680bf0c5a4e3443a87c1251d02f6039801f001a000419580bd01ef0ca404ec087031a1a3c04e40bf81760214195832902b502f600682fb003601cc052832921ee0cac9578219042600a436684fb1e7e4c22052c073003e006c006800106560bec0528f8923164fac1b7811b0af64f5c03784a3093217c400290651b81029603981af0436181c601801f054e006a039c00d00020cac17d8073003e06bc00d83290a96063404d820906fe059405e88fb03d202dc88d80a4817b0034000832b035e01cc2a582fb0036007c194818d0136082424780a5804e307c3448c1281370bec8fe8815061d023e1878a3320f501ce006800100e60cac00f8085065202ec0ad4073803601cc010809b0c8e462c9c68f89001a0bec87b8321063e023c2f8867d0f2e1492010c00d0652006c19582fb002213ec01092ae8137006c039800d06520cac95785a105f643dc432844101ee300a039c0730036003417d832900020cac95794050b3a00445eb8467180501ce006832900020cac95782fb00e6007c00d809b11a21404810804322a61a5434b811b06de07a4a34409b80020034194832b255e02fc34782fb243a085c33b8c0280e715541878a33280a02fa00fc01b001a0004195924f10be007c1b3878506521a5c32787610605007e00f80010aa2006c714800d10be21ac70487d0803f01cc00d8e29001a217c4358001013606bca02801f010a3e2c262865a803f1544a078f5f0442007c066409ba49e15440b080bd11a250140528635231649f42b1850110de503c8104073803600049278551001a0bec90e859d0c6204745eb81af042e040a00dc00d00020cac17d81af0412006c09a8d9106ce438c8e488b3218e22dc1948167226a1e142d083270daa10ac7bc812101361a5c34c91fb0ab60614039805d027226e468b8c5327d206fc0aa41398d12340a09ac001026a40e42ff81351ff6000209ac00d000206bc00d81430e9644bc19582fb026a0564011801d004a234ca028139085a4fac31681311ff2180c265842920b6417c204415b810602c494d4159800205642a5801b1805056609a800d000206bc00d814305f647ec348837f017e234417685350cd21a520a8c02d0009050e09a85fe827b3e2c8dd41358036000409a854b180504d6000800d035e086c10b82fb243a0dfc081810b0d0616fc3484103817e38240cb401b835e0034000832b003636441b390e3116e4fdc0b385a10bfd006e0d78001001a006c081874b207243649fb86211ba219042a5836f0d2a098488e833a8207000400681af003617fa05fc37f0166010c21a401b817a0cac17d921d0436085c311859f27260ca400d882711ca1a0c0128107064e042c11e836f2376155c48140bda49e23ac3138623280a21ac2a88e0906fe21bc2b194370cae212a052d4050aa241ec059886f02a1) (ReplayFast.packedGroup 6 0xc0402a81e50036404c03b8075008202dc05a80b901de00542498235030e05bc724830b0c6e04bc74589e913da27e44f98e7313e1006e0048055061e0c040a282ff0d020cf4001801b0012079422985ef202a03049108068803700240f284530bde40540349105003618cc271801e8037002406680c300350336327863c80d31a5c327897680ab0c3c18086810006114c02a901300ee070c0208613035e02dc05a80ef01da1a3c0c3816f0e7e0c2c00281731d1627da02ac00908a6015416180da80ab0c3c07f8301028a1a04004833d000617ac22985ef00aa06dc06682f101be0d449a680e9021212ac0e4901500d1042622980090212153c76f94731145042600280ff08a60f6431a8dc10d22176c34a858d03a503a64368f392429037e00482f11c5203fc2298fbf0d2e47d434c830b0bb615ac06f8635098a3b7c3de88cf05c9037e0028efd1e2622fa066ce2900120cf40db85eb000a0bfc34085ef1dfe04d41ec91f10186033400d868f0d8615ac1b880b7099d006e64e829701d2006a066ce291f7e1a5c34c85db0ad637043f480eb0199036e34b8fe30d2903060f282f1202a233c49740bb82d224a203ec5891b81009e004932b01b62ad478d400f81963fa2001c009067a000c374800301763644004801d028a003c03a80b103c2009a02ac0b10176078400e8145004f40543e44003804e05840018055207201f49f5855503a1025e28082ec80fb058400180552072009c1ec830d2806001403e80df012e19b48da818480ab000c1868161004e0154841819300060154868816121060c34a0191a128f61014002811700f90156001830d004e4454060817b00060c34a0186f302c2009c004805503ca4054002807d26b219b433c82df01e24e7452687af1b5e36c46dd83b30b9a26aa078ce791cfa103c6c640c180060c340b080270182445484181928183000c186940300120584060908321a251ec002811b00f90306001830d280600240b0802700aa001403e90270cda1a5434b8499036615ec2a481ec80ab000c18694030012058400280df03cd000e0018c810006157400184930212434478680c108a603c400481610236154c1e98c6f1e4e40b433e866d0c2e0b043eb8054823747e408d9418822f00b40c24109801203c40018161004e114c24980c10212154c1e98f27205a1e4c08b83932355045e15a89608213124c92090d10182114c00481e5267e26bc0a281750472405408b916f0212072a08bc453061e06c402281170b460e820d8c29d0a123272078c0ff000700140b08027000640e407c83d901e207ac9ac802d204e152c0c2c6950237046c95b40f1804e0584001903907b203e400280978422154492790390012037c18082fd204e025c6e040df8ce601f2001c00508a60764001901300ee070c03a8041016e02d407780f101da004c008823b04ca05bc0b98e8b01be278c4e8822913e9000e0ec800502c2009c0f1800282133e9433791090d2d000e00481e508a62a6418782390602051480a81ed0c5640f40018549021206142398469025e06c403182a11229061600481851b820d7400381b083db0f640fa902703d712146e041e3800a0584013800903d64fec1ec81e70ce637020ecc453000a00240b0802723f618b40ec8a99061e19fc0f681f5090a078c6e0847308c250848e741e38c5a078a0fac3d90ab212143aa8dc1005a47e4272940d0d2d07b60b0862d0012009c77f83d903cf07ac6e0802d03cd07ae877840726b2242a0f3cf130d29078e003867905390766316901300ee0bac14e41c58c2216ba0d7c0770c260fb20d4cf0902310526a1580c7029103e6809807701f2114c18780b501da152c94f41a180220f7a0b2c639088105860138600829303cc17b40c9a54639ea04bd0ef080e10140b085930192005421a91ba80fb501c6e04069919e24b4498925f1281009e0d78009067a17d424280691ff601f4a0185c5249e138c013407d9ff600242fa81d705e20b042428fbb08a645142e4868f00fa138c04b80f9a02645f403b4097919e3704543407d861e0c04229800905e20b0424281b7039a21bc05980cb0316404c3d48dc1119e2ada034c1af03ae002419e85f509021214034821f2806085c2de830d104e1a0c03e81e5202a025c39b8ef724ce0d4401384ab27aa059204bc9911b8251b4a0c811b1e4901f6034821f042e16f434187930b8a1a44413940303ae17d424280091dfa3f740a48737038a3bdc148807d0db618dc04b835101f212ac78a901502cb059409781699226497c48c40f985e2370407c81a9036a25ec4a5837b13350526034821f042e1e4ca0181d70bea12140048149034250642c58dc102d1052611e814880d3075c2fa82c100123eec229806903b2076e03b80b7016a1f1a0ecc1e505e24054467891112624f9c49e41d7a196086c33f93e0835f002419e8481035d074e80a896e839b06843e341af835e07320e7c92d126209144a0401f83ca40543678db71d5a3a6400f8e7e839b01042428026835f171c22985bb008217d4a1282c1090a00240d781b7249e1c4c96c81c9039a23c454c92ef1939073600482f1202a072e46781b0839311f42c88820836324cc49c893f1ad224420d7c5c7008217d400484e30efe3fec17881e5119e4e7469c416982d23f748f889910353012c518811318d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1a54a0c85950cda194a0cec58f184504d68308f0f073e1722069c0d30269065e2a7820e8327141c804418780020cb40b941858082500c7dd417b8bea0002021c0430d2905ce5f78453000208240bd85f302e62cf410c82130002231c1868119055e33920bdc0f7020a000419c8c3b172e2b3c37992dd19c605cc59e821b043233840bd808719ce0b540c0ccff0b6905ee56789a918fa01d40308da082e705cc07b8c3a82eb17ec0044173800205d46738acf059605cc5cb826f0bea17bc67092dd041645b48334175959e33740b98b9702ea1a5c3be835119b23f1c396871f06723dbc4d4417599ca18dc32786d319c505ce0b98ce700022fbc66e833306ce1a5c45989a90c6e143c521417397de5214672416f857a0a5a040c0810906112c25f416ba2f61a420b4c9a9037a247a0b0c2cf041622820aed16d22950566659856d0ade05f20abc07d03d103a6074942c828f155444041458ffa190444d4143876a33fc2d940c38b2615442cc832d0206006c06185210a4e13ec80541419d5a3b141218db68187030c1f3802509f2148c0ab81a3063a050209ec95d12b212dc4b141358a6e4cd2096c47d202904a673e8d8d082239fa08dc32d02330ce400f4117832e318455182cf164d04269a78f0d0b2503fe55181bf15d103e6a0180f881e71a3c14d829d05661a8a077c425008103960a58a29014606ec62b406981fe052c19680ef21c201a4072806f00221c52072c14b21c203cc2fc8421155e1094861810b01de4b8c36d80b50282008c27d86830b5e1a5c2e7860f0c1201b407240ff865a17cc87080f3829601dc03a80b500220504077c14d1c4903a652981bb1946316a06fc45300020c3c19c83010e2a037c34083370be617bc00f810b0ba2148c87e83e70bbe15e434b8031018e07a403b901506ba24ea06fc3010d02000419c85f3193e007a06dc55521a23dcc89284f50b85000e00180878bf60002021c51b0f2d000e00085f5091e010c06f80e9000602dc40f911b074203cc06d4003801200540fb80872372000c13292e70c8a0772001c32d0daa0ce431085ef000619ec321919f0ffe15945b740e98aa243649738ae1103d037e24780df01d2154481340e980220cb481c83390bde40a495b91f90006050429340df891e010c05b80f5103e446c06dc18906864fda066c043204a0882063c0b7016a0dc2061c5db223d03061a090fa81770ac479d4069828a051c00880b504d1014e0298069129101f60d284148057031c015406985aa0b2c4a8405780ae0b541678b2080af2d041658c4280a70b3c165898a809341a448340358852164c251924c8063442415b802b816a0bda00fc009067a000c2f58009067a006c001801f0aaa1ba43488c811ee60eac89290d1061a13cc27a804703520f749e7848f08d611d40c8818f016637748548fcf03aa04f40cf8828803f007c186911500120cf400185ef003e0c34a01801b0dd2012400280311b8200ac01a40498bde500c00480050062370401584e328da155c7838471283211f40c8402ba49e15440e4909311f60a4c87f4027851e0bc200fc01b061e0c0417f868101f2114c004801f04da04643488f09200e4cac2318475114e02cc0c892a5036e07a474580b7046a233c531401f80120cf4001801b061e0bfc33f80f908a6007c79c85df0bb6009c002802b0d2e520c88488cf152500ae2f7909527a2187c313804925da233a013c003003e176c2ef8009067a17bc00d830f0602051407c84530dd2172c2a88005036e38a44cb8697016610040c5805701ce00540e487cb015200cc01588cf004e3c240c6818115b604ac5404027a3fe09bc4b7825300a9007e004833d000617bc00d830f0cfe1a0407c86e9003e00146e084e318ee3c1c22e83a4803f002419e801b061e0c0407c84530dd215440028dc1132e07240c5401b80360c34a018009067a000c2f5801f03ca009c0028053202a05149188011004a050a029d0d1001207942f5940300a6011c1cc83dd028650ec81f91cb09ea123c23a846b015605d4018816b124d014e2f78e4309c600c46e040278012007c0f2833d000617ac00d830d280617bc0028027202a05140a39231034251b479f8dc0804f00240f285eb280608242f7802711a2402420b80311b8203c4255939d149a50b40ae8158804f00240f285eb280608242f782192066009c7938633269200c46e080f128ea51b42378a4d0532499c8768353025e247a018c5db0709009e0f284e3025a2934209401f80120cf400185eb00360c34a0185ef003e434435d947b17a613cc2a6867d008e1a4401383dd08ea11ac231844928763f3c76f849528e63fdc24787b9033e00140da8ab5019e02aca0f819d06e218dc02981cf006204a403182431afa3f846d24053a54e00c409482a500aa09cc5318eab00c236c46be80531aed01566d2814f1c3d007e004833d000617ac00d830d280617bc0028481036e38a4a0f80550e26325439b9215014a05c477f81a1003e40544da40559c52507c0db85eb000a500c2f7800900aa501446890090a0237048a9902109561a5c34a804306a211f4097901501750156714941f000a500c10485ef0012086477f9033003e370480a8999025e248c1a9891e803f21e400f8ffd00f9007e43c8591283e370200dc45300120cf400185ef0bd60c3c340867f05fe) (ReplayFast.packedGroup 6 0x13943d580eb032217bc001810504360544045400381ae021c003903900020cb419c801f1bb64e3427280eb0f5647e40ba82db000605ec468940508f6411c6eb40d780020ce4043830d028a500c371802d861a00b400040078002053c00340d181a2037406b8d5681a3362c0688de6829f0c34016c3990bf6011c2fa8192800f0574016814f000e26620a7c001067205740169013010e0c340a7415d861a000419c81751e5a01f40f080f50bf6053e00281451b8100b6000802d0bf6053a0aac1b9037630ba0a7c00106720cb4971830d003e051443387130e6e4cb40b8402d861a00041968339005a238c39b8d910db6021c00f8145029e1f5446b902721861b2c2ac414f861a000419c8087028a500c371402d800217ec016414782d225fa016c30d00020cb419c8175003e500c04a8145000a370418985cf005a17d486190270ab21a5c373845b057a05dc82394051f7a4054493414580020cb419c801f271a41a42f78402827f19bc34b82b70dcd048631680b711120b8c326867b0b1617ec95b409fa2be051a031c56728aa3a240908526806700cc00481b712dd00ce4bb809f12f2000409f89730bd617e44ba8005097200cc4b48063074e0f444b5896f196608544b64063806625a409f8973029e37944b74033800204fc4b985f9030a15f404f8001027e25cc2fc844909c625e400284b901ee17ac4ba814f122e0ef44b2833112a622d41148033121e018a09fc14512de3a4409f414592d209444b7413fa1a225aa04fc001013e25a44bb85fb0bde17d4002897502aa25ca04fc9770c56053c2be809f0c824fdc34a83510366156c0ae814509120d8c09f857a82bb245c4b281bd06f21cc43b29310829f25dc825800112ee05742fa89730bf600140a7897512d205560aa896d273e25ba0aec14f02c605740af896e82c725b40ae800512f212e40a7897507d625dc825896902aa09e44b9896b0c4641ba0aec97912ee0574825896882bb25dc000815d12d615542fc897301ee453c4a3914b22d6489a0aec0011d2217e44b9414f92ee00042f5936912e6156c2f7897902ba25ac859814e82bb00042f981ce829f17cc00241438a9a0f3428840958ace1eb4196819f0185022e8fd862d0d2e1a540d980950dce442415e867b0bf6022a04ac09523f50426165820b02b902563478ae105fa1a5c34a81b30bf6007c3fb938d10ea1c543e080950cf605cc99e802904260a72082c5fb0c5a4e3432093f70d2a2d0c3e0867b267a458480082bd0dad036e6db814f1c7101ce2fc854d1902457c8689125061a2dfc65f8f73021247fc06d848f280a19f42fd807302c651fc348869307ad03de07b8105028624bc17e92551275050e0008337020a04669ce8274820b06dc49d401ba15a4ecc34a400d82862bb40d88aa70232001400689df037a070c4a081e500360744082401b835e070c006811900350746277902d034e072e2718e7e801b04640068af90396073e7ba811a8397003457c81cb067225020e5c119000a050c5768ad503622a9c54a8ddd15924acc1d78fb10ebd04660d88aa7035e2a0c0068af90232050c0068af90362070c5538aed128206fc0d78a8309022b740958a9503961cdc17e85f91c1e079495181e9093a17cc6ee924d01ea049c21441cba1a22b920e1c00d06722be20d8c00d066e2be20d7c00d065a2be20d5c14f0dc105166e881448353125c7e4406d81de01b20d2c1b710dd03060d580c0831b20cca2d408f8cfa023a0bbc2c503bd05ce27c817682df0bec1f9414ba8b6517a0a1c1b715c904661b985fb06220ce4572894105b650a44ef810582262b52080cf750231022e99e829880c3014c0c640098002002419b8bbc80130dcc0828061181200346088a8f011617ec0044061801200342fc8c108013050c0308009001a30442fa832d020246d45fe4101951e2f3c607814b00c218bc5f084e30201050e509800d1822050c0c38339022625c20a1c14302de17d4030416f865a01846978a8f16ce01842f58c0b0452303c5e78be109c612cc60688b51d5904062598a8f16ce302c11482c11a7d01860818bcf18122a3c004897100c200041968b6702de061c1d9808b02022f8480286fb0e7a303420c814b0c4212ac60582290342410c125408b8296022a0b7ca8f0012052c0b78a8f066e022a0b7cc0b0bea30240808be116ce17ec5478bcf23021dac3ae901102de2fea080ca8f181a2d9c81c800d182217bc605822902e61ddc2e985fb179e00241f58bfb034a082c0808b1482e7003460885ef0b6217ec0b9414b8bde17ac6048001029605bc2f9811882972ef460782d524d2061c2d983b30be62f3a045cc0f177a2d9c605833912e205840a58b1501164d245fe414b82de303c5de82d516ce2fec095814b181608a416084811c3200c401590d124cd05bea148bfc8117022c0a1c00d1821022e5f08c0f05aa061c5b383731816022c5e785f918120ed40a181a1041218dc60686970dce189c018816e81172f84607818718162d9c114840b075e12cc9b884e30f161e343b687470dfa460422b824704963024045820900ba3034318829d1f1a3eec2cf83e300c505ce6048bcf034a082c58a876d23022f842d983b3287605ca0d2cb671816439411486fb0f360924343806118220ce44b841a394d609c449b41a1a47e439c2d9419f833a)) (q (ReplayFast.packedGroup 6 0x24405940379e12412c01b40b3801a33ec68e8baf025608a446a8d6c8123024456c8cf719f22e746238cb704520b5425b8e9c812302446848cc7096e036a048c09115d22e9462a812b04520b5470c409181b612dc5618b8f18621da411482d51b2d01d600d8001065a001421185f3058217e407b809100ea26ec4e2895f0452271c82589a3096e3ab203ac09100360e9c03a80f7000200142f98337130e0b540598ca124ae030e10480128167000400285f31e0e18944e54075812203dc1d38001066e0cb42d9807512aa0b54934407581220e9c07b801b000a0004211832d0be60b0400182290066114c0c1820900ea3ab2048c0f7003605e400080ef074e0cb400285f3058217e419b800312c627044c589c9139a08a408489511e12269c0d085b30c6e1dc434a87530eca156c43b8581006626b42c18da101c24fc41dd811e8037000419680070902001407785f3058217e419b800303ca405407b80b30122006c060c96310b22732048c9c510b2257a00dc0b30036082400080ef065a001c240833703ca405407b800508460e9c2f980030b721dc43b987530e0239fc03a93e30a0a26ac4ad809112fd02ce000801b061a0e64023820901de0cb40038481066e079480a80f7000a108c1d385f3058217e400180e9149a16e43b8875301664f8c03a81411b6e1bd406c811f02fe3812059c001066e14140a340758b721dcc3808ca1027a08a40d08661048d006e00080ef065a001c240833703ca4054009c4530065001e002841d02160c3c00080050bf2107408586cb000e0cb455783a70be60cdc001820900ea004c27793e31eee006c176868f0aee01dc31b8c050166002454882f5151102ce0048c010166068428982d516b902ce5b4822f17c501de34b87290dcd01d600086cb02160cb439b8d9100d24cb40b881f90fe901a638a92e3021a5012009c001000a107408585f9024e0cdc36580070e26004ca028f2708e607940978a1080832db460d85711431004e0008005083a042c2fc83370d96001c0f2832d01de1c540e940079eea0c3c0938f071e12155c6ee8475280a02ca002c001065a000c00f800700ea180400980690006001c00080750c023fec2718005065a007c009833705b603e47dd8dc11dce01040be867f06020bf4060841a80eb0004196801f000e3dd407c8337000617ac432800501be0c3488a80431b82138c0648c7109d5010e87b88650bb6010a034c90f00bf042c187403780020cdc19680030daa1f1a010c001065a405418783010e29004e000830d0b7a1ba403d400780020cb400f8337000607940098601006e001c18694030b7a0104010400780020cdc00181e5002600dc003805f0c020cb416081d705e23eec22981db119d017e00180010c020cb400f890f00020cb407785bb00434054010871480833b9c95f40378002000c0098601065a001c00f803703ae243c08590ca806f000419b800305e2014c6a24013800e000419b832d003e000c2f58865000a004c06f81e5003e0c34a018041222a00dc209947509d602dc38c8d8d1ce2090c73440418f6618fa01bca4d04120d4c0a340138002001419b81e5065a007c06f830d2806004c80a87150046007400882af137d001e000833703ca0cb407b939d000a001c06f8013800217ac196801f061a500c80a871509f61be479f80f0800f03dc000833703ca0cb400f80030c02001c18694030b7a405403d801d0e29001e000833703ca000c006939d000a001c30085b1065a0b0400984e328ea184c31781351cbe39a473880f103de066c2368de88027000419b81e50006003407b939d000a1804196801f002604cc73f84b9030e044c4ec4013834e39fa003c003089212cc0e540038002197c0ba8339065a000c00385fb0bde007c00282c1271a00dc0f28013273a037402f8e7f1cbe39c473482a300d20b5c0208de91cf211446fe406982524164209405f80020ce40ba8007065a17ec00f803703ca004c9ce80dd01ee0014001865f0c2619b434b80690dce0af46c68e5f1ce239b402f870480d3000c22940378bf6159c3d6866d0185004e000832d000605d40098453027d004e000832d0bde0b04001833902ea001c0f28013119e000419683390bf6007c2f78007000605d416b84530b9e052c097401380020ce40ba800703ca0cb42fd801f271a17bc1608005000601a406e8d7f0c260b5c03a807700820e842298013002a033c063842d08063b3c6f48e5f006e39b206ec0010bf60014196833902ea19e409f939902520bf40a2406980020cb419c85fb003e17bc0bd800702ea293451480690f7e245448c82290212035c8fd8105137d01a6000833902ea001c19685ef058217ec001814d08a604fc467861305ae01d403b83a10026004406780c7085a1c540348e1f1b9a00dc70b40d781ae244c4a481bd1299035e2af8ca513cd00b6072822918f606e476d8a00800f00042fa80070059030606093ef0d31022e16d8862810f062c03e91ba800f1884347800720720004196833902ea17ec3398669003e03e4080906b231a230434a86d5018e0514705815702d500b681c800300020cb40ba91b508a6227460140078002000c31691fb065a40e4090817508a60c3c36b86e7023a323c949829680070004196833902ea0c3400390390dd200b4043801f280605149c68ddb01ae) (q (ReplayFast.packedGroup 6 0xb0400580110412501438a800f007600a416782f100822694619802d198d010616784b7244e1e2c3c686fd049a00dc87289c4806f017401b8ec4805303dc0008337000a17e400580110412003c00d8029008216d45518ac301fe04da020c7730eda1ccc3c592051f5a2a6a014c00f00360044104800b000200142fc83370006045c01485b5096e1dc43b687650f1649149ff403b807603dc5348a7114ca06fc2da876f0ee100ee01d8b37022e2d3c581803f9dde3eb43808794807700ec59c894f165200f625b82d5037e1d0a01dc5b50ee61db4380878b007a08a4123803b00c100f657f873915f500ee46a82488037003c000832d000a17e400894050e2a08240058003000e17cc19b800d00362d54583895116a616d4114876b0ee61d74380923f0ba6092431b83e500ba1a5409684288037006c6308b7b18ce262c11481c70e060f9402e8429006f48bc80a401b8596006c4e48d1d175e1ab4902401b8596006c4e6802da6f6481200dc1091f4e08a40df8962801f00441048001000a17e400185f3066e0cb4007801b1a1a2d2c6888ba9105e316a00dc001066e00142fc80110412003c01682cf003500b60008337000a17e42f9800300220824007832d05e20b0401b802d168e0604580402d80020cdc196803b005a315a01dd14b0ee61c04123822924d22dd201bcba5248e3422007c003001a003c5748aa1005b49a42da4011800e124c000833700060bc46a2801100020cdc00182f100160cb400285f3058217e408b88cf001a003c0148315179900a653482d11535007638a84810a3e04eca0c401b85aa2c92008c001066e00a4809832d0006114c015801b0022120400e401b88a6000419b9013005200ac00384930022000419b800300c200a41968481005a0034074801b05962c6a016c001066e000c00285f9022e002c08c800300ae0b3c16a8b25062a2c7a015c45300020cdc19681910312215c187854b035a43ea014c07d0939007617881e5005e00ca008c0050842017a005c007000200142fc832d00161c541808fc3000217e42f9832d09021c5418087f70c4a13ec341813b004a004400e92e3066e42ec3e994190a3e00a4214928709a6130c17094508053189403686150261002e0028001066e000c0059013084201b4044803b005a18cc14c82a903ee0c3401f802b0c724cb4014402d805a000400285f90016000c19b803b006e00f401f802b091e1744055896e807b004c016c00100060cdc005803b006e0794017802d023100ee80982f11e4e3c5c079402f9ce20534711402d805a0004002800b20260cdc01b81e5065a17cc1608003059200ac154802f1cd208fc72f402b80020014003806d200600ac80985f30bf20cdc196830d007e18e403780b7016a00ec9a486330532111c12e889e8077000c110848f03f602ec29c82510f8d00b6000832d006e002c002842100da0224809833703ca17cc16080030ba2042c2938aaf0a4a4cb42ad87b9061e00fc78b8029042607e408c802d00820b3c16a8b22805f03a416780d6805b39c40168e9e80573c8c0928553200e111a005c001066e00dc0f2800b202a03da007d20f14dd002e0008337006e0794003832d000a17cc1608003001640540078001066e000c0298f270bf20b242f9832d05aa26144c38955045200ac3bb85d307ca00cc214846f20022622015c76d018616d2007c0e90181002e000800527c60cdc01b81e5202a02142248007065a17cc16085f90816000c01e826f01aa01340438a4d028e003c1378449001644e40178df11bfe0eb4045400b9b4236bc6bb8d670076002a007c001066e000c015800f2692001419686f50142114c187816f113d002e0ca9097001608a4051408b84de112406c91390f0e090496286af011637346f580fd05021a846fa408b8dea0284187809b1c99021e6c68e69227209046f486f51cbd01360f28e7103ca405452681471c463a7c6d38ebd035603f41d68229044a01e4026403d8002001419b832d0be60b0400182f100790216319862500020cdc995803703ca0cb400285f30582233c1869015010a3d2c4bb4085810a18cc0008337006e079400380050be617e4001901501161cdc5708453014a130c4688159010d022e3128976810f241c2144037800e000400283371e0e155c6ee8087006e07048099015011603da01bc001000a17cc19b807d03d202dc01b408b80020cdc9958f09065a17cc16085f9038211c421488cf061a5014045804880eb233c07b401b98961b445bd4007800a000421180ef074e0cb42f982c10bf20cdc00180070902006c03a9015036a01f40a481e9254602dc0738037012202cc064800d01ba0bf42299255200208242bd92670b721a541a887730c6e1ccc0708c6723ee2d52070c1a116f63e9c58340dd80060034439835d024d0326000832d066e00142f98007003603bc2408075202a01f495181e9016e039c05980370006052416085f90192227c3738873236a049c313860d061a3a2c1ae8a62819300041968337000a17cc003801b01de120403a901500fa4a8c0f480b701ce02cc00185f90582108c0a48037012206d41d382fd08a6495480082090af616e434a87730eda18dc399878b0192037407081a118ae1c1c5a340e195421c1c53740dd960209145ba40c9a7fe2cd428940b38006372c64287c68123) (ReplayFast.packedGroup 6 0x7945748ac1273a1e42007c01100762b7c01d8011030e000c007811100520b54680400f85fa00440078001000a17e419689bb007a342a014c001000a17e40018011001e1e2c0148d0d0cca18dc3938d0a80530074008800b000e000419680050be60b040018029198600b468840298f1600740008005001600440078007065a17cc16086650c6e1c9c66083b51d4a08a467e401d800200142fc800b0006004419b832d14fa2ea45d28b75171a0b5400e818724d236fa00ec011003700a40044011800e000419680030022006c00e8b9b1e4600a4602401d80360044001801d135a00a4019401d8036004400080050be6000c00e8cef0052306a00ec00300020cdc003800f0022006c01c800d0452007201cc0e9037e027c621401b80060044006800b000e000419680050be60b042fc8337003631845bd8c3718ce00b61da86a88037004400580030a0600340038001065a00142f982c10bf2006c0df86b5139a1aa44b1401b8022002c0018007000200142fc832d00362ebc02d8b928037004400580030a0600340038001065a00142f982c10bf20cdc00d802d0d6a27342d9822900661dac73187370eba127491793cd0ba500b600d80110016000c0068007000200142f9801d0452334448283b51cf200fc60d401d801e002c0038001065a00142f982c1066e000c734807d029212740f2922f1b4202742148769007e007200dc00300220034005800700020cb400285f3058217e419b8ccb1a3a08a47348ea500fa052424e81e9245e050407384511be10046007800b000200142fc8337002203dc00d802d062a03fc1ab863715221a5457882fd0c4e097485d872701a6186a016c00f002200b401c8a8a807b189c8a7845304ba42ec09892e3059900ee17e8001066e495201ccae105fa204c000833700062b345698453217608641ca816d00e100b600380111e462a34014c00f000e0bf46c893d70052084c4224029800e124a00dc0070016004400d8abd1e462afa00dc01101ee002c0008337153606fc00285f9158617cc562832d14f2203c4058007001e09bc205801b045a00a473c83b7075a00b416c803910561a7c6c686b72026024c6f4403981f6048c38a8e0e805b000419b80031ce22a240568ae11cfe1a8c42984bd1b1a1de46f4402980020cb40058a79000a17cc56285f91586203c003800f000609bc205833700fa052424e81e9245e033c073842907ca00b41db80291b4e1de46fc4029876e08b407b8001065a00a46db8d670cc2024c10683fe805b282c8678637246900a61db83ad239a20ac35780fb02461ae438a8e390072373200dc00b00020cdc54d80050bf22b0c007826f000e0cb42f982c10816000c734803b1d4a01f424e81e905b20edc6d080e700ce1aac6f840118016000400285f30bf20cb4008801b005206fc01e402980360b54008800b000e000419680050be60b042fc8337000600f401d802910922d8417e8ae1007e39c405686a30852363402482411cbe01a480a40298006000419b832d000a17cc160801b05aa17e40058011007600a41148cc68053000c0008337065a00142f982c100360b5401685f90016004401e803b044e0894003802900f222f45f282fd15c200fc73c8e71076e0eb405686a310a6034473f84291b1a12bc02482411d02397c0348e0e807f2b8439b82fd001e002c0038001065a00142f982c10bf20cdc0018149093a4a8c91787bd119e4fc42149001042601248348d46805308a4014403d85aa26944ac89a30066114c1048180805b0044005800700020cb40168b891e462e2a016c01b05aa0044007800b000e000419680050be60b0419b8003005a08a401dce6902923a7a016ccaf013e09d200dc0110016000419680050be617e419b8c3118662dc4114801b0053002c0038001065a00142f982c1066e000c734807d029212749178e9f119e05042148661041204e200dc001000a17cc19b8011001630cc1968b71045225f41608155143e06d40a681531c363684971906c8023002c000832d000a17cc16085f9066e000c25b8011007a006c014831516ee08a4756922f0c2639a40a98da0805300b40088001007a006c007800b065a00142f982c10bf20cdc5b98c3d045e18dc34b86951882156c0d98627007600a40dd8a210e4e46d41b880cb00ed00a625b80290b0900ee0f281e90e4e031a016c011000200f400d800f000e0cb400285f3058217e419b809f03ca00b45bb8037949a2162016c001066e001c007809f03ca004401e801b00160cb400285f3058200b40dd89fd045e18dc34b8695137e189c047850c805b4d0c014c4b70ebe1d8c3b686a70b6a3eb4104823f059235fc2138e668037001c00080050be617e419b8c5d062a30fc7918c4e8023003c0058007000a030c00085f30bf20cdc00889c5130e056c39c4011800217e419b832d002216d43b587730eda1d74380878b0e723eb49ff8955059218dc4c482290492174c019805d07ca114c8008727133210a2008c95f130a0b5401f400f8016000419680050be60b042fc833700060bc40088209280a1c54007801b007600a4167802d008212dc913878b0f1a1db437e85b5048e0934114803712bd0106020897d12b220bc4d14041859e0104618816116e101060df92051f4e1cb42db8b8e805b006c0018001065a0cdc00285f90be6)))) (q (q (ReplayFast.packedGroup 6 0x3c00183a701de0e649d58021197e045c2dc87730e2207c458d8bc3011a2fa2006c00b002600241868001000a040c00783370006003407785c7008e0e641ee93ab0032108c86f86bb002251cc01384f5292a02c43fc8cbf03f200cc0108a1901322822010c7691b4d00360028103036e24840098009061a001408181b7002e02e40b2801b001a404c07390148037184c07a9014801b00341a880170162007400280090002040c005801304120cdc0db80030036008480a804b036a287c51e937b06f900867968f17005d0076004830d0002040c19685f90b7a01ec00f401b94960b54511400d800a0024000810328f6002c009830d066e0cb40db80030d321a5c82a8637023617e42f98049002a10a42c68f17005e003451182d5148229745238a05076a0682006ca5905aa289a005c01300120c340008005020606dc07b8017016e02d405c80bf001a4054309901301de3c5ca01806b0b3251ec2fc85670176088400d86831dee002c800812f13a5002e00080050206004c00680f70012405430985991dbe0c3400d8683290206dc809856701de0cb4005401b800a00040818013001a03dc00490150c26166c8098f170b32159c0db940301de51ec05d801700d617e411091611dbe000c34785f3016e02e419b832d00361b9c80090990015006e308865c802700241868001000a040c19b832d09021c5408390550f5a008c012868322a60a0c2de81c4801b001408180f7002e03d407380091e5a02e4058830d0412000419681b7001a159c3d6819700c65124799863707ca4ecc2ed804b00f62b0c1ff8ac4801b001408180f7002e03d40048f2d036a02dc00080b9016a02fc0588003001a0c3419b81b7023617e42f9804908520e6400c869100261aec0a18cbf27c619f4a4a81f70c6a07e43788637150a091453140138176004a00cc54d0a9e087200bc009061a00040028103065a06dc00b868f0aa2153400c811b090202ec2fc85f30026012480d9015085201f44424019800a005c2a7800102060cb4001856720aa126c2cc86130352405429081070e29005e000800502060cb400b90550936450200bc0110012000400281030d2217141868337065a06dc08d8481017617cc00980150c26132480a807d033a078457080be802b166c79680348027011c1cc821d1dfe0882008c001000a040c19b86ef28f6046c1e2842300e61252004c00900020014377811b02060cdc640854d0022125421184928023000400280090dde040c08d93e30bf20cb45e98c81001e0cdc0db8003016202dc05a81671e36039c07688cf01ee2b5c0098011002a29fc53889db158604ac35240158002000c00281b7066e003c00486ef023617cc05881430a9a137405a80b702ce03b417f8035074e3c6c467800d00222a7c93485b2802300440064013800a00243778001023602c465f4011953e0b4465f8a6c801300040028103066e0cb4001830f0d020bfc18082fd0e2a069487e811b0022109c80980090036006400980b1016e03b438b80170065004e000800502060044809830f05fa0c040d2801500560bfc1968715066e002400d80190006004c00bc02f1d1604bc4fc947d13cd00560008337065a0014081807d184607842c6818e8027040c009401180020014081830f0d020cb4180871521fa046c17e800f066e00440ce84dd004203dc4678001066e4234949869680230004081830f05fa0cb419b800300220bc4018801710360084019401180020014081830f0d020cb4180871521fa046c20582fd034a037c17f800f066e15f40018011003a005477f8efd11d6006423a81cd08520a7c48388cf0716003407b805500fe036c36f80e3179a043c08a80371b4235dc6d78db51afa01440164015801e233c000800502060c3c19683010e2a0054008804505fa06dc07b901501ce3cdc0548c02802b00040028103061e0bfc180832d01be1a0438a90fd0236004400e808308160bf40d2800f066e000c2148907002a0e2c1f880290aa2493c05e91ff05160a7c52788cf001a03dc56d8aa51516015403f80db021e045436f82d9006e36846bb8d951b6a07bc241804e806f23540f9882a805b066404040298206003c05380e7004201d200ec39b0ff610a2008c001000a040c1878681065a0c0438a90fd02360bf40d280df036e0074008839b20063ee4214401d800200140818337065a000c2a78edf11d6063c55a81cc802300040028103061e0bfc17e8681065a0c0438a801b0032069433f800f003a0afc34788cf031e004200ec001000a040c18782ff05fa1a0419683010e2a43f400d8019023617e400780030c6a493c467801080370bf417f82950e7610b2008c0f703463a2c08989d0801f0004196800502060b0416185f30f5a007a002c00106720012004c00300122b84351400b890203dc56d8abf00ca29ea004c0030d4600c415c8696800f2b8417e80030d321a5c1a4888d21560632002c0110036007400080050bf2002c0088007065a17cc1608337001231545508c57018a1aa2004c011001200440c3801d000200142fc800b000e0cb42f982c1066e003c0f28029005a00dc684402d80020cdc00285f90be6001c00580110006061c007802902221c743958777005a26f468880e523c500b60008337000a17e4003800b0022061c014801d045248fc31b93268053) (ReplayFast.packedGroup 3 0xc34000800502060cb42f9801f008602ba003c005036e002400b80b90162007408180130036003400186010022001c00c8025001e404c796806b0b3616642b380bb0442458402c812e801f002c009800f00460082012c0b501621aec0a1949503f1008e00b8013001200040028103000602c400e8601036e0c3405c81650036002c19b8127085201242b3860b1e664f6c089805680333c5c3e190148023000c00080050206005c058801d0c0206dc004830d0026006c0068337065a1c4c0639055009200641cc93ab002232fc17840198852404c796812e8023001400b8001066e02c400e800b0026002418682090206)) (q (ReplayFast.packedGroup 2 0x3340e49092800700040028103001a002c19b81b70006001c008898105aa26da008c00d000e00140818001001e17e40048209036e26cc00885b5136100460058009041200040818337065a000c3b98701048e08a44b1926912a9003e0068001000a040c19b832d0006007c04a86011b220072006c0130012) (q (ReplayFast.packedGroup 1 0x3400785f900063bfc9f18e4511d650144688567012d000e00080050206003c2fc800d00120c3419b832d036e000c6ed85510dd201cc09380bb002a) (ReplayFast.packedGroup 0 0x200140db8009061a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32357 : (runProg 6 (evenMask 217) (s32357,get4 s32357 0) p32357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h44 h46 h52 h54 h61 h64 h74 h84 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u30 := (R u62 (R u61 Z3183 61) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R (R u61 (R Z5939 u44 44) 61) u108 108)
  have u10 := (R (R (R u61 (R Z6155 u44 44) 61) u74 74) u108 108)
  have u92 := (R (R u61 (R (R Z6555 u28 28) u44 44) 61) u108 108)
  have u116 := (R (R u61 (R (R Z6695 u44 44) u52 52) 61) u108 108)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s32357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4130 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,(R (R Z5561 u29 29) u45 45),Z1813,Z1813⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7017,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4438 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5098 u53 53) u84 84),Z1103,Z1103⟩,⟨Z1976,(R Z5668 u53 53),Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R (R Z7483 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4698,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5215,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2131,(R Z5820 u45 45),Z2131,Z2131⟩,Z3515⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4830 u45 45),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u92 Z1637 92),Z5447,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6780,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4174 u53 53) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),Z4981,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1854 116),(R Z5584 u29 29),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2800 126),Z7241,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z292,Z4486,Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5120 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4743 u45 45),Z493,Z493⟩,⟨(R u92 Z1373 92),Z5237,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z5858 u53 53),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3579⟩,⟨⟨(R u71 Z733 71),Z4852,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R Z5484 u45 45) u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4316 u29 29),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5009,Z973,Z973⟩,⟨Z1919,(R Z5613 u53 53),Z1919,Z1919⟩,⟨(R u127 Z2853 127),Z7298,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4542,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5141 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,(R Z5734 u53 53),Z2053,Z2053⟩,⟨Z3384,(R (R Z7714 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z540,(R Z4765 u84 84),Z540,Z540⟩,⟨Z1485,Z5274,Z1485,Z1485⟩,⟨(R Z2346 u125 125),(R (R u61 (R Z6435 u44 44) 61) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3658⟩,⟨⟨Z779,Z4886,Z779,Z779⟩,⟨Z1744,(R (R Z5517 u29 29) u53 53),Z1744,Z1744⟩,⟨Z2596,Z6903,Z2596,Z2596⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4378 u29 29),Z161,Z161⟩,⟨Z1064,(R Z5052 u53 53),Z1064,Z1064⟩,⟨Z1955,Z5640,Z1955,Z1955⟩,⟨Z2888,Z7412,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),(R Z4631 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R Z5166 u45 45) u84 84),Z1210,Z1210⟩,⟨Z2076,Z5768,Z2076,Z2076⟩,⟨Z3446,(R (R Z7827 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z620 u29 29),(R Z4809 u53 53),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u127 Z1586 127),(R Z5420 u29 29),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2428,Z6723,Z2428,Z2428⟩,Z3760⟩,⟨⟨Z805,(R Z4919 u84 84),Z805,Z805⟩,⟨Z1763,(R Z5535 u29 29),Z1763,Z1763⟩,⟨Z2651,Z6937,Z2651,Z2651⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4142 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z4966 u29 29),Z864,Z864⟩,⟨Z1817,(R Z5566 u29 29),Z1817,Z1817⟩,⟨Z2746,Z7173,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4451,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R (R Z5104 u29 29) u84 84),Z1109,Z1109⟩,⟨(R u7 Z1987 7),Z5673,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7505,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4710 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5220,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5838,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3524⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4834 u53 53),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5454,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6787,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4198 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z4986,Z926,Z926⟩,⟨(R Z1866 u108 108),(R Z5594 u53 53),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2809 126),Z7266,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z296,(R Z4498 u53 53),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5125 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2024,(R Z5702 u53 53),Z2024,Z2024⟩,⟨Z3337,(R (R Z7614 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z500,Z4748,Z500,Z500⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5242,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2241 u123 123),(R u61 Z6059 61),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3614⟩,⟨⟨(R u71 Z742 71),Z4861,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,Z5491,Z1713,Z1713⟩,⟨(R u121 Z2548 121),(R (R Z6852 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4328,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5032 u45 45) u53 53),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,(R Z5621 u53 53),Z1924,Z1924⟩,⟨Z2857,(R (R Z7303 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z331 71),Z4566,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5145 u84 84),Z1182,Z1182⟩,⟨Z2061,(R Z5739 u53 53),Z2061,Z2061⟩,⟨Z3390,(R (R Z7729 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z545,Z4771,Z545,Z545⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5294 u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R u61 Z6611 61),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3675⟩,⟨⟨Z788,Z4891,Z788,Z788⟩,⟨Z1751,(R Z5522 u29 29),Z1751,Z1751⟩,⟨(R Z2611 u122 122),Z6911,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z3996 u29 29)⟩⟩,⟨⟨⟨Z178,(R Z4396 u29 29),Z178,Z178⟩,⟨Z1073,(R Z5062 u84 84),Z1073,Z1073⟩,⟨Z1961,(R Z5647 u53 53),Z1961,Z1961⟩,⟨(R u116 Z2905 116),(R (R Z7419 u44 44) u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4654,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R Z5172 u84 84),Z1223,Z1223⟩,⟨Z2080,(R Z5775 u53 53),Z2080,Z2080⟩,⟨Z3470,(R (R Z7845 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z632,(R Z4815 u29 29),Z632,Z632⟩,⟨(R u127 Z1594 127),(R Z5425 u29 29),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2435 127),Z6748,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3764⟩,⟨⟨Z809,Z4925,Z809,Z809⟩,⟨Z1770,(R Z5539 u29 29),Z1770,Z1770⟩,⟨(R u116 Z2693 116),(R (R Z6942 u44 44) u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4066 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R (R Z4971 u29 29) u45 45),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1825,(R Z5570 u29 29),Z1825,Z1825⟩,⟨Z2758,Z7203,Z2758,Z2758⟩⟩,⟨⟨Z269,(R Z4456 u53 53),Z269,Z269⟩,⟨Z1118,(R (R Z5109 u29 29) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5681 u45 45),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7532,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u10 Z447 10),(R Z4733 u84 84),(R u10 Z447 10),(R u10 Z447 10)⟩,⟨Z1341,(R Z5225 u29 29),Z1341,Z1341⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5844,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,Z3534⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4841 u45 45),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5460 u53 53),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z6794,Z2495,Z2495⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4214,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,Z4991,Z940,Z940⟩,⟨Z1900,Z5602,Z1900,Z1900⟩,⟨(R u126 Z2816 126),(R (R Z7274 u44 44) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4503,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5130 u45 45) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z5713 u53 53),Z2041,Z2041⟩,⟨Z3353,Z7636,Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4755 u84 84),Z515,Z515⟩,⟨(R u92 Z1427 92),(R Z5254 u53 53),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2330,(R u61 Z6307 61),Z2330,Z2330⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R Z4877 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5499 u53 53),Z1724,Z1724⟩,⟨Z2560,(R (R Z6865 u44 44) u108 108),Z2560,Z2560⟩,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4346,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5038 u53 53),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1937,(R (R Z5628 u45 45) u53 53),Z1937,Z1937⟩,⟨Z2863,Z7370,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),Z4578,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5151 u84 84),Z1197,Z1197⟩,⟨Z2068,Z5744,Z2068,Z2068⟩,⟨Z3422,(R (R Z7783 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z551,Z4781,Z551,Z551⟩,⟨Z1553,(R Z5299 u53 53),Z1553,Z1553⟩,⟨(R u126 Z2390 126),(R (R u61 (R Z6675 u44 44) 61) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3710⟩,⟨⟨Z797,(R Z4904 u84 84),Z797,Z797⟩,⟨Z1755,(R Z5526 u29 29),Z1755,Z1755⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6923,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,Z4010⟩⟩,⟨⟨⟨Z189,(R (R Z4408 u29 29) u53 53),Z189,Z189⟩,⟨Z1077,(R Z5067 u84 84),Z1077,Z1077⟩,⟨Z1966,(R Z5655 u45 45),Z1966,Z1966⟩,⟨Z2914,(R (R Z7440 u44 44) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z367 71),Z4666,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1230 u84 84),(R (R Z5179 u53 53) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2115 121),Z5781,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3491⟩,⟨⟨Z647,(R Z4819 u29 29),Z647,Z647⟩,⟨Z1600,Z5432,Z1600,Z1600⟩,⟨Z2440,Z6753,Z2440,Z2440⟩,Z3782⟩,⟨⟨(R u1 Z817 1),Z4930,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R Z5545 u29 29),Z1792,Z1792⟩,⟨(R u116 Z2698 116),(R (R Z6967 u44 44) u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z907 90),(R Z4976 u29 29),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5577 u29 29) u53 53),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2767 u125 125),Z7216,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z288,(R Z4481 u45 45),Z288,Z288⟩,⟨(R Z1126 u94 94),(R Z5115 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5685 u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z7557 u44 44) u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u10 Z461 10) u26 26),Z4738,(R (R u10 Z461 10) u26 26),(R (R u10 Z461 10) u26 26)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5231 u29 29) u53 53),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),Z5850,(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R Z4845 u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5469 u53 53),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6810,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4237 u53 53),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z4998 u53 53),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,Z5606,Z1908,Z1908⟩,⟨(R Z2848 u53 53),(R (R Z7283 u44 44) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z322 71),Z4534,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5135 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,(R Z5721 u53 53),Z2047,Z2047⟩,⟨Z3373,(R (R Z7674 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z531,(R Z4759 u84 84),Z531,Z531⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5263,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2339,(R (R u61 (R Z6335 u44 44) 61) u108 108),Z2339,Z2339⟩,Z3645⟩,⟨⟨Z770,(R Z4881 u45 45),Z770,Z770⟩,⟨Z1739,(R Z5510 u29 29),Z1739,Z1739⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6878 u44 44) u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4362,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5044,Z1054,Z1054⟩,⟨Z1951,(R Z5634 u53 53),Z1951,Z1951⟩,⟨(R u127 Z2868 127),Z7398,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4606 u53 53),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1202,(R Z5159 u84 84),Z1202,Z1202⟩,⟨Z2072,Z5754,Z2072,Z2072⟩,⟨Z3428,(R (R Z7808 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u92 Z580 92),Z4802,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5307 u53 53),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2396,Z6717,Z2396,Z2396⟩,Z3722⟩,⟨⟨Z801,(R Z4914 u84 84),Z801,Z801⟩,⟨Z1759,(R Z5530 u29 29),Z1759,Z1759⟩,⟨(R u116 Z2643 116),Z6927,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4026⟩⟩,⟨⟨⟨Z194,Z4422,Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5091 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1972,Z5661,Z1972,Z1972⟩,⟨(R u116 Z2923 116),(R (R Z7464 u44 44) u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z386,Z4682,Z386,Z386⟩,⟨(R Z1234 u84 84),(R Z5190 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2123 121),Z5802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3506⟩,⟨⟨Z652,(R Z4823 u29 29),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5439 u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2446 127),Z6763,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3787⟩,⟨⟨(R u65 Z845 65),Z4934,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5549 u29 29),Z1797,Z1797⟩,⟨(R u116 Z2706 116),(R (R Z6988 u44 44) u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4106 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4134 u29 29) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z4962 u53 53),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7018 u44 44) u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4442,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5099 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5669,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z7485 u44 44) u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4699,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),Z5216,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R (R Z5824 u45 45) u53 53),Z2136,Z2136⟩,Z3517⟩,⟨⟨Z680,Z4831,Z680,Z680⟩,⟨(R u92 Z1638 92),(R Z5450 u53 53),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6781,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4178 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z4983 u45 45),Z917,Z917⟩,⟨(R u116 Z1856 116),Z5589,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2803 126),(R (R Z7244 u44 44) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z293,Z4490,Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z5121 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R Z5698 u53 53),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,Z7607,Z3321,Z3321⟩⟩,⟨⟨Z496,Z4745,Z496,Z496⟩,⟨(R u92 Z1375 92),(R Z5239 u45 45),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z5864 u53 53),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3606⟩,⟨⟨(R u71 Z736 71),Z4853,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5486 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,Z5014,Z976,Z976⟩,⟨Z1920,Z5614,Z1920,Z1920⟩,⟨Z2854,Z7299,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),Z4546,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5142 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z5735,Z2057,Z2057⟩,⟨Z3385,(R (R Z7719 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z541,(R Z4766 u84 84),Z541,Z541⟩,⟨Z1487,(R Z5286 u45 45),Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R u61 Z6503 61),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3663⟩,⟨⟨Z780,Z4887,Z780,Z780⟩,⟨Z1746,(R Z5518 u29 29),Z1746,Z1746⟩,⟨(R u116 Z2598 116),Z6905,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3982⟩⟩,⟨⟨⟨Z162,(R Z4382 u29 29),Z162,Z162⟩,⟨Z1067,(R (R Z5059 u29 29) u84 84),Z1067,Z1067⟩,⟨Z1956,Z5641,Z1956,Z1956⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7415,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4634 u45 45) u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R (R (R Z5168 u45 45) u53 53) u84 84),Z1212,Z1212⟩,⟨Z2077,Z5769,Z2077,Z2077⟩,⟨Z3452,(R (R Z7829 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z628,Z4810,Z628,Z628⟩,⟨(R u127 Z1588 127),(R Z5421 u29 29),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),Z6725,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3761⟩,⟨⟨Z806,Z4922,Z806,Z806⟩,⟨Z1764,(R Z5536 u29 29),Z1764,Z1764⟩,⟨Z2652,Z6938,Z2652,Z2652⟩,(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4145 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z4967 u29 29),Z877,Z877⟩,⟨Z1818,(R Z5567 u29 29),Z1818,Z1818⟩,⟨Z2748,Z7181,Z2748,Z2748⟩⟩,⟨⟨Z247,(R Z4453 u53 53),Z247,Z247⟩,⟨Z1112,(R (R Z5105 u29 29) u84 84),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5675,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z7508 u44 44) u108 108),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4714 u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5222 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z5839 u53 53),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,Z3525⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4835,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1659,(R Z5456 u45 45),Z1659,Z1659⟩,⟨Z2482,Z6788,Z2482,Z2482⟩,Z3827⟩⟩,⟨⟨⟨Z35,(R Z4200 u29 29),Z35,Z35⟩,⟨Z928,(R Z4987 u53 53),Z928,Z928⟩,⟨(R Z1893 u45 45),Z5596,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2812 126),Z7267,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,(R Z4499 u53 53),Z297,Z297⟩,⟨(R u7 Z1143 7),(R Z5127 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z5703 u53 53),Z2030,Z2030⟩,⟨Z3339,(R (R Z7619 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z503,Z4749,Z503,Z503⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5243 u53 53),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2322,(R (R u61 (R Z6219 u44 44) 61) u108 108),Z2322,Z2322⟩,Z3615⟩,⟨⟨(R u71 Z745 71),Z4863,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1714,Z5492,Z1714,Z1714⟩,⟨(R u121 Z2550 121),Z6857,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4330,Z88,Z88⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5033 u45 45),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1925,Z5622,Z1925,Z1925⟩,⟨(R u127 Z2859 127),Z7313,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4570,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R Z5146 u84 84),Z1193,Z1193⟩,⟨Z2062,Z5740,Z2062,Z2062⟩,⟨Z3413,(R (R Z7772 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z546,Z4772,Z546,Z546⟩,⟨(R (R Z1497 u94 94) u125 125),Z5295,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R (R u61 (R Z6615 u44 44) 61) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3679⟩,⟨⟨Z791,(R Z4894 u53 53),Z791,Z791⟩,⟨Z1752,(R Z5523 u29 29),Z1752,Z1752⟩,⟨Z2613,Z6912,Z2613,Z2613⟩,Z3998⟩⟩,⟨⟨⟨Z180,(R Z4398 u29 29),Z180,Z180⟩,⟨Z1074,(R Z5063 u84 84),Z1074,Z1074⟩,⟨Z1962,(R Z5648 u53 53),Z1962,Z1962⟩,⟨Z2908,Z7427,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z364 71),Z4655,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R (R Z5174 u53 53) u84 84),Z1224,Z1224⟩,⟨Z2081,Z5777,Z2081,Z2081⟩,Z3471⟩,⟨⟨Z635,(R Z4816 u29 29),Z635,Z635⟩,⟨(R u127 Z1595 127),(R (R Z5427 u29 29) u53 53),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2437 127),Z6749,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3775⟩,⟨⟨Z810,Z4926,Z810,Z810⟩,⟨Z1773,(R Z5540 u29 29),Z1773,Z1773⟩,⟨(R u116 Z2694 116),(R (R Z6955 u44 44) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4068 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4152 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z895 90),(R Z4972 u29 29),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1831,(R (R Z5573 u29 29) u53 53),Z1831,Z1831⟩,⟨Z2761,Z7204,Z2761,Z2761⟩⟩,⟨⟨Z270,Z4458,Z270,Z270⟩,⟨Z1121,(R (R (R Z5111 u29 29) u53 53) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z5682 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3257 127),(R (R Z7542 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u10 Z453 10),Z4734,(R u10 Z453 10),(R u10 Z453 10)⟩,⟨Z1358,(R (R Z5227 u29 29) u45 45),Z1358,Z1358⟩,⟨Z2189,Z5845,Z2189,Z2189⟩,Z3545⟩,⟨⟨(R u7 Z707 7),Z4842,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5461,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6795,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4218,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R Z4994 u45 45),Z958,Z958⟩,⟨Z1902,Z5603,Z1902,Z1902⟩,⟨(R u126 Z2818 126),Z7275,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4506,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5131 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5714,Z2042,Z2042⟩,⟨Z3355,(R (R Z7639 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z518,(R Z4756 u84 84),Z518,Z518⟩,⟨(R u92 Z1430 92),Z5255,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2332,(R u61 Z6319 61),Z2332,Z2332⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R Z4878 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5503 u53 53),Z1726,Z1726⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6869,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4354 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),Z5039,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5630 u45 45),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2864,(R (R Z7373 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),Z4582,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R (R Z5153 u53 53) u84 84),Z1198,Z1198⟩,⟨Z2069,Z5745,Z2069,Z2069⟩,⟨Z3424,(R (R Z7787 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u10 Z557 10),(R Z4799 u29 29),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨Z1558,Z5300,Z1558,Z1558⟩,⟨(R u126 Z2391 126),(R (R u61 (R Z6699 u44 44) 61) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3713⟩,⟨⟨Z798,(R (R Z4907 u29 29) u84 84),Z798,Z798⟩,⟨Z1756,(R Z5527 u29 29),Z1756,Z1756⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6924,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,Z4014⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4410 u29 29),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R Z5069 u53 53) u84 84),Z1079,Z1079⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u116 Z2916 116),Z7454,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4674,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),(R Z5180 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5783 u53 53),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498⟩,⟨⟨Z649,(R Z4820 u29 29),Z649,Z649⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6757,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3783⟩,⟨⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,(R Z5546 u29 29),Z1793,Z1793⟩,⟨(R u116 Z2700 116),Z6976,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4166 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z908 90),(R Z4977 u29 29),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1845,(R Z5578 u29 29),Z1845,Z1845⟩,⟨(R Z2769 u125 125),(R (R Z7223 u44 44) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z289,(R Z4482 u45 45),Z289,Z289⟩,⟨(R Z1127 u94 94),(R Z5116 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2013 71),(R Z5689 u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7581,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u10 Z462 10),Z4739,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u92 Z1368 92),(R Z5232 u29 29),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2226,(R Z5853 u53 53),Z2226,Z2226⟩,Z3572⟩,⟨⟨(R u7 Z722 7),Z4846,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5470,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6811,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3859⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4242,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z968 u84 84),Z5000,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1909,Z5610,Z1909,Z1909⟩,⟨(R Z2850 u63 63),(R (R Z7289 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4535,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5136 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,(R Z5726 u45 45),Z2048,Z2048⟩,⟨Z3375,Z7698,Z3375,Z3375⟩⟩,⟨⟨Z532,(R (R Z4760 u45 45) u84 84),Z532,Z532⟩,⟨(R u92 Z1439 92),(R Z5264 u53 53),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2342 u125 125),(R u61 Z6347 61),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3647⟩,⟨⟨Z771,Z4883,Z771,Z771⟩,⟨Z1740,(R (R Z5513 u29 29) u45 45),Z1740,Z1740⟩,⟨(R u116 Z2589 116),(R (R Z6880 u44 44) u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4372 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z5047 u53 53),Z1056,Z1056⟩,⟨Z1952,Z5635,Z1952,Z1952⟩,⟨(R u127 Z2869 127),Z7400,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4610,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,(R (R Z5161 u53 53) u84 84),Z1205,Z1205⟩,⟨Z2073,(R Z5757 u53 53),Z2073,Z2073⟩,⟨Z3430,(R (R Z7812 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u92 Z589 92),Z4803,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1581,(R Z5308 u53 53),Z1581,Z1581⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,Z3756⟩,⟨⟨Z802,(R Z4915 u84 84),Z802,Z802⟩,⟨Z1760,(R Z5532 u29 29),Z1760,Z1760⟩,⟨(R u116 Z2645 116),(R (R Z6928 u44 44) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4426,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5094 u45 45) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1973,(R Z5664 u45 45),Z1973,Z1973⟩,⟨(R Z2928 u128 128),Z7469,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z387,Z4686,Z387,Z387⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5209,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2125 121),Z5804,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3509⟩,⟨⟨(R u10 Z653 10),Z4826,(R u10 Z653 10),(R u10 Z653 10)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5440,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2449,Z6764,Z2449,Z2449⟩,Z3789⟩,⟨⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5552 u29 29),Z1799,Z1799⟩,⟨(R u116 Z2709 116),(R (R Z7005 u44 44) u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4136 u29 29) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4963,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,(R (R Z5563 u29 29) u45 45),Z1815,Z1815⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z7027 u44 44) u108 108),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4446,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R Z5102 u29 29) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z5670,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7490,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),Z4700,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5218 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R Z5832 u45 45) u53 53),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3519⟩,⟨⟨Z682,Z4832,Z682,Z682⟩,⟨Z1640,Z5451,Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),Z6782,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z4984,Z919,Z919⟩,⟨(R u116 Z1860 116),(R Z5590 u45 45),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2806 126),(R (R Z7261 u44 44) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z294,Z4495,Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R Z5123 u53 53) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5699,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R (R Z7608 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z497,Z4746,Z497,Z497⟩,⟨Z1378,Z5240,Z1378,Z1378⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z5869 u53 53),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3611⟩,⟨⟨(R u71 Z739 71),Z4854,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨(R u121 Z2544 121),(R (R Z6825 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5017 u53 53),Z982,Z982⟩,⟨Z1921,Z5615,Z1921,Z1921⟩,⟨Z2855,Z7300,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),Z4554,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5143 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z5736,Z2058,Z2058⟩,⟨Z3386,(R (R Z7723 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z543,Z4769,Z543,Z543⟩,⟨Z1490,(R (R Z5288 u45 45) u53 53),Z1490,Z1490⟩,⟨(R u126 Z2377 126),(R (R u61 (R Z6519 u44 44) 61) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3670⟩,⟨⟨Z785,Z4889,Z785,Z785⟩,⟨Z1749,(R Z5519 u29 29),Z1749,Z1749⟩,⟨(R u116 Z2599 116),Z6906,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3990⟩⟩,⟨⟨⟨Z163,(R Z4386 u29 29),Z163,Z163⟩,⟨Z1070,(R Z5060 u84 84),Z1070,Z1070⟩,⟨Z1957,(R Z5643 u53 53),Z1957,Z1957⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7416,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4642 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,(R (R Z5169 u45 45) u84 84),Z1217,Z1217⟩,⟨Z2078,(R Z5770 u53 53),Z2078,Z2078⟩,⟨Z3455,(R (R Z7837 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z629,(R Z4813 u29 29),Z629,Z629⟩,⟨(R u127 Z1589 127),(R (R Z5423 u29 29) u45 45),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2431,Z6726,Z2431,Z2431⟩,Z3762⟩,⟨⟨Z807,(R Z4923 u29 29),Z807,Z807⟩,⟨Z1765,(R Z5537 u29 29),Z1765,Z1765⟩,⟨Z2655,Z6939,Z2655,Z2655⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u26 26),(R Z4968 u29 29),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1819,(R (R Z5568 u29 29) u53 53),Z1819,Z1819⟩,⟨Z2749,Z7195,Z2749,Z2749⟩⟩,⟨⟨Z267,(R Z4454 u53 53),Z267,Z267⟩,⟨Z1114,(R (R (R Z5107 u29 29) u45 45) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5676 u53 53),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7513,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4716 u53 53),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5223 u29 29),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5840,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,Z3528⟩,⟨⟨(R Z702 u94 94),Z4838,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z5457,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,(R (R Z6789 u44 44) u108 108),Z2484,Z2484⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4202,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z4988,Z932,Z932⟩,⟨(R (R Z1897 u45 45) u53 53),Z5598,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u126 Z2813 126),(R (R Z7268 u44 44) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,(R Z4500 u53 53),Z298,Z298⟩,⟨(R u7 Z1146 7),(R Z5128 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,Z5705,Z2035,Z2035⟩,⟨Z3351,(R (R Z7623 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z512,(R Z4751 u84 84),Z512,Z512⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5250 u45 45),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2323,(R u61 Z6271 61),Z2323,Z2323⟩,Z3616⟩,⟨⟨(R u71 Z746 71),Z4865,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R Z5495 u53 53),Z1720,Z1720⟩,⟨(R u121 Z2551 121),Z6858,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4338 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z5036,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1928,(R Z5626 u45 45),Z1928,Z1928⟩,⟨(R u127 Z2860 127),(R (R Z7316 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4571,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1194,(R (R Z5149 u45 45) u84 84),Z1194,Z1194⟩,⟨Z2064,Z5741,Z2064,Z2064⟩,⟨Z3415,Z7777,Z3415,Z3415⟩⟩,⟨⟨(R u10 Z547 10),Z4777,(R u10 Z547 10),(R u10 Z547 10)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5296,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R (R u61 (R Z6639 u44 44) 61) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3689⟩,⟨⟨Z794,Z4895,Z794,Z794⟩,⟨Z1753,(R (R Z5524 u29 29) u45 45),Z1753,Z1753⟩,⟨Z2632,(R (R Z6913 u44 44) u108 108),Z2632,Z2632⟩,Z4002⟩⟩,⟨⟨⟨Z185,(R Z4400 u29 29),Z185,Z185⟩,⟨Z1075,(R (R Z5065 u45 45) u84 84),Z1075,Z1075⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨(R u116 Z2910 116),(R (R Z7430 u44 44) u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4658 u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1228,(R Z5175 u84 84),Z1228,Z1228⟩,⟨Z2082,(R Z5779 u53 53),Z2082,Z2082⟩,Z3472⟩,⟨⟨Z644,(R Z4817 u29 29),Z644,Z644⟩,⟨(R u127 Z1597 127),(R Z5428 u29 29),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2438,Z6751,Z2438,Z2438⟩,Z3776⟩,⟨⟨Z811,Z4927,Z811,Z811⟩,⟨Z1787,(R (R Z5543 u29 29) u45 45),Z1787,Z1787⟩,⟨(R u116 Z2695 116),Z6960,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4154 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z4973 u29 29),Z897,Z897⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5574 u29 29),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2764,Z7208,Z2764,Z2764⟩⟩,⟨⟨Z285,Z4462,Z285,Z285⟩,⟨(R Z1123 u94 94),(R (R Z5112 u29 29) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5683 u45 45) u53 53),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7547,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u10 Z455 10),Z4736,(R u10 Z455 10),(R u10 Z455 10)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5228 u29 29),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2207,(R Z5847 u53 53),Z2207,Z2207⟩,Z3546⟩,⟨⟨(R u7 Z710 7),Z4843,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6802 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3832⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4230,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z964 u84 84),Z4995,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,(R Z5604 u53 53),Z1903,Z1903⟩,⟨Z2821,Z7278,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z320 71),Z4518,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5132 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2043,Z5715,Z2043,Z2043⟩,⟨Z3357,Z7668,Z3357,Z3357⟩⟩,⟨⟨Z519,(R Z4757 u84 84),Z519,Z519⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5260 u45 45),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2334,(R u61 Z6323 61),Z2334,Z2334⟩,Z3620⟩,⟨⟨Z758,(R (R Z4879 u45 45) u53 53),Z758,Z758⟩,⟨Z1729,(R Z5504 u53 53),Z1729,Z1729⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z6870 u44 44) u108 108),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4356 u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z5040,Z1051,Z1051⟩,⟨(R (R Z1949 u46 46) u54 54),Z5632,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z7378,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4594,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1200,(R Z5154 u84 84),Z1200,Z1200⟩,⟨Z2070,(R Z5748 u53 53),Z2070,Z2070⟩,⟨Z3425,(R (R Z7799 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4800,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1559,Z5304,Z1559,Z1559⟩,⟨(R u126 Z2393 126),Z6715,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3716⟩,⟨⟨Z799,(R Z4908 u84 84),Z799,Z799⟩,⟨Z1757,(R (R Z5528 u29 29) u53 53),Z1757,Z1757⟩,⟨(R u116 Z2640 116),Z6925,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4018 u45 45)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4414 u29 29),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1082,(R Z5071 u84 84),Z1082,Z1082⟩,⟨Z1969,(R Z5659 u53 53),Z1969,Z1969⟩,⟨(R u116 Z2917 116),(R (R Z7457 u44 44) u108 108),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4675,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,(R (R Z5187 u53 53) u84 84),Z1232,Z1232⟩,⟨(R u121 Z2119 121),Z5786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500⟩,⟨⟨Z650,(R Z4821 u29 29),Z650,Z650⟩,⟨Z1614,Z5436,Z1614,Z1614⟩,⟨(R u127 Z2443 127),Z6758,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3784⟩,⟨⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R (R Z5547 u29 29) u53 53),Z1794,Z1794⟩,⟨(R u116 Z2703 116),(R (R Z6978 u44 44) u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z4979,Z909,Z909⟩,⟨(R u116 Z1847 116),(R (R Z5581 u29 29) u53 53),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2770 u125 125),Z7227,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z290,(R Z4483 u45 45),Z290,Z290⟩,⟨(R Z1128 u94 94),(R Z5117 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5694 u53 53),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7583,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R u10 Z464 10) u26 26),Z4740,(R (R u10 Z464 10) u26 26),(R (R u10 Z464 10) u26 26)⟩,⟨(R u92 Z1370 92),(R Z5233 u29 29),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2228,Z5854,Z2228,Z2228⟩,Z3574⟩,⟨⟨(R u7 Z723 7),Z4847,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5475,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6812,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5006,Z969,Z969⟩,⟨Z1911,Z5611,Z1911,Z1911⟩,⟨(R (R Z2851 u53 53) u63 63),Z7294,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4536,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5138 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2050,(R (R Z5728 u45 45) u53 53),Z2050,Z2050⟩,⟨Z3378,(R (R Z7708 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z535,(R Z4761 u84 84),Z535,Z535⟩,⟨(R u92 (R Z1445 u84 84) 92),Z5270,(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,⟨(R Z2344 u125 125),(R u61 Z6419 61),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3653⟩,⟨⟨Z774,Z4884,Z774,Z774⟩,⟨Z1741,(R Z5514 u29 29),Z1741,Z1741⟩,⟨(R u116 Z2590 116),Z6901,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3974⟩⟩,⟨⟨⟨Z141,(R Z4374 u29 29),Z141,Z141⟩,⟨Z1058,Z5048,Z1058,Z1058⟩,⟨Z1953,Z5638,Z1953,Z1953⟩,⟨Z2874,Z7404,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z341 7),Z4614,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R Z5162 u84 84),Z1206,Z1206⟩,⟨Z2074,(R Z5761 u45 45),Z2074,Z2074⟩,⟨Z3439,(R (R Z7814 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4806,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1582,(R Z5418 u29 29),Z1582,Z1582⟩,⟨Z2406,Z6719,Z2406,Z2406⟩,Z3757⟩,⟨⟨Z803,(R (R Z4917 u53 53) u84 84),Z803,Z803⟩,⟨Z1761,(R Z5533 u29 29),Z1761,Z1761⟩,⟨(R u116 Z2646 116),Z6933,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4034 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4430,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5095 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1974,Z5665,Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z4694 u53 53),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5210,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2126 121),(R Z5818 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3510⟩,⟨⟨(R u10 Z657 10),Z4827,(R u10 Z657 10),(R u10 Z657 10)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5443,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R (R Z6775 u44 44) u108 108),Z2454,Z2454⟩,Z3792⟩,⟨⟨(R u65 Z849 65),Z4953,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R Z5559 u29 29) u45 45),Z1805,Z1805⟩,⟨(R u116 Z2713 116),Z7009,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4138 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z4964,Z859,Z859⟩,⟨Z1816,(R (R Z5564 u29 29) u45 45),Z1816,Z1816⟩,⟨(R u116 (R Z2718 u84 84) 116),(R (R Z7031 u44 44) u108 108),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5103 u29 29) u84 84),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5672 u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z7497 u44 44) u108 108),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z5219,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,(R (R Z5833 u45 45) u53 53),Z2167,Z2167⟩,Z3521⟩,⟨⟨Z693,Z4833,Z693,Z693⟩,⟨(R u92 Z1649 92),Z5452,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6786,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4194,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,Z4985,Z922,Z922⟩,⟨(R u116 Z1863 116),Z5593,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2807 126),Z7265,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z295,(R Z4497 u53 53),Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5124 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7613,Z3335,Z3335⟩⟩,⟨⟨Z499,(R Z4747 u53 53),Z499,Z499⟩,⟨(R Z1393 u123 123),Z5241,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R u61 (R Z6015 u44 44) 61) u108 108),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3613⟩,⟨⟨(R u71 Z740 71),Z4856,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z5490 u53 53),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5018,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1923,Z5619,Z1923,Z1923⟩,⟨(R u127 Z2856 127),Z7302,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4564,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R (R Z5144 u53 53) u84 84),Z1177,Z1177⟩,⟨Z2059,Z5738,Z2059,Z2059⟩,⟨Z3388,(R (R Z7727 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z544,(R Z4770 u29 29),Z544,Z544⟩,⟨(R (R Z1495 u94 94) u125 125),Z5293,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R (R u61 (R Z6587 u44 44) 61) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3672⟩,⟨⟨Z787,(R Z4890 u53 53),Z787,Z787⟩,⟨Z1750,(R Z5521 u29 29),Z1750,Z1750⟩,⟨(R u116 Z2602 116),Z6909,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z3994 u29 29)⟩⟩,⟨⟨⟨Z164,(R Z4394 u29 29),Z164,Z164⟩,⟨Z1072,(R Z5061 u84 84),Z1072,Z1072⟩,⟨Z1959,Z5644,Z1959,Z1959⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7418,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4650,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,(R (R Z5170 u45 45) u84 84),Z1222,Z1222⟩,⟨Z2079,Z5771,Z2079,Z2079⟩,⟨Z3469,(R (R Z7843 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z631,(R Z4814 u29 29),Z631,Z631⟩,⟨(R u127 Z1592 127),(R Z5424 u29 29),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2433 127),(R (R Z6727 u44 44) u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3763⟩,⟨⟨Z808,Z4924,Z808,Z808⟩,⟨Z1767,(R (R Z5538 u29 29) u53 53),Z1767,Z1767⟩,⟨(R Z2665 u123 123),Z6941,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4147 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R Z4969 u29 29),Z887,Z887⟩,⟨Z1822,(R Z5569 u29 29),Z1822,Z1822⟩,⟨Z2757,(R (R Z7198 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z268,(R Z4455 u53 53),Z268,Z268⟩,⟨Z1115,(R (R Z5108 u29 29) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R Z5680 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3207 126),(R (R Z7518 u44 44) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u10 Z444 10),Z4722,(R u10 Z444 10),(R u10 Z444 10)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5224 u29 29),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5843 u53 53),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3530⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4839,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1666 1),Z5458,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z6792,Z2489,Z2489⟩,Z3829⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4206,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z938,Z4989,Z938,Z938⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z7273,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4502,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5129 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z5712,Z2038,Z2038⟩,⟨Z3352,(R (R Z7627 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z514,(R (R Z4754 u29 29) u84 84),Z514,Z514⟩,⟨(R u92 Z1426 92),Z5253,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2325,(R u61 Z6299 61),Z2325,Z2325⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R Z4876 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5496,Z1723,Z1723⟩,⟨Z2556,(R (R Z6859 u44 44) u108 108),Z2556,Z2556⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨Z1931,(R Z5627 u45 45),Z1931,Z1931⟩,⟨(R u127 Z2862 127),Z7324,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z334,(R Z4576 u53 53),Z334,Z334⟩,⟨Z1195,(R Z5150 u84 84),Z1195,Z1195⟩,⟨Z2067,(R Z5743 u53 53),Z2067,Z2067⟩,⟨Z3417,(R (R Z7778 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u10 Z548 10),Z4779,(R u10 Z548 10),(R u10 Z548 10)⟩,⟨(R Z1499 u125 125),Z5298,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),(R (R u61 (R Z6659 u44 44) 61) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3708⟩,⟨⟨Z795,(R Z4899 u53 53),Z795,Z795⟩,⟨Z1754,(R Z5525 u29 29),Z1754,Z1754⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6919,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,Z4006⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4403 u29 29),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1076,(R Z5066 u84 84),Z1076,Z1076⟩,⟨Z1965,Z5654,Z1965,Z1965⟩,⟨(R u116 Z2911 116),Z7437,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4662,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5176 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2112 121),Z5780,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3489⟩,⟨⟨Z646,(R (R Z4818 u29 29) u45 45),Z646,Z646⟩,⟨(R u127 Z1598 127),Z5431,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2439 127),Z6752,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R Z4929 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5544 u29 29),Z1788,Z1788⟩,⟨(R u116 Z2697 116),Z6963,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4158 u45 45) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z899 90),(R (R Z4975 u29 29) u53 53),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5575 u29 29),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2766 u125 125),(R (R Z7211 u44 44) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z287,Z4474,Z287,Z287⟩,⟨(R Z1124 u94 94),(R (R Z5113 u29 29) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5684 u45 45),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z7548 u44 44) u108 108),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u10 Z458 10),(R Z4737 u29 29),(R u10 Z458 10),(R u10 Z458 10)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5229 u29 29),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z5848 u53 53),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,Z3547⟩,⟨⟨(R u7 Z714 7),Z4844,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u128 128),Z6807,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z4996,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z5605,Z1905,Z1905⟩,⟨Z2825,(R (R Z7279 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4526,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5134 u53 53) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z5719,Z2044,Z2044⟩,⟨Z3372,(R (R Z7669 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z523,(R Z4758 u84 84),Z523,Z523⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5262,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2336,(R u61 Z6331 61),Z2336,Z2336⟩,Z3644⟩,⟨⟨Z768,(R Z4880 u45 45),Z768,Z768⟩,⟨Z1732,(R Z5509 u29 29),Z1732,Z1732⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z6874 u44 44) u108 108),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4358,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R Z5043 u53 53),Z1053,Z1053⟩,⟨(R (R Z1950 u46 46) u54 54),Z5633,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),(R (R Z7379 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4598,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1201,(R (R Z5157 u45 45) u84 84),Z1201,Z1201⟩,⟨Z2071,Z5750,Z2071,Z2071⟩,⟨Z3427,(R (R Z7804 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u92 Z578 92),Z4801,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1574 u29 29),Z5305,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2394 126),Z6716,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3719⟩,⟨⟨Z800,(R Z4910 u84 84),Z800,Z800⟩,⟨Z1758,(R Z5529 u29 29),Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z6926,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4022⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4416 u29 29),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1088,(R Z5090 u84 84),Z1088,Z1088⟩,⟨Z1971,Z5660,Z1971,Z1971⟩,⟨Z2920,Z7461,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z370 71),(R Z4680 u53 53),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u84 84),(R (R Z5188 u53 53) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2121 121),Z5796,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3505⟩,⟨⟨Z651,(R (R Z4822 u29 29) u53 53),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),(R (R Z6760 u44 44) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3786⟩,⟨⟨(R u65 Z843 65),(R Z4933 u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R Z5548 u29 29),Z1796,Z1796⟩,⟨(R u116 Z2704 116),Z6985,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4171 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),Z4980,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u116 Z1850 116),(R (R Z5582 u29 29) u53 53),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2771 u125 125),(R (R Z7234 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z291,(R Z4484 u45 45),Z291,Z291⟩,⟨Z1129,(R (R Z5119 u45 45) u84 84),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5695,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,(R (R Z7584 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u10 Z466 10) u26 26),Z4741,(R (R u10 Z466 10) u26 26),(R (R u10 Z466 10) u26 26)⟩,⟨(R u92 Z1372 92),Z5236,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2233,(R Z5857 u53 53),Z2233,Z2233⟩,Z3575⟩,⟨⟨(R u7 Z725 7),Z4849,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5477 u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6813,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4314 u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z5008 u53 53),Z971,Z971⟩,⟨Z1914,Z5612,Z1914,Z1914⟩,⟨Z2852,Z7296,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),(R Z4540 u53 53),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5140 u45 45) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R Z5729 u45 45),Z2052,Z2052⟩,⟨Z3382,Z7713,Z3382,Z3382⟩⟩,⟨⟨Z538,(R Z4763 u84 84),Z538,Z538⟩,⟨Z1484,(R Z5273 u53 53),Z1484,Z1484⟩,⟨(R Z2345 u125 125),(R u61 Z6431 61),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3656⟩,⟨⟨Z777,(R Z4885 u53 53),Z777,Z777⟩,⟨Z1743,(R Z5515 u29 29),Z1743,Z1743⟩,⟨Z2593,Z6902,Z2593,Z2593⟩,Z3976⟩⟩,⟨⟨⟨Z159,(R Z4376 u29 29),Z159,Z159⟩,⟨Z1062,Z5049,Z1062,Z1062⟩,⟨Z1954,(R Z5639 u53 53),Z1954,Z1954⟩,⟨Z2878,(R (R Z7407 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),(R Z4626 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,(R (R Z5165 u45 45) u84 84),Z1207,Z1207⟩,⟨Z2075,(R (R Z5764 u45 45) u53 53),Z2075,Z2075⟩,⟨Z3441,(R (R Z7823 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z599,Z4807,Z599,Z599⟩,⟨(R u127 Z1583 127),(R Z5419 u29 29),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2423 u45 45),Z6720,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3759⟩,⟨⟨Z804,(R Z4918 u84 84),Z804,Z804⟩,⟨Z1762,(R (R Z5534 u29 29) u45 45),Z1762,Z1762⟩,⟨(R u116 Z2649 116),Z6935,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4434,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5096 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R (R Z7479 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z4695 u53 53),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5211,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2128 121),(R (R Z5819 u45 45) u53 53),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3512⟩,⟨⟨(R u10 Z663 10),Z4828,(R u10 Z663 10),(R u10 Z663 10)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5446 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6779,Z2463,Z2463⟩,Z3818⟩,⟨⟨(R u65 Z851 65),Z4955,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z5560 u29 29) u45 45),Z1808,Z1808⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z7012 u44 44) u108 108),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z4122 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32357 ok32357)
