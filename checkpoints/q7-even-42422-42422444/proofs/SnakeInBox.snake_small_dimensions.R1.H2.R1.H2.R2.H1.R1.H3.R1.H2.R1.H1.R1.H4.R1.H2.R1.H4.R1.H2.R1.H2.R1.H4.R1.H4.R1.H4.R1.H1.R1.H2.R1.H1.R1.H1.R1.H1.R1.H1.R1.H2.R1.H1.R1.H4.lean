import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30728 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 1035923583082487970) (lf 9150593983432754987092) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 5436399685) (lf 8191210135125922136086) (lf 5436399685) (lf 5436399685)) (lf 9076870068535266394278)) (node (node (lf 1433759) (lf 105565330604086) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 666607517010395144) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 7453376406470775062560) (lf 14966972619) (lf 14966972619)) (lf 1657386792662138960)) (node (node (lf 117658348609682) (lf 8855247889082935050268) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015642841239) (lf 8191246156226359771144) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 8781560002974881234992) (lf 135804250415255) (lf 135804250415255)) (lf 3219847)) (node (node (lf 14966579355) (lf 8265096207105371308084) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 7969885229540465754124) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123710025195727) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 131956428636256) (lf 11342766217) (lf 11342766217)) (node (lf 7047159889) (lf 8191327228716233981974) (lf 7047159889) (lf 7047159889)) (lf 8121098345)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 5903651732698609958920) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298487312) (lf 7305766428382346068006) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1007699)) (node (node (lf 120407194837147) (lf 131951865233436) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705079) (lf 8781650052977196253192) (lf 8120705079) (lf 8120705079)) (node (lf 5973401685) (lf 909831583702794302) (lf 5973401685) (lf 5973401685)) (lf 3260685)) (node (node (lf 123708011454621) (lf 112162400469046) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953567408) (lf 6125039689778361270292) (lf 12953567408) (lf 12953567408)) (lf 53332287299617) (lf 3457347))) (node (node (node (lf 92368641532036) (lf 98967321215016) (lf 92368641532036) (lf 92368641532036)) (node (lf 12550774955) (lf 909811795379175450) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 8191210137324945391642) (lf 13893198019) (lf 13893198019)) (lf 16040878251)) (node (node (lf 12013723795) (lf 131955623329876) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 7231871349203642138632) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 8781559997477323096102) (lf 1744981) (lf 1744981)) (lf 2007253)) (node (node (lf 10478020865789331144716) (lf 9150395803058917769260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550665770) (lf 8781316788803793485836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136354006221012) (lf 972885277557784644) (lf 136354006221012) (lf 136354006221012)) (lf 3162395)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 8781532965983954173972) (lf 15235375299) (lf 15235375299)) (lf 15504007363) (lf 3473749))) (node (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686285) (lf 5534653800828964536328) (lf 11879686285) (lf 11879686285)) (node (lf 1062962225558880396) (lf 7010510433512864399392) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13503521126143398363182)) (node (node (lf 117110136283269) (lf 131956831289446) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 7231979435594699227144) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 8781559999676346351658) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 4094074925) (lf 7453232280287582666764) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 8191327257303536304202) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 98967590551684) (lf 9150666030031676768320) (lf 98967590551684) (lf 98967590551684)) (node (lf 1630279) (lf 7010483406417541988374) (lf 1630279) (lf 1630279)) (lf 131407277777123) (lf 3514795)))) (node (node (node (node (lf 1161964990027153412) (lf 3375481) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1384489) (lf 9150566962934502342742) (lf 1384489) (lf 1384489)) (node (lf 5973352519) (lf 7969876227838769135638) (lf 5973352519) (lf 5973352519)) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 6124994647185017716744) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8191264183819008819232) (lf 16040845519) (lf 16040845519)) (lf 132507192107185)) (node (node (lf 1269787) (lf 8264979100320919928860) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 7969903241739952013320) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 8191327243009885143088) (lf 135804653068487) (lf 135804653068487)) (lf 3318163)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 8560199054298754662412) (lf 864796144030826654) (lf 864796144030826654)) (lf 122610245099727) (lf 3277113))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 136355548954736) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098593296452) (lf 7010483408616565243930) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 136905372803241)) (node (node (lf 11879587985) (lf 1572928) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 7969687068957837836296) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 7305793449980110340134) (lf 6107619411) (lf 6107619411)) (lf 13651140118577370775602)) (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120606761) (lf 5903624713299868942348) (lf 8120606761) (lf 8120606761)) (node (lf 8120901719) (lf 972881979022901310) (lf 8120901719) (lf 8120901719)) (lf 3244303)) (node (node (lf 1008911880453079196) (lf 123157516910646) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 7453205263087864905748) (lf 4765294659) (lf 4765294659)) (lf 123710025212121) (lf 3408201))) (node (node (node (lf 11275468937) (lf 116559507521576) (lf 11275468937) (lf 11275468937)) (node (lf 1417261) (lf 909818392448942118) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7453376403172240179226) (lf 1679437) (lf 1679437)) (lf 130857723248810)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 7969741112153366380552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531270608053633044) (lf 8191327237512327004198) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147479)) (node (node (lf 86322065875085) (lf 7527109346167288709164) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454634) (lf 6125012663782550487052) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909840411) (lf 8560262135479863541828) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 15235113123) (lf 9150503900445091135552) (lf 15235113123) (lf 15235113123)) (node (lf 5704884293) (lf 909808493958610964) (lf 5704884293) (lf 5704884293)) (lf 195720049868868) (lf 3408215))) (node (node (node (lf 918828892453732493) (lf 1409068) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062946280693907596) (lf 6493884492663606050824) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 7305703374689027883040) (lf 1695823) (lf 1695823)) (lf 16175194343)) (node (node (lf 954862087049461892) (lf 1966192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187605) (lf 7969849198544423469064) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 8560145030894435418160) (lf 1761367) (lf 1761367)) (lf 136905708437720)) (node (node (lf 2080595991) (lf 9150666019036560490540) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 765688907835981836) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 1044957166320730192) (lf 15101304989) (lf 15101304989)) (lf 3260715)) (node (node (lf 56628540153895) (lf 9150539935839179931724) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151012419) (lf 7453232285785140805654) (lf 56630151012419) (lf 56630151012419)) (lf 131407277777095) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 126458199326806) (lf 2751782921) (lf 2751782921)) (node (lf 5973270537) (lf 891795194960723990) (lf 5973270537) (lf 5973270537)) (lf 66528037642343)) (node (node (lf 5435957261) (lf 1490998) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 7231799291609604079624) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434573) (lf 1044923081460154400) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919587504)) (node (node (lf 50031738740763) (lf 8486367050803601473564) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161174) (lf 972852292208951304) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 7453367415764194721854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 10625756950164884652048) (lf 126455917625396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592289) (lf 8191327223218675843084) (lf 4362592289) (lf 4362592289)) (lf 1008928926708973726) (lf 3162431))) (node (node (node (lf 1155205) (lf 116558702215196) (lf 1155205) (lf 1155205)) (node (lf 128104984289417) (lf 1103463281961631756) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486230763086635074) (lf 720660608143589402) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 1117024664621465768)) (node (node (lf 1812111379) (lf 126457528238156) (lf 1812111379) (lf 1812111379)) (node (lf 97318390276241) (lf 6493974564656153624584) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916739) (lf 8560172046994641551398) (lf 14295916739) (lf 14295916739)) (lf 2023651)) (node (node (lf 981886983952629915) (lf 8855355982071061905448) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1405189058732671028) (lf 7010429357724455305228) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 8120967257) (lf 891820483728162884) (lf 8120967257) (lf 8120967257)) (lf 3178773)) (node (node (lf 1335331) (lf 7527136375461634375738) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 7231916391796985692180) (lf 13356277955) (lf 13356277955)) (lf 123709958095064) (lf 3195211))) (node (node (node (lf 9887652997286160605188) (lf 131952670539816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538393350157) (lf 909831586588475454) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 8191264180520473935898) (lf 44535388872717) (lf 44535388872717)) (lf 1974509)) (node (node (lf 10182981046450943836164) (lf 1753174) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 8560054936911655288840) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 7453367404769078444074) (lf 119311307530389) (lf 119311307530389)) (lf 7986667575)) (node (node (lf 121506840682637) (lf 102266124582956) (lf 121506840682637) (lf 121506840682637)) (node (lf 855786745484361882) (lf 7453178237092054122508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 8191264204709729747014) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 12148121769) (lf 8855392024062220468288) (lf 12148121769) (lf 12148121769)) (node (lf 117111747289283) (lf 8781559987581718446100) (lf 117111747289283) (lf 117111747289283)) (lf 23891607620) (lf 3490139))) (node (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 630578719991365640) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 7453340377673756033056) (lf 7449747535) (lf 7449747535)) (lf 16040911055)) (node (node (lf 1252047977422446610) (lf 7084324429206577840156) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 134152566751380) (lf 882780299124572168) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110882003) (lf 7969876242132420296752) (lf 122610110882003) (lf 122610110882003)) (lf 1007675)) (node (node (lf 6375596055) (lf 8486340042399976734772) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 7969849200743446724620) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8265136760400524181660) (lf 8781695132953935151192) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522861)) (node (node (lf 10847144912193109418018) (lf 123158993305676) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127007486173379) (lf 7010555464011580047382) (lf 127007486173379) (lf 127007486173379)) (lf 131407143526599) (lf 3260783)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 131956025983066) (lf 7046832169) (lf 7046832169)) (node (lf 5436383241) (lf 972859988790345750) (lf 5436383241) (lf 5436383241)) (lf 925801)) (node (node (lf 3288604689) (lf 1523770) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 7969669054559328321544) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510223437) (lf 7010555472807673069606) (lf 6510223437) (lf 6510223437)) (lf 1007735)) (node (node (lf 10404369013426366930962) (lf 8265096193911231774748) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362526773) (lf 8191327221019652587528) (lf 4362526773) (lf 4362526773)) (node (lf 9076798002144061472918) (lf 7453376422963449479230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 123705863954589) (lf 8855301946572114755638) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362477601) (lf 7010456383720266088468) (lf 4362477601) (lf 4362477601)) (lf 1843297) (lf 3309887))) (node (node (node (lf 1613957) (lf 126454307012636) (lf 1613957) (lf 1613957)) (node (lf 1342097980676988962) (lf 1103500665894404116) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 120410282221763) (lf 7453250302382673575962) (lf 120410282221763) (lf 120410282221763)) (lf 16040960171)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 720650712538939400) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 909818389563260966) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 18143888236565) (lf 9150620980841263448104) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399003) (lf 666609716033650700) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930389) (lf 8781541999571487998020) (lf 136904298930389) (lf 136904298930389)) (lf 3211543)) (node (node (lf 1368227) (lf 8265060181606887161914) (lf 1368227) (lf 1368227)) (node (lf 13624729795) (lf 7453367392674450538516) (lf 13624729795) (lf 13624729795)) (lf 1859683) (lf 3178833))) (node (node (node (lf 112710479126669) (lf 100067101294636) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686315) (lf 1103509465611436106) (lf 11879686315) (lf 11879686315)) (node (lf 121509793800333) (lf 999883785980477466) (lf 121509793800333) (lf 121509793800333)) (lf 16175177901)) (node (node (lf 117110136283283) (lf 126458870415456) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 792708306576998408) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 909820588586516522) (lf 121510599237781) (lf 121510599237781)) (lf 16577781975)) (node (node (lf 990879889489084556) (lf 8855301941074556616748) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124061) (lf 7010483400919983849484) (lf 4094124061) (lf 4094124061)) (node (lf 990912328639266970) (lf 8191327255104513048646) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407)) (node (node (lf 810742502202294404) (lf 117660629778496) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 112163408068740) (lf 7010456384819777716246) (lf 112163408068740) (lf 112163408068740)) (lf 65427989127207) (lf 3408225))) (node (node (node (lf 1216014783430770704) (lf 126455917625396) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 7449468971) (lf 5903624711100845686792) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 7305793446681575456800) (lf 6375989319) (lf 6375989319)) (lf 62129856913489)) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309015) (lf 8781532959386884407304) (lf 4228309015) (lf 4228309015)) (node (lf 135804653084887) (lf 909823887121399856) (lf 135804653084887) (lf 135804653084887)) (lf 1941725)) (node (node (lf 12819112095) (lf 8265060178308352278580) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 7969876222341210996748) (lf 106115691405471) (lf 106115691405471)) (lf 53332690001999) (lf 3309873)) (node (node (lf 127005338443943) (lf 136353133035596) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457663250626) (lf 7305766419586253045782) (lf 126457663250626) (lf 126457663250626)) (lf 135805726941351) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 1035927981128999074) (lf 9150621005030519259220) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5973270597) (lf 7305793441184017317910) (lf 5973270597) (lf 5973270597)) (lf 8781695141208057757862)) (node (node (lf 1695903) (lf 112162400469046) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8559955857719852957704) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 891800692518862880) (lf 16040714443) (lf 16040714443)) (lf 1657386792662138928)) (node (node (lf 117659959222418) (lf 9150395794262824747036) (lf 117659959222418) (lf 117659959222418)) (node (lf 100617327796375) (lf 8560181037701221892104) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 972874282441506864) (lf 122609976631495) (lf 122609976631495)) (lf 3227907)) (node (node (lf 12819095703) (lf 8486457135990288580660) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327662) (lf 909804095912099852) (lf 864796144299327662) (lf 864796144299327662)) (lf 123710025195679) (lf 3178809))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 15637749927) (lf 136354475212896) (lf 15637749927) (lf 15637749927)) (node (lf 5973352457) (lf 8560262110191096102934) (lf 5973352457) (lf 5973352457)) (lf 136905372803303)) (node (node (lf 11879456909) (lf 126456722931776) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 6272586614173472079880) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5839167571) (lf 7453340380972290916390) (lf 5839167571) (lf 5839167571)) (lf 1007667)) (node (node (lf 102814874558611) (lf 7822230227550390878248) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623145) (lf 8781695088973470040072) (lf 8120623145) (lf 8120623145)) (node (lf 66526426882133) (lf 7969903271426765963326) (lf 66526426882133) (lf 66526426882133)) (lf 3293453)) (node (node (lf 123708011454609) (lf 8486457137089800208438) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953567392) (lf 7010483405318030360596) (lf 12953567392) (lf 12953567392)) (lf 1585320401457315920) (lf 3211591))) (node (node (node (lf 9664798852) (lf 100066832859176) (lf 9664798852) (lf 9664798852)) (node (lf 12550791339) (lf 1103492970118201376) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 8560145018799807512602) (lf 14698537163) (lf 14698537163)) (lf 16040681643)) (node (node (lf 14161207443) (lf 136353669906516) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 7305658325498614562824) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 46734814781461) (lf 972868784883367974) (lf 46734814781461) (lf 46734814781461)) (lf 2007221)) (node (node (lf 88521223397525) (lf 98967589650476) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665754) (lf 7231799293808627335180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354476007638) (lf 999906875724660804) (lf 136354476007638) (lf 136354476007638)) (lf 3195163)) (node (node (lf 12013854883) (lf 131953878499386) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 7453376399873705295892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007331) (lf 3490133))) (node (node (node (lf 774704907479523460) (lf 126455380754476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906250925) (lf 5682227753418909384712) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097464460) (lf 7453232291282698944544) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1648379043718479918)) (node (node (lf 810733704834072708) (lf 136354877866086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 7305766411889671651336) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 8560262121186212380714) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693419988264484952)) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 4094074909) (lf 747674509326467084) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 999917870841004112) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 98967590600836) (lf 131954281152576) (lf 98967590600836) (lf 98967590600836)) (node (lf 6912794691) (lf 7453205264187376533526) (lf 6912794691) (lf 6912794691)) (lf 128108608643271) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 119861129461846) (lf 3288670247) (lf 3288670247)) (node (lf 7047094343) (lf 8560172038198548529174) (lf 7047094343) (lf 7047094343)) (lf 1908841)) (node (node (lf 1140957193) (lf 126456051843126) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 6272568599774962565128) (lf 12819226795) (lf 12819226795)) (node (lf 1071978770998051014) (lf 8560199065293870940192) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 132507192074417)) (node (node (lf 32437673631771) (lf 8855274910680699322396) (lf 32437673631771) (lf 32437673631771)) (node (lf 135801968320663) (lf 8191264170624869285896) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 8560262124484747264048) (lf 122609976533143) (lf 122609976533143)) (lf 3416479)) (node (node (lf 35736342732817) (lf 8265123228703135580212) (lf 35736342732817) (lf 35736342732817)) (node (lf 860289795624386718) (lf 8781559983183671934988) (lf 860289795624386718) (lf 860289795624386718)) (lf 122610245099679) (lf 3309881))) (node (node (node (lf 1122437) (lf 98966515908636) (lf 1122437) (lf 1122437)) (node (lf 11879653513) (lf 1103492968507588616) (lf 11879653513) (lf 11879653513)) (node (lf 12101532535097922191368) (lf 7231844337501482516506) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 136355549880550)) (node (node (lf 792721505079361672) (lf 116561923440716) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783081) (lf 8559982879317617229832) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107586627) (lf 7453367402570055188518) (lf 6107586627) (lf 6107586627)) (lf 2023669)) (node (node (lf 120409073868947) (lf 105564391079976) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120705065) (lf 6124985642184786214924) (lf 8120705065) (lf 8120705065)) (node (lf 6510288981) (lf 1044939574134571070) (lf 6510288981) (lf 6510288981)) (lf 3260687)) (node (node (lf 8265006124671624773776) (lf 126456051843126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 7231871355800711905300) (lf 5033730115) (lf 5033730115)) (lf 123710025212065) (lf 3424585))) (node (node (node (lf 92368641532036) (lf 117659019165736) (lf 92368641532036) (lf 92368641532036)) (node (lf 33538393350187) (lf 1103492970789290026) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921925) (lf 7969885237237047148570) (lf 44535388921925) (lf 44535388921925)) (lf 130857723052202)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497287824) (lf 8560036922513145774088) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531272257522401300) (lf 8560262118987189125158) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121147447)) (node (node (lf 121506572230805) (lf 7822257251347178405932) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466155454618) (lf 7010456379322219577356) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765696389844703002698) (lf 8781623064364780814404) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326235)) (node (node (lf 11611218083) (lf 112163071557696) (lf 11611218083) (lf 11611218083)) (node (lf 630853) (lf 7969903248337021779988) (lf 630853) (lf 630853)) (lf 23891607650) (lf 3490135))) (node (node (node (lf 918828892453707908) (lf 102266661453876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 7231754255613330292744) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 7453277327278972731424) (lf 5436465227) (lf 5436465227)) (lf 16175194319)) (node (node (lf 954862087519248516) (lf 2031736) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074901) (lf 8560145008904202862600) (lf 4094074901) (lf 4094074901)) (node (lf 52232641372183) (lf 7305793455477668479024) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933528)) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 7453277316283856453644) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 1071978764487606352) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 10846928735012546469922) (lf 116561923440716) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 56630687948871) (lf 7969741119849947774998) (lf 56630687948871) (lf 56630687948871)) (lf 131407277777063) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 131955757547606) (lf 7046766631) (lf 7046766631)) (node (lf 7047012361) (lf 7969885235038023893014) (lf 7047012361) (lf 7047012361)) (lf 7584161895)) (node (node (lf 2214731785) (lf 116560715481146) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 7305586267904576503816) (lf 16040583343) (lf 16040583343)) (node (lf 6510223439) (lf 8191327234213792120864) (lf 6510223439) (lf 6510223439)) (lf 132507124990128)) (node (node (lf 10404224882845128286226) (lf 8855301932278463594524) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1107986125593821334) (lf 999873890375827464) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191327264458147414166) (lf 882809985938522174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 10625756967207516225552) (lf 131953475846196) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 8560262104693537964044) (lf 35738356162593) (lf 35738356162593)) (lf 1008928926708908190) (lf 3211583))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915957384) (lf 1103492968776024076) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1486237360290627659) (lf 8191075029336124031002) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 136355549880488)) (node (node (lf 1812127763) (lf 131955086458956) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 7231844327605877866504) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 7453376409769309945894) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 981886983818403986) (lf 116559507521576) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1405189058732671016) (lf 7231790286609372577804) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123709622509781) (lf 7969885260326791331908) (lf 123709622509781) (lf 123709622509781)) (lf 3195157)) (node (node (lf 2886000675) (lf 7822284280641524072506) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 7453277320681902964756) (lf 13624713411) (lf 13624713411)) (lf 123709958095008) (lf 3342667))) (node (node (node (lf 9887797112474236461060) (lf 136350717116456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1351112876781576234) (lf 1044943973456347206) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 1495239061920104516) (lf 8560199061995336056858) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1941709)) (node (node (lf 10182981059645083369476) (lf 123159932829786) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 7231916385199915925512) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 882798990822244394) (lf 121510330785989) (lf 121510330785989)) (lf 16712130791)) (node (node (lf 121506572181645) (lf 7527136367765052981292) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575931) (lf 693631313797922828) (lf 4362575931) (lf 4362575931)) (node (lf 999920078253867210) (lf 972886377069412422) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)) (node (node (lf 11611218053) (lf 9150539929242110165056) (lf 11611218053) (lf 11611218053)) (node (lf 117111747289221) (lf 1044916484390387732) (lf 117111747289221) (lf 117111747289221)) (lf 1892455) (lf 3277151))) (node (node (node (lf 385055) (lf 117659824472116) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 7969624018563054534664) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 7969849211738563002400) (lf 5302214727) (lf 5302214727)) (lf 16040911023)) (node (node (lf 1252047979033059346) (lf 8486276978811053899804) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1499191) (lf 7969876220142187741192) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 7453376415266868084784) (lf 119311441748167) (lf 119311441748167)) (lf 1007677)) (node (node (lf 6375858207) (lf 8855274923874838855732) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 8560145011103226118156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1826911) (lf 3178801)) (node (node (lf 96218610196643) (lf 9150621000632472748108) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023044291) (lf 7305703369191469744150) (lf 127008023044291) (lf 127008023044291)) (lf 131407143526567) (lf 3285391)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 136354072559706) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047159877) (lf 999881586957221910) (lf 7047159877) (lf 7047159877)) (lf 7584161833)) (node (node (lf 5436088337) (lf 112163071557696) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 8191029983444245594120) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965261) (lf 7453277330577507614758) (lf 7583965261) (lf 7583965261)) (lf 974947)) (node (node (lf 10404369013426501148690) (lf 8486457122796149047324) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3691421737) (lf 8560262102494514708488) (lf 3691421737) (lf 3691421737)) (node (lf 9076798001593970114710) (lf 891817185193279550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 123708011454623) (lf 9150449851752004452406) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806208975238779502624) (lf 7231817312605183361044) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 53332690018385) (lf 3350935))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (node (lf 1342104577880981547) (lf 1103509461987557396) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13758980291) (lf 7453277323980437848090) (lf 13758980291) (lf 13758980291)) (lf 15906660555)) (node (node (lf 12013707411) (lf 119860995244116) (lf 12013707411) (lf 12013707411)) (node (lf 106114751733905) (lf 7969714090555602108424) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698569923) (lf 7969903258232626429990) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 18143888236557) (lf 9150666016837537234984) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064422427) (lf 7969660049559096819724) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454570708) (lf 909834882237677636) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227927)) (node (node (lf 1400995) (lf 112162668904506) (lf 1400995) (lf 1400995)) (node (lf 14161600707) (lf 882786896194338836) (lf 14161600707) (lf 14161600707)) (lf 843875) (lf 3375445))) (node (node (node (lf 112711552868493) (lf 105564659515436) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 1103509466550960216) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 1044919782925271066) (lf 130305886822541) (lf 130305886822541)) (lf 15906480301)) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 7969786148149640167432) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 7969903260431649685546) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 990878240020267148) (lf 105564659515436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 7231844329804901122060) (lf 4362575925) (lf 4362575925)) (node (lf 999919527894007962) (lf 8560262136579375169606) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559)) (node (node (lf 98967590600866) (lf 119859653066816) (lf 98967590600866) (lf 98967590600866)) (node (lf 116561454579844) (lf 7453178242589612261398) (lf 116561454579844) (lf 116561454579844)) (lf 57731273252903) (lf 3440993))) (node (node (node (lf 1302673) (lf 131953475846196) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 7231790284410349322248) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 7453367399271520305184) (lf 7449731143) (lf 7449731143)) (lf 62129856913457)) (node (node (lf 118209782145171) (lf 6862999529118679597084) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 7453376393276635529224) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 7969903263730184568880) (lf 122610110881943) (lf 122610110881943)) (lf 16376496348)) (node (node (lf 14966595743) (lf 8486421107193269551156) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 8560172032700990390284) (lf 106115691372719) (lf 106115691372719)) (lf 105784551419033653416149022) (lf 3391797)) (node (node (lf 127005875314855) (lf 8265105231896812109908) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200121538) (lf 7453340372176197894166) (lf 126458200121538) (lf 126458200121538)) (lf 131407143297191) (lf 3457393))))) (node (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 1035927981531660455) (lf 9150666041026793046100) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7047012421) (lf 7453367393773962166294) (lf 7047012421) (lf 7047012421)) (lf 9076843046387410583718)) (node (node (lf 1695919) (lf 116560447045686) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 5682272789415183171592) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 909815091028377632) (lf 14966972615) (lf 14966972615)) (lf 1657386792259289136)) (node (node (lf 117659959279767) (lf 100066027552796) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642742935) (lf 8781541966586139164680) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 999895880608383024) (lf 122609976631447) (lf 122609976631447)) (lf 3252619)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327646) (lf 7969903243938975268876) (lf 864796144299327646) (lf 864796144299327646)) (lf 123710025162959) (lf 3211577))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 9150666050922397696102) (lf 97318121824393) (lf 97318121824393)) (node (lf 7047094281) (lf 8781623039076013375510) (lf 7047094281) (lf 7047094281)) (lf 132506789404841)) (node (node (lf 10805715081) (lf 131954281152576) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645356941328) (lf 7453178234893030866952) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6107603027) (lf 7969849215037097885734) (lf 6107603027) (lf 6107603027)) (lf 811091)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362510377) (lf 5534689831825006821388) (lf 4362510377) (lf 4362510377)) (node (lf 6510288983) (lf 8191264200311683235902) (lf 6510288983) (lf 6510288983)) (lf 3162383)) (node (node (lf 864779649745649808) (lf 116560447045686) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953452704) (lf 7231844334202947633172) (lf 12953452704) (lf 12953452704)) (lf 1585320401457315872) (lf 3227975))) (node (node (node (lf 92368641532036) (lf 102265856147496) (lf 92368641532036) (lf 92368641532036)) (node (lf 12550758563) (lf 909815093914058784) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 7453367395972985421850) (lf 14698504387) (lf 14698504387)) (lf 15235375275)) (node (node (lf 12013756563) (lf 1736788) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320616) (lf 7453232278088559411208) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531272257522516036) (lf 999890383050244134) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023543)) (node (node (lf 88521223397517) (lf 100067101294636) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 7453160222693544607756) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354476007636) (lf 1044942872669454404) (lf 136354476007636) (lf 136354476007636)) (lf 3244315)) (node (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 891794095449096212) (lf 1613893) (lf 1613893)) (lf 1859779) (lf 3539285))) (node (node (node (lf 918820095555379332) (lf 131952938975276) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 5903588682303826657288) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 7453250305681208459296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503521126143398363182)) (node (node (lf 954848892909928580) (lf 1884262) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 7453340364479616499720) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 7453340386469849055280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775456473)) (node (node (lf 4228128799) (lf 116559775957036) (lf 4228128799) (lf 4228128799)) (node (lf 4094009373) (lf 7231889365801174908940) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1044953867785797712) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 6912860231) (lf 8191075027137100775446) (lf 6912860231) (lf 6912860231)) (lf 128108608643239) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 9150593984532266614870) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436399625) (lf 8781532967083465801750) (lf 5436399625) (lf 5436399625)) (lf 7584161895)) (node (node (lf 2214731789) (lf 131953610063926) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 6493929528659879837704) (lf 16040452267) (lf 16040452267)) (node (lf 5436465229) (lf 8781559994178788212768) (lf 5436465229) (lf 5436465229)) (lf 132507057856689)) (node (node (lf 50031738724379) (lf 9150422815860589019164) (lf 50031738724379) (lf 50031738724379)) (node (lf 855784546461073558) (lf 8560199052099731406856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804653068439) (lf 8781623053369664536624) (lf 135804653068439) (lf 135804653068439)) (lf 3482023)) (node (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 999876089399083020) (lf 1581121) (lf 1581121)) (lf 1008928926708973774) (lf 3359035))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 15637815465) (lf 909801899774525448) (lf 15637815465) (lf 15637815465)) (node (lf 12101532535098593280008) (lf 7305631313796454940698) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 131957033582760)) (node (node (lf 1204243) (lf 117661435084876) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 8781343808202534502408) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 882796791798988838) (lf 14430150867) (lf 14430150867)) (lf 2007267)) (node (node (lf 837756402579759250) (lf 7822338313941447966760) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1405158271735988264) (lf 6272559594774731063308) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 66526963769429) (lf 8191327250706466537534) (lf 66526963769429) (lf 66526963769429)) (lf 3293455)) (node (node (lf 1008911880453079184) (lf 131953610063926) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 7453232284685629177876) (lf 5033746499) (lf 5033746499)) (lf 123710025179297) (lf 3457353))) (node (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 909820591472197674) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 909811792493494298) (lf 44535388921869) (lf 44535388921869)) (lf 129757540335786)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827363070096) (lf 7453250292487068925960) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 121510599237843) (lf 7453277332776530870314) (lf 121510599237843) (lf 121510599237843)) (lf 7986798679)) (node (node (lf 88521223348365) (lf 8855274919476792344620) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155389082) (lf 7231817308207136849932) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696389844703002650) (lf 909835981749305414) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3473693)) (node (node (lf 12148088995) (lf 7896161332227578953792) (lf 12148088995) (lf 12148088995)) (node (lf 696389) (lf 8191264177221939052564) (lf 696389) (lf 696389)) (lf 195720049868868) (lf 3359067))) (node (node (node (lf 253969) (lf 105565196386356) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 7305541231908302716936) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 7969786161343779700768) (lf 5436465223) (lf 5436465223)) (lf 16175194287)) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 1387141674136125460) (lf 7305793433487435923464) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 103367511432038939215151174) (lf 7453367408067613327408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905574121688)) (node (node (lf 6375596059) (lf 7896044232040197341236) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 792710505600253964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 1071984262045827152) (lf 14832803997) (lf 14832803997)) (lf 3375405)) (node (node (lf 10847144907794660253730) (lf 117661435084876) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12027736550504854511682) (lf 8191102048734865047574) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 135805324288199) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 136353804124246) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973352517) (lf 909809593470238742) (lf 5973352517) (lf 5973352517)) (lf 8121032807)) (node (node (lf 3288473609) (lf 123157785346106) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 7453160220494521352200) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 8560262115688654241824) (lf 7583965263) (lf 7583965263)) (lf 132507124957360)) (node (node (lf 10404368998033204142098) (lf 105563585773596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1107989974220062870) (lf 1044909887320621064) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 7969876249829001691198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227913)) (node (node (lf 10625756967207516209168) (lf 136351522422836) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4362575905) (lf 7453160227091591118868) (lf 4362575905) (lf 4362575905)) (lf 1008928926440472734) (lf 3244351))) (node (node (node (lf 1220741) (lf 119857237147676) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 909804098797781004) (lf 1400875) (lf 1400875)) (node (lf 1486237360290619458) (lf 8560009910810986151962) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 16040960227)) (node (node (lf 5570256915) (lf 136353133035596) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 7305631303900850290696) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 891803991053746214) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 981886983952621714) (lf 8855446054063609479208) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1405189058732654632) (lf 7305577262904345001996) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136903762043093) (lf 8191246189211708604484) (lf 136903762043093) (lf 136903762043093)) (lf 3227925)) (node (node (lf 3422871587) (lf 105565599039546) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 7453340371076686266388) (lf 14161584323) (lf 14161584323)) (lf 123709958062240) (lf 3457357))) (node (node (node (lf 9887797121270329483268) (lf 1376296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1351112876580225036) (lf 134703731048522) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1495239061920055308) (lf 8781559990880253329434) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1941677)) (node (node (lf 99516339626131) (lf 136354072559706) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 7305703361494888349704) (lf 12282405043) (lf 12282405043)) (node (lf 121510330785941) (lf 7453376411968333201450) (lf 121510330785941) (lf 121510330785941)) (lf 16712130775)) (node (node (lf 720662262378037388) (lf 7822284272944942678060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124085) (lf 6125039685380314759180) (lf 4094124085) (lf 4094124085)) (node (lf 999920078253867162) (lf 999907975236288582) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 12148088965) (lf 116561118134336) (lf 12148088965) (lf 12148088965)) (node (lf 116561924366530) (lf 8191327227616722354196) (lf 116561924366530) (lf 116561924366530)) (lf 61029942616135) (lf 3318163))) (node (node (node (lf 647199) (lf 119858847760436) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 8781280757807751200776) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 8191210140623480274976) (lf 6375989323) (lf 6375989323)) (lf 1080995317645164718)) (node (node (lf 1252047979033116695) (lf 8855211860285916020764) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3691405351) (lf 8191237149027105013768) (lf 3691405351) (lf 3691405351)) (node (lf 119311441748119) (lf 891809488611885104) (lf 119311441748119) (lf 119311441748119)) (lf 25502367804)) (node (node (lf 10805829787) (lf 9150422829054728552500) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405495) (lf 7453367388276404027404) (lf 106115691405495) (lf 106115691405495)) (lf 53332690034775) (lf 3211569)) (node (node (lf 100616656707747) (lf 126457528238156) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023109831) (lf 7453277321781414592534) (lf 127008023109831) (lf 127008023109831)) (lf 127008828350631) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 126458870415456) (lf 7046766601) (lf 7046766601)) (node (lf 5973254153) (lf 1044917583902015510) (lf 5973254153) (lf 5973254153)) (lf 991337)) (node (node (lf 5436219409) (lf 116561118134336) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 8559964864919107715080) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 7969786164642314584102) (lf 62128917192781) (lf 62128917192781)) (lf 974931)) (node (node (lf 87421711769747) (lf 8265105201110486532124) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120623157) (lf 8781623031379431981064) (lf 8120623157) (lf 8120623157)) (node (lf 1777753) (lf 7969885257028256448574) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 106113677893777) (lf 105565330604086) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 7305604288900155785236) (lf 106115691323553) (lf 106115691323553)) (lf 53332690018337) (lf 3408193))) (node (node (node (lf 1188972292932182020) (lf 136349911810076) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1342104577880973346) (lf 1103492969447112726) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14698520779) (lf 7453340374375221149722) (lf 14698520779) (lf 14698520779)) (lf 15906463915)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 8560009900915381501960) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569875) (lf 8191264187117543702566) (lf 14698569875) (lf 14698569875)) (lf 1108019663920054450)) (node (node (lf 15944730714125) (lf 136350717116456) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 8191020978444014092300) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687700) (lf 7969903274725300846660) (lf 123159866687700) (lf 123159866687700)) (lf 3277079)) (node (node (lf 1466531) (lf 116560715481146) (lf 1466531) (lf 1466531)) (node (lf 15235342531) (lf 7969876226739257507860) (lf 15235342531) (lf 15235342531)) (lf 6913024067) (lf 3391829))) (node (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234445) (lf 1044953869060997208) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464516) (lf 8191327230915257237530) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1957999)) (node (node (lf 117108525670533) (lf 136354475212896) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 8560081958509419560968) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 8191264189316566958122) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871)) (node (node (lf 990879889489035404) (lf 9150503889449974857772) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362575917) (lf 7305631306099873546252) (lf 4362575917) (lf 4362575917)) (node (lf 15101305051) (lf 8781623065464292442182) (lf 15101305051) (lf 15101305051)) (lf 3227943)) (node (node (lf 94569275605124) (lf 9150620994035402981440) (lf 94569275605124) (lf 94569275605124)) (node (lf 954875284410613892) (lf 8191048005539336503318) (lf 954875284410613892) (lf 954875284410613892)) (lf 61029808136231) (lf 3473761))) (node (node (node (lf 1433745) (lf 136351522422836) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 7305577260705321746440) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 882793493264105504) (lf 7449862223) (lf 7449862223)) (lf 62129856716849)) (node (node (lf 118209782210711) (lf 8264952078723155656732) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 891787498379329544) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 8191264192615101841456) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 10671579287) (lf 8855355988668131672116) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 7453376395475658784780) (lf 106115691372703) (lf 106115691372703)) (lf 12913153249393488019486) (lf 3424565)) (node (node (lf 127005875298467) (lf 117661971955796) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200178887) (lf 855766397941694486) (lf 126458200178887) (lf 126458200178887)) (lf 135805189808295) (lf 3482023))))) (node (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 1035927981531652258) (lf 131955623329876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4765294601) (lf 882787995705966614) (lf 4765294601) (lf 4765294601)) (lf 9076870068535266164902)) (node (node (lf 113261375897744) (lf 117659958689846) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040468655) (lf 5903633718300100444168) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 7969903254934091546656) (lf 16040714439) (lf 16040714439)) (lf 132507192107241)) (node (node (lf 963870386419851410) (lf 7084387479601361141788) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802505322663) (lf 909801896888844296) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1044931877553176624) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 14966841503) (lf 8486466143189543338036) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299262110) (lf 8191264172823892541452) (lf 864796144299262110) (lf 864796144299262110)) (lf 123710025162911) (lf 3227961))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 136354877866086) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047159817) (lf 6125039693076896153626) (lf 7047159817) (lf 7047159817)) (lf 136904835915945)) (node (node (lf 11879456905) (lf 136352327729216) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526761) (lf 693629114774667272) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933443) (lf 8191210143922015158310) (lf 5704933443) (lf 5704933443)) (lf 811059)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705077) (lf 5682263784414951669772) (lf 8120705077) (lf 8120705077)) (node (lf 66526963769431) (lf 8781560010671462629438) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 1008894837821505680) (lf 117659958689846) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 7305631310497920057364) (lf 1597507) (lf 1597507)) (lf 1585320401054597152) (lf 3293511))) (node (node (node (lf 11275411588) (lf 105564391079976) (lf 11275411588) (lf 11275411588)) (node (lf 837765199746654370) (lf 1103492970520854566) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 981897982156300482) (lf 8560172040397571784730) (lf 981897982156300482) (lf 981897982156300482)) (lf 130857723248842)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 747672310303211528) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531272257522515988) (lf 1044926379995037734) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147495)) (node (node (lf 121506840682651) (lf 7084387488397454164012) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911211163) (lf 675616915288408076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 8191327254005001420868) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 12013887651) (lf 7822338327135587500096) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 7969885233938512265236) (lf 46734412128323) (lf 46734412128323)) (lf 1859747) (lf 3359063))) (node (node (node (lf 918828891648401540) (lf 136350985551916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218125) (lf 6124949611188743929864) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472097415308) (lf 7231916398394055458848) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1648378493358686254)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 855758701360300040) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 7969849220534656024624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905708437736)) (node (node (lf 6375612447) (lf 9150620983040286703660) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 7453250294686092181516) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1071975465952673872) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 30239724216359) (lf 8486457149184428113996) (lf 30239724216359) (lf 30239724216359)) (node (lf 6912925767) (lf 7305658333195195957270) (lf 6912925767) (lf 6912925767)) (lf 135805726957799) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 123159664394326) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047159879) (lf 7453376400973216923670) (lf 7047159879) (lf 7047159879)) (lf 860263)) (node (node (lf 3288473613) (lf 136351656640566) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 7010438362724686807048) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412365) (lf 999887084515360800) (lf 53331750412365) (lf 53331750412365)) (lf 132507124990184)) (node (node (lf 32437673615379) (lf 102265050841116) (lf 32437673615379) (lf 32437673615379)) (node (lf 1107989974220161190) (lf 8781559980984648679432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116066455) (lf 7305793463174249873470) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 10625612834976808796176) (lf 9150620987438333214772) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592305) (lf 1044912086343876620) (lf 4362592305) (lf 4362592305)) (lf 8265145767599913156766) (lf 3506491))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 15637749897) (lf 1044909888595886088) (lf 15637749897) (lf 15637749897)) (node (lf 1663051) (lf 7453205266386399789082) (lf 1663051) (lf 1663051)) (lf 136355080093864)) (node (node (lf 1543675923) (lf 123158993305676) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 6125039683181291503624) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 7969876236634862157862) (lf 14698586323) (lf 14698586323)) (lf 2007219)) (node (node (lf 981871590655615122) (lf 8265060171711282511912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11511308769138041061416) (lf 6493920523659648335884) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 8120901717) (lf 8560262132181328658494) (lf 8120901717) (lf 8120901717)) (lf 3326223)) (node (node (lf 1008911880453062800) (lf 136351656640566) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97322144410151951708749891) (lf 7453250299084138692628) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 123709890961569) (lf 3490121))) (node (node (node (lf 42334217805837) (lf 126455112319016) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 1103492972131467326) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 7969903251635556663322) (lf 42336231399437) (lf 42336231399437)) (lf 130857051963562)) (node (node (lf 10182836931262867980292) (lf 136353804124246) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 765686708812726280) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 7453340383171314171946) (lf 119311307530437) (lf 119311307530437)) (lf 7986798647)) (node (node (lf 121506840682645) (lf 9150422824656682041388) (lf 121506840682645) (lf 121506840682645)) (node (lf 102816283967642) (lf 7305604284502109274124) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066907) (lf 7969903275824812474438) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 12148121763) (lf 8486457142587358347328) (lf 12148121763) (lf 12148121763)) (node (lf 5704884293) (lf 8560199058696801173524) (lf 5704884293) (lf 5704884293)) (lf 23891558468) (lf 3440987))) (node (node (node (lf 385041) (lf 112162266251316) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 7453115184498247565320) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 8191147090228696973344) (lf 6376005711) (lf 6376005711)) (lf 132507192058063)) (node (node (lf 1252030385236402194) (lf 6862963500321660567580) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12148170901) (lf 7453367386077380771848) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 882802289357127728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007707)) (node (node (lf 4228112407) (lf 8264979113515059462196) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 7453340366678639755276) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 8560289168072744091736) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 10847144912193109426215) (lf 9150593979034708475980) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 118211393151171) (lf 7453250300183650320406) (lf 118211393151171) (lf 118211393151171)) (lf 128108608413863) (lf 3359079)))) (node (node (node (node (lf 106663500726404) (lf 3375485) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288670217) (lf 126458467762266) (lf 3288670217) (lf 3288670217)) (node (lf 7047094341) (lf 7969903249436533407766) (lf 7047094341) (lf 7047094341)) (lf 8121098345)) (node (node (lf 5435957257) (lf 136351925076026) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 675614716265152520) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 7453250308979743342630) (lf 62128917192783) (lf 62128917192783)) (lf 132506990739632)) (node (node (lf 10404369013426501156891) (lf 7896161312436369653788) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9076653868811560468630) (lf 1071931485487497224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 8560172060188781084734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 106113677910173) (lf 8486367065097252634678) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 6125012668180596998164) (lf 35738221944865) (lf 35738221944865)) (lf 1004422578034032798) (lf 3277119))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 1103492969312894996) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893214411) (lf 7453232287984164061210) (lf 13893214411) (lf 13893214411)) (lf 16040960203)) (node (node (lf 10134659219) (lf 1671244) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 7453205256490795139080) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 7969885243834116915238) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 7453151215494289850380) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 8560181070686570725444) (lf 136904298930391) (lf 136904298930391)) (lf 3162391)) (node (node (lf 6644097059) (lf 7822338323837052616762) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 7305793440084505690132) (lf 15235326147) (lf 15235326147)) (lf 123709823844512) (lf 3490125))) (node (node (node (lf 95118293082253) (lf 98967589650476) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351112876781576204) (lf 1103503968053215306) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 130305886871693) (lf 972862187813601306) (lf 130305886871693) (lf 130305886871693)) (lf 16175177933)) (node (node (lf 117108525670547) (lf 1785946) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 7453277314084833198088) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 891806190077001770) (lf 121510599237829) (lf 121510599237829)) (lf 16712130743)) (node (node (lf 990879889489084564) (lf 8486367059599694495788) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094124077) (lf 6272613637970259607564) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253801626) (lf 1044943972181082182) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293473)) (node (node (lf 12148121733) (lf 8486466149786613104704) (lf 12148121733) (lf 12148121733)) (node (lf 954875284410613892) (lf 8560262109091584475156) (lf 954875284410613892) (lf 954875284410613892)) (lf 61029942616103) (lf 3342687))) (node (node (node (lf 647215) (lf 123157382692916) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 5682263782215928414216) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 8560145022098342395936) (lf 7449731147) (lf 7449731147)) (lf 1974385)) (node (node (lf 10256777044239291965458) (lf 9150359765465805717532) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4228309031) (lf 8560172030501967134728) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 7969885249331675054128) (lf 122610110881991) (lf 122610110881991)) (lf 2007277)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 882782498147827724) (lf 106115691405487) (lf 106115691405487)) (lf 53332690034767) (lf 3244337)) (node (node (lf 127004935774371) (lf 9150666036628746534988) (lf 127004935774371) (lf 127004935774371)) (node (lf 117661570228418) (lf 7969786155846221561878) (lf 117661570228418) (lf 117661570228418)) (lf 135805726941383) (lf 3408241)))) (node (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 11879653543) (lf 9150666047623862812768) (lf 11879653543) (lf 11879653543)) (node (lf 7046995977) (lf 1071939182068891670) (lf 7046995977) (lf 7046995977)) (lf 860201)) (node (node (lf 9731940489) (lf 117660629778496) (lf 9731940489) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 8781325793804024987656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7584096337) (lf 8560081975002093977638) (lf 7584096337) (lf 7584096337)) (lf 1007715)) (node (node (lf 102815008792731) (lf 123155772080156) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362526761) (lf 8560289124092278980616) (lf 4362526761) (lf 4362526761)) (node (lf 53332287348821) (lf 8560181067388035842110) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 123705863938193) (lf 7822338321638029361206) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624206496) (lf 7453178241490100633620) (lf 106115624206496) (lf 106115624206496)) (lf 53332689952801) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 1277980) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745468587) (lf 1103492969715548186) (lf 11745468587) (lf 11745468587)) (node (lf 120410416439491) (lf 7969849208440028119066) (lf 120410416439491) (lf 120410416439491)) (lf 16040878283)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 6494001586253917896712) (lf 132503030800529) (lf 132503030800529)) (node (lf 8043744303020015894674) (lf 8560199068592405823526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 18143888187405) (lf 6862999537914772619308) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 8559955859918876213260) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570708) (lf 8560199085085080240196) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3293463)) (node (node (lf 1859747) (lf 119859250413626) (lf 1859747) (lf 1859747)) (node (lf 14161633475) (lf 8191237155624174780436) (lf 14161633475) (lf 14161633475)) (lf 1892579) (lf 3424597))) (node (node (node (lf 112710479093893) (lf 117659287601196) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218155) (lf 5460866824533992112136) (lf 15906218155) (lf 15906218155)) (node (lf 990904631520952460) (lf 8560262112390119358490) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856897103)) (node (node (lf 117110136348821) (lf 1835104) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 8781442887394336833544) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 8560199070791429079082) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1117028512710705334)) (node (node (lf 1302559) (lf 7896161321232462676012) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 7453205258689818394636) (lf 4362575901) (lf 4362575901)) (node (lf 14832853205) (lf 1044946171204337738) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 98967322116228) (lf 126456722931776) (lf 98967322116228) (lf 98967322116228)) (node (lf 116561924366468) (lf 6493974572352735019030) (lf 116561924366468) (lf 116561924366468)) (lf 108203214755541699262988326) (lf 3490145))) (node (node (node (lf 1695889) (lf 1474612) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 7453151213295266594824) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 8560172043696106668064) (lf 13893198023) (lf 13893198023)) (lf 62129454063665)) (node (node (lf 100066162565266) (lf 8486313007608072929308) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015642841255) (lf 7969885227341442498568) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 8560199074089963962416) (lf 119311441649815) (lf 119311441649815)) (lf 3187075)) (node (node (lf 12819095707) (lf 112162266251316) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 891789697402585100) (lf 105015911309471) (lf 105015911309471)) (lf 123710025195735) (lf 3506485)) (node (node (lf 819750800968704162) (lf 119860995244116) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1035945575865442498) (lf 7969849206241004863510) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9076870068535266394310) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p30728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92414f4f259d96064a791c0030079398673080789e4309d471147a38f461ec640a87b09e3f0a040434f1d85ee07c278dc0a9034d3c6601980649e2f02cc0b48e6380f2398c0784f158506021a789c2f71c453c4617e87609e1f09240ee4f0d847a00140894f0b85e60e2a784c0ff0a35015600d80548f2f01e439587f30f2e0e3c1b74f079d421d9a713ce2700f11cbe39780789e0b0bcc1b94f03816603c2780c2f901dd3bfe39280789dfb01e439288130ee60e641514efb8366078e0f181ec9df302543b04ef7867a0db277ac29f1de700f4778cea10eed3bbe1d883f69ddb024c106826f0ec13bae2758a0e9dd30e4c1514ee78372081a772c39106e138c60af807b010219941b88677071a0b2a3b0ce730faa1d840f58005000638c2739c7190e7e39ca3bcc7791c45398673081ee9dc71fcc3cb4ee18b3e38de03c8e3703253b7e12482c29dbb02cc0b4833d05fa044c7678edb9cca1d1276cc7d50ed53b5e0c284fb02013b4e0b58ed29dab06ec1344ed386da044c3cc87d50e913a8e751818e9da301ec1614ecf816603ba766c13502ea0572765ce650ea53b263f987689d8f08e4762c0510ed61f543914ec3814609841614ec1814609847494ebf850607fa40dc2831c212036407880c8e5b1cb403c47bd90361ef26dec7631b7a0a7a75ec17f07153aee05c81349cbb0e943c6c0a11cb90d0e1a1870f8e1e1e3275cc02b008d3ade0528eb58056010a759c4890b253ac604f8e849c3301ec70c4eaf8472392e03c8e4b0ec93ab640987629b9b00ac6e64eab871a0a8a754c1b30bba07c2753c0791cc2388a752c8070eb93a8e3a98ea1900e1c5274fc20d1ca503de03c8e6301ed3a763b982a29d37027403c4e99904a1e3274bc08307150a863b28e69054138ae40a871c9b131aa437a8d890ffd1f8e2e586a91c561f8a74acdab0b95207640e86f49d2700c40314e91804e3a1a747c1b31cfe08e43ad8e8d902a1d92730ce610eb93a2e0d083a49d1300cc0334e87813e010a742c02700c51ca639480788f4b201c3d24e838eb239fa3d3c7610faa1e9a740c4810b2d39fe0d981ec9cfb17741d683ec8ef31de43af4e7b811238a273cc01b007939de01680429ceb006c0458e1a8e0b00a46cc46ff812a085c03c87250e521bfc38287110e7639ce01e800101dd39c60158d909cdf0294736c02b008939ae028829f0e3a39a640a87749ccf00a40204e098052382272fce5f00f13996403873a9cc71cec730c8070e51397e39587799b6603ba384c7090ef1387e1398e1e9cbb053470c4e5b90261cda70dc03d00f2386c3884e598fe61d1a72bc38b02f20e9272ac16901dd394e00e803c9ca30e6414f4e4f90261d62726c8150e85392e40a87268e031d0c3808e498e4e01e2723c6ff0e9e0642722c26d0732390e04c8e3a9c4f389c3964e4184160e640f58e3f831e1d64409874e9c7b11a471dc18f1c7301e471bce1b0e9d38d605b80fe9c671cf43f9875e9c6303bc01e8e2f8e6e204c3884e2d902a1cca715c8250ffd38a601380429c4f07ac712c7090ec1078e3b080790e121cb20edc1db001a078a711c1b303d5388605f81349c3f0a7c70ec0790ee6386e40987249c3300bc0314e1780f6385603e838a9c270a3c708c1b903fd383e14787fb83720802386c70d0ff5383601680449c1714a442f4e09814a0102703c187090a165a1c2c4850b610e0e1c280810705381615e86968dd31b0429a86e89c07070c0e286bc80b315bc02c4e018d821bea30ac6c70c2a1b8a6ffc6e30e16202a3bdc81b0ef537de3618df68e1f1c3c40bc8170de937f624f8dfb9032168a6fcc6cd07ce13b26fbc2d505e137d60c383871be702142ca4df18dae379a2d2c5a510331f64385c70b10321bd26f7cda9002d37b601881dc9bd71afc256853501be13826f4c5610df5379e35f86e88f7f203c3df4de5818a1af26f1c6bf0c461b4c3734de18f761f3641287cc9bbf06842db47c7904a1f1a3bec80f0ef9377616082ad010d01660ce805902b1376e3568d8a9bb30a2c1234dd78ca6158421e845c9bab14846e9c4a309893746005801307ad06f60de81bb069d373e2858503019137262b28dc89b9b08bc0234dcb8ace37260d481a702f20e826e3c2ef0176038a6c6c3b91b1937162f186bc9b87370c588840b15fd370e6db8b15081e2bf26e0c0e30022077a6dfc7591b7b204c3b94dbb890a0614285858e8f23204c3c84db980fe020c0d34db7884210245814db587f21b641fb4db38fe61cf26d8c3f91b5f178c2f686bc9b5b17446d5c6f50fce203c40e4da9837a06fc35e45138db2144c23f83f89b4f11fc1fb4da5814a368e0bb81a49b431a3c34b82871b3f12240434d9d8d621adc28a4d9b8da61baa6ccc0a5008506be05b80e4835306bc03d81a89b2f196c37d46ed8d7e1bb26cac6330c5a1b4c3744d93814e08ac0224d91845e01126c7c2870ce9363623f84468a33146435985128b5705ec0d385ab0df516461d883f88b1b1644041858c9b1715bc37d4d89904a205a6c3c1c1048d361640587e590361f926c1c6ef04a61dbe37a876f0ffa207a6c0c65b1aff159c37d4d7d8bf635da4acc35f06ca2562489c91306ba23d26bdc4b10966005a6bcc29b0d0935de0e08289040d35d637785750952152a6b9c525093235ca4f7c49b093e27ba6b9c3e70851) (ReplayFast.packedGroup 6 0x1c544098815100e1c9438e877700f2014c7b78f6705451d1e7c482710e8e2e7c61b8aa516a206cc12682390ece201c38a8f868e8f3e24138816b067a1d1c0d9823d0ece201c7c54f8f94fe04f4537474796c22eb412680b1027a08ec3a381129f1305dc71a436f9d8a0dbc77bcc3b19361d0e666833d04f606cc3a1472b816204e4089436f9d8a1de41b78c39192e2b340b58ef718ca0e4c7bd872b175d26762e280168e5702dc07f8103030a33741c980950e56064c2ce899d19b51cae13887550fe61cac7a28cd89ef7025409c8ea31d3d3cfe32986fa9def05dc5258c9701fe002c6c08f6702ee03fc05b8baf02a2030c082820d012a292c4ce8cdb09c23a7c38b82f70fe62204442878903420ccc2968888933b13fc66a840d19b10dbe76287791ef60dba3a1c23d0ece201c7c4436f8e860dbc4ce8c2e8ebb0e4c0b2820d012a09c474f87110e2a204c40387250ea61ddc03c81931dd20f8e24b8c4c86df06cc138816b067a08f43b288150e4e1e4c1f18ef7016e03fc0c2836f072632247a28c8486df05ac138836e87c709c40d9833d047a1d9440a87270ece201c3ae870302d602c47be8139156e0254106801d00f239fc00484690ba60e9c1f183f919013bde13881b3067a08f43b288150eea1c9c3b388070eba05ac53f8ba9012a08341c980791cfe3ba423485d30cee197c5e8867500fa020477b80fe8e8709c45628c3718c602540b5833d07263e345d680b701fe01ec7c788150e861d9411e873d000a3cfa7c7c79306dd3e3609c8f859e1a063a7bdcec50ef23e147bd4f8b84e23e263ae82f71ec2388a7c3c0951d3d3e160d9817704e203fc08280110016004c05680c1016e3e1451f8aa5173e0254106801d1f123e1c11c82f1049207827c4c17318a2142c27d8c490822313a7c3c1b30ece1d9440388150e061d7439380091cfe01e41f185d308d20fe46244f8581423df409b806500c6069c32d85670df61ab43264f7b9d8a1de45628c3702ee03fc05b8bad042e0074056800b067a05ac04a8a471b023dde09b81130e8a3d8e403871500793606050806500c636040d34ef7815a002c19e8271047a3df43b28137102a018c3ba8f269d8b1de47628c3b1dee326a7afc17701fd3bde666827b03660cf411e8765102a1e4c0b58f6305ee3d7c77b4f6382ee3dec07f8137015a3df2762c7791eee3d8c7628c65133b0e4c1cf899c9ec709c40d98ec51d223d8c5a88c2f049a08e43b288150eea082c7bf4f83811e093409d876a9f033e0409d8139166d3e065af813d17511dae19e823d0ed61f543918f7d000201427bfc2711efd3d8e0d98271067a08f43b388070eba0bdc7b14f138ece201c3ae82711e253dfe04c8393053d3ca611c87650ed620543ea87750e460a7c028838d1e513d9617b8f649efb05ac19e8ec99d92044a7bdc3a11b493dde1388c97186e05ac19e8ec518c602647488b61049a04ec11d876b0faa1c8c3a48f7a9edb167c65e4f0d8eaa1d443f988150ed21d0c7864e699cd21d92762c17701fe002c6cc4e939d8a08ea3bcce931eda328c6728ccf17f630f4059816904de0bec10587789edb3db461d8c9b199a2fd419e827b03661cee11e8767100e1cec7674f6d9d223ddc7b68c3917de2d9c0478eb718ca0e4c09d816b1d9e3b2e765818e9edf124466c4f6d84e206cc7b78f6d17b53dee028800102253dbe0d9827105fa3de417e81b304e20cf47b7823c9ef32d4412682391edf3dbc3b34f7784e2325c61b8be916c205ac19e80b3049a08ec3b587d50e92044c09d813d18c61c145d64f75853e0a8c124861119be08bc0ec4f6f900e1d747b14e85813e1d4c3b3818f047204dc1248e849edb0cf411e8767100e1d741388f5d1ec7082c7114ecf82d60bf47674e939d263db461e47b9812a1ee411c8765102a1c9c3a88079092706442498d208f730254124806708923484250840d0846349468c8d23090a13dc3dc4e838f720ffc38885d310263a0a7acc01503c11ee601e801f1dde3442250cf4508de167c39288130e9e1ee40c9829b09413c8e00983f89d273d6464d8c97158a30dc5f48f5d0e6d1cf611d82491d251cde0b58095067a09c476787370e7a1cec40987f3100e1c4479187690f2a08ec14b8ef69e4739cc3ea876b1e4608f27accf5d04f63d8c5528c3b17b602541068f589ec709ec0b58f6f067a06cc11e87670eca201c40a875d0f26388c7b18ef69edf3dbc6664f7382f616b40d34f7182f6165a7b7c27b02d62fbc5668ef9841a3be2764c23d0e8f3b243a347998faa1e627b2c27b02d63bdc7b28e229ec3082c7b04f6d994633945728bfb1ed709bc04a820d1ed305a43b0c2fb0ec13d9e1c78ccc9ecb1d7440387949ec70e3c7b0c21115ad3d7e1c7839118d53d7617b82f917d13d6e17e80951eb305bc3b047b38f361eca7abc8130e813a6e09b818e9c8f026474d85a11c8e1c927aac2f913413d4e0158d929ea305dc0434f4f83720772022c22900893cf679e82009e9b003c1fc4f4b8bde0802725ce4b04793d261c7899d85ee26727a3c38f13393d1604e846f00f13d0e01780429e831cac03c4e9b88d63a6a79fc13702253cf600680449e7701ec0214f398122398279bc487010d3cd60138d989e67029c0434f31805a012e118804a9e5f0bdc7304f2d8b5a145a795c5d307f13ca609b81a49e4f)) (q (ReplayFast.packedGroup 6 0x4041848dc3016e00d439381a9035e12b42b285331b521af426f83b7002d372600d837105e60e226e3c01b034a370e09b80511ec61c7a6e0c01b011e09341368ef49b7b085c56247378e6e01e26dbcce50df5369e1db83b50d793396018826708b6019a3a1c2670df51cde0bc80310142291c6c081510df60dce01882670ca6019a1b8c03d1c5e1d6203cc07905e61cdc1b88ce51876333413b833d02d606cc11e87691dc60dca249c13d06290dc6249873700f20bcc1b887431872333c5b38c6502d60e4c09d839f0416369c566801b0f71369e5b38c65187204ec047816b1b4e04ec1c9820b011e09bc0b58e3f03dd369e1058393031e211c3a98757045e1e1c3848cdf0666184440a43718e6e082c03c87370e8630e42498eb706e13646712871900790dc66678b67159a3d9c1798370922705dc09b813d175e02dc48943718036023c137816b007a1c443c883708e871cdc137849300f20bcc0d98f79036609bc3a187671d4a082c0f547f59d4a3c823a1c23d04720cf41268b6e89271cdc748849319ca1d0c61d44939d221cdc03c84931872333c566816b1b4e31941c98765175e0bcc3fa8bef199e0e4c04a820d04de36dc0f580030f7200f409b87191b221c241248f7e9b6f0bcc3fa8bef199e0e4c04a820d0ebe393c3aa8773031e3dfc09b82491b21369e186817714960dbc5d780311b0204dc00e80b1012a0834667816b04de01347c387110e261c647ab879f1c5a1c24089811501a20ce42528da70eda0e3c12a829e9b4f1f342a5875d88de33621b7c02f06dd1d2604a820d14963e1c01e8baf00320dba249c73704de3a4403c82f303661d243ae8ae514a230f4638820d012a1fd40b083971e422fec5da875b0ebe389474687550e5a08e41248d91026e0254249475d836609bc179875d041a2adc5528393067a1de411e8e8d0f251d760d9826f05e63c843ad875f1d1a1d5411e8239067a09245528c2f012a1d741c987f502ca2e7c5ed8e9b1b2302dc70c89138e4e1e5608086dd061d1d260d9826f05e61d24572820d1e421d6c7128e8d0e3208e4124878d1f0e2ed23a4c2f31ec206cc1378f210eb638947468719047a08e419e8249154a1e347c38b9e8e7b0b9c7ba43158162207a186c30d0d6a0c5239bc07905e630dc6518c9719360cf413b873716c2093411d87691dc60e3c3bc4737986e328c0b58c9704ee0cf464d807905e63a4456280950e6e2fa439e8c6307260db448987950f262eb43c38e8d005e02dc11e823b0362092400b882305ce085c196473d986e1cdc5f4817702d60cf439e8749029a2eb23a4cc37067a05ac39b8be902ee1cf409b8277016236440898ed30e920a5c76c823a8e7b028413b81a50e7a0e346cdc7691dc60db26c8c01d186e02c404a816b067a3dda250c09d0941256623e8e30922705847c648258132390238ac26d0e291dae13b876a9047003c7ac48218052010a289c5130a29207e13b8f7c902b09c477448138c16370a407c56f1b95201e2b68dc8900b00d46e047fd82c603c23fac1631dd91fce13a8e8e8fdf108c6db454b8dde152a1a0c6f106811536377854c8fcf256448947ab901e1eaa3f0c80f0fcd1c0e40387028f0f201c3c34735900e1cd23cfc8131dfd1bf640986fc8f031e7c3c047718f3e1dc23efc7e10fbd1f463f087d08f971f843e547c38fc21f0a3dbc7e10f6d1ebe3f087ae875f1ff41d747b58ffa1ed23d6c7fd0f591fa63fe87e88e0f209438347d7904a1fba3cdc79b0fad1f563ea87f48f171f543c547d38fe61f4a3c4c7f30f111d563f987548deb208c37a480390421bd2400c81f0de91aa640286a88fff200c35447a190021aa2383c7ff0d510ebe3d083ae80131c1c00447038e06002237ec6fd00111ee60498ea28ef30cf40b5827706d91d960b08f7a8eb302cc72a472b82c21caa3a0c56d1bd51ba636a86e88e671afc6cd4727806a371a392c0391b21138636084e089cf1b0427344e38d82138a26fc6c109bd139636084e485e31b0c17846e78d7e1b9a375c6bf0dd51c761dc8da6805b00b46cc436f829a360203cc77906de328c6728ccf04de06cc3998c71013201e45b7824d04160e6438a407999ca1ccc6388c3d02c2333c5288e9115ca0e5c03c8bb48e2b36f411c4079816e00bc10681b304de03fc081807b030a349438e82491c3204dc04c87b90e221c5440988070e4a1d4c03c819108f21674734471d836609bc11c8765102a1c9c7a28d20872f083404c8161036609bc05881391ef6007474f83970e22204c37e87410eb2002439581151cfe388c2de84ab067e1c72749c56f02ad39a669184ff1a311cce66781b3187a33941378f89176a1ccc5b7808f049a008409e8ec69b1303443b1c4a71b111cce7c48bb5187a3cd4572801d19ca02540588177199e06cc1378a4f01fe00440058d81026e3a7c3888713102620543b187330472033c3a3c24905ce078238ec6cf1b110dbe3bc8ec506de3bdc138871d0e8e30dc5528b51187230bc106824d036608e47348f7e8e8f05ac3a38e93159a2d9c6328095041a006c1c9813b1d473a8c01e4e9384e20cf40d9823d1d2608347894f6f970a13fc5be4e9384e22adc7c18a6e8e8f09c464b8ac518c62d8419e80950276006c1268e928e3b1d1c61c8b671f122ebc09e8c97159a083404a816b003a09c474f87110e26) (ReplayFast.packedGroup 6 0x40476b84ff1aa1303e69e8d611a9e0ec47514bcd980a303c71f8c1697970e6410681b304de305405b80ff1dda0bcc09b8824892b0e64017820d013209bc03181371c8a063c3dc84690ea61d5c00f8ea50e1239fc15183e50ba6125469d85911a991d8e1068dbc892f02641378496894312141fb42a1841a058404c81b304de0e643b28715049200c41508bc908462f2c1258bcd1d261d8a125c1b301321c5413784a10b3e092c0c942a180c604dc1508e449dd3082c1cc803102c236f454a81831dd204dc09c8a7f1ddb02dc07f80e305e60b9c22cc4591e413ba61cc820b013209bc722818f08d21d4c3ab8ea50e1239fc15185d30cbe19dc5d48b0e9db73994769c2fb0eb13b1e00d808b1d8d3b162b584e09d5709347634737986e1cdc64b4ea38a160fda6e3c01d0126058413a8e55007a0e343888dc700fa36226e3c09704ea00f43888dc70f3d3a7e3e8854a892f1c4438b87190f3e36243aa8709071a125a5e1c38d1b121c423b1c07f0ec610345e18e87876213dc1fb4e6987620f5a248c01507b1092e044826d0e9e092c248879e9c4736a40ee4e178d7e1bea6e3c46f1b8e061c67e4dc788d211c45e8c087052634025d4c2930ce91ffe06a81cd002d15e62bc857706e703c476d8114854311a45e4846f08e22f345e881870ffd092e03d807d04da1d5c3a787091d563622004c73704161cdc0d9826d0012025412582a117522d7a150c24b00121cdc03c82a100fa05e404a81b304da0dcc6e187111c9e3ab40f5823905e609347c483a89b8700f400d83a9170602dc211840d1ede04021b9c179036609b452287111c9e36240f582f306e536260d98e4f1d5a321e0f5823d05e60cdc1c04a45812a3e1c01e801b166d0a8612580090e6e01e452282a09753093400d8e22948b06cc0bc8a451466025401a83a91f120c2418082f31e42389438c803d003e2dd46d38ba9170a31ee26d83da9753108c5c142a180f205e412580090e6e06cc5228b3705420bcc7908e250e323e1a150c00904960a82522c09504da093400d8f28854301e40bc873706e606b415081a486e705e404a81b3071a1c54124824d075203fc0058e6e84970dcc004873700f2092c6de8be3016e025451bc1830062290c07f810105e60c241808f211c4a1c6401e801f18f6369c6428017084610346d48c8709e63202125c373001200c45228737036609b403c8ba901623e1c00e87110e26393c75686fd1c5a07ac73f8239047a16f417986cf0492092c19f8a371b1137066e08062991b03fc645c01103c128de19b81371c2e018a1b9c0090e6e0dcc03c47f59b5207823a1c4870b210dce050817900620dcc124878d00c605443a18e250e323e1c3b18a371b6d1d0e01880a102f20dcc1248063026e1e3412587428ec702547c3803d003e2ee23a1c1b304da07ac17a8e7f0d9e0bcc6de87430e221c4c7568e2d047a1bc43818b950162007437e80d10b7a1d8a3a1cf870e062e521b9c095036609b47348239071a1d9c75080a106e606940a681ad0ad23e1c51b86fa8e4b1fd43b347039cde03fa2edc5db08da078a004c0090112023c3818eb514dd1c0e004809d1cf62c1a0d5cdbd18290096044804280131cdc0d9826d00f200940048b5f049a08e43b38ed91d4a1c8c0f582f3035636f45f183eb830638d20d5cb5f1f0206ac5d44009836609b475b8a6f049a1fcc11c85d30ece3b647328ea50e4607ac17987031f122a540b480b301e21cb427483eb08d22bec1ff83a7076200240118aee8e0729bc7c781ab14fd11663af878906590ea66de8b44854315a40ad41ab80420142012c73700f2009401781ab1d0e2ada0d5c1b302f202843c6814d04921c541c681a4804b1cdc0d9807903562adc04f8027004a371c133c26d054208e2012c027013e370c5d481b30162009c04f826d0492099c3f982390e2a1d9c76c87351d4a07ac3a18c8d07521cb4032816d02d204dc0ab8c8917c615a42b18dbb19020c642ed80cf191600943928c7a875302c404f8a43191a1cb40b6816919122f8c37d85670ac211646dd8c7b190200941d48702991b11a432f8087052632323a1c1831b7a2f8a0d5c73700f2028479a8a7f016200c40d5824900c605440338a2b1e7d06ae51580a1036609b411c87150ece0e3439a8ea503d60c640d5813702a2033c0128db715dd06ae0188a2b014205e40d5806300ca159c3a14e9b85260e22737c01101820bc40f04dbd85f63c8471987588fff0a4c04347378e6e39bc6de47cb8f961ffa747ce5b0eb139be10c8dcd197d37ae05981610e3e1c6c3908e651eae1d540778113031e0bcc19b838d0701372e3e685770a951cde39b8c63013237ac5628dcb02c20e6472a8bad1cde007c7478caa9d271c4438b87190f3e1d5438484978326125c1514e8f8062390465c4e6f813209b401e87110e2e1c643cf87550e12064c1518497197139a6136829f0e2a1ddc0018f629cab058409c801d0f713906211840d197632cc71fc4db1c630ec41ed4e2384723c1c01e4deb8e6e318c04c8e911b972d8409d8399049a09b473580030e29372632a82689b8f09246e1ceb11b833a4c033473780f21cdc6e08dbd041239ba6e0cb61011e09346e08bad027a0084028871f1d423adc01e8ac49b832d843828ac50036023c1268179148e37041c68dc700fa37245f480b71f12))) (q (q (ReplayFast.packedGroup 6 0x1d1410480090146011c5628c97186e291c3fe814d02a22eb400e8b6b19460a141ce87a105852dae05887f3103e1cc40d880cf05ce2daa3fecec100111d1600480a3008e2b1461b8c97148e1d146318093146a2b5c65182850ffa007c00e8cab175a3b045e5cce502a61bea3fec09302c21ee401e838d0e221c5c7508e5b1eae1d540c88bcb17d202cc3fe8759022604542ba82f3066e32f40c383809797060c04384690e5209e4660865f1eda32e25d9c56b0df52b5e3f98711007a0004001881e8fe70cf413b8f571d5a2b5c002823c8e8b00240238c97186e291c52287451946125e1ce828501463b040188261092d01e603c82c88e8b2b14760814d175a02c400e8ad70fe61d125b5c03104c2076256bc33d02d6044a522c009146b04dc7604825873a05e40d247f39d4200f404b8cb88f43099437d478f870e0e2416e834e8ecb09dc19e83910e3d1d8e1bc80868ebb098c32686b9037e0bc40ef4749804e0a14053822b1d821d1e13082c700ce1cf632b8d8a8e6f061c32f47358cea16fc326471f82c23e122edc66b010d167619b8386892f019c164815100f3195c37d40479ea600260048c3b199a326c03c804715ae3d846de8bf50b3a31ac0498161030609d467c8dc7176602dc07f810105e6125c753459d999a36f45fa859d012e33e22cec1b30b3a2dac00d803d0e221c4c7278e2b1c5a3c841798f89176602c409e86fd01a2014c1d384c108920f1c67683d780720f5a2cec183036609d4050859d0ba6176c67e865f054234042ee8cf28bb702840b685db08d211f45e845db9c921e7c7468711047200f4124801d0f1a2eca2cec2750fe639fc1248e250f1a1c647298bb2808f011c1048eb8808f002475b8c6b199a01e40238089011a38a45b54047993630ec6de8bf5030631ac0b081b304ea3a445b5813b0056010c03f8cf9008e08bc67f859d0bb633ca2cec71f092e142c27f879f19fa33ec3a7859d03211c7e080801307ed1c3e7158750892f11b42378cf30a1633f21b7cda707b50946005804280131cdc0048c3900f20dbc6328251092e2b32381c01b02761ee224bc26f041602640b083991ed22fbc3b28baf19b202dc2118cdb1dae33742378ee084a331941cc8c3902c20264105826f06ce125c7698bef03061c0c015813b031e1d4c3ab8ea50f0e1c24128882503de0ccc19681b10e79094661c8c65013209bc1058399092e3b4c5f781610276063c3a88e4d0eae1c2414f825105e60bd461c8c650276058452680ff015a044c38783408e073a445b3449782c2026439f8e5b0e121d3c14f818f049204dc09d8eb116cd0dbe004836f0112023c04a8b671c522b321b7c07902f21cdc0048c391d6e0dbc5b3870302da125c66e471589122ea224bc20b159a09bc7b48bef092e002c38f449784162b3400d803d0e2638b471587111c9e09bc7b48bef092e07ac0d880050e2a2ebc05b871f82023b5c2858cdb0822335238acacd003604f4067874700a11c0e1058acd003600f4388826f1ed22fbc0bc879f0e06002c38a81008e0709bc1058acd003600f4388879f08d2393c7b48bef02f2125c0f785d30e2a040400983ff0e051c5638a875d19b91c56285870399aa11b466c4497959a006c01e87190e121c4c71682f301fe3e240568baf027a125c067436f80121cdc61c8eb706de01e224ac30906021af21d7c3af0f410dbe0bc826f04162b347b48bef014200c424a816d19ba197c6708a4b0e920dbc6c087110e261c645d781371c9e38b438480b1003a033c24b81ef0ba617741508cd48cbf0a4c6cf42a1890a0a8224bc2e705e60c647938c8c892b0284137817914960d9c3a4836f1b021c443898baf026e3d5c3cf8e2d0162007408a811308d2033c06884a506aa021c1748293068233843c7847d1d3d0f8e02880cf0e6a1c7a1cbc5bf0c09092e71981ee832b194432640098e6e06cc1378195049a08e43b38ea51d42023c026800904161c54790838d07320bcc17d8c2f17b63e245cf8a4500422a9475581371b49002639b81b304de065412682390ed21d54047800902c204ec1cc818e832b1cdc125820b16a201e41cb8099073200c41f1815f02c6059c5ed8c511d222a9424a8c4d179602dc07f8ed705e6313c79085a10ebe1d540ca449587c6057c10581b301320e6438a824904de2e7c7c387111c9e3ab4790823d05e60cdc70a8031031237021f1c09904160e6401881b30e2a092432f8aa507c62e7c24a807d00f6313424b8423007a313c00f840d188a38fc62443e3813209bc7c387110e2e1c643cf87550e12064c1f182a28cbf082c0d9809907321c54124826f013e3ac474281371d4a3914412818f1cfe11a417d875717b61c240c182a3010e197c1498c54872f092c5a88a3f00f230bc0bc836f04962d446178737041601e479a8aa5006205e40d9826f173e3e1c3888e4f1d5a3c8411c82f305f609243818bda8543142c1fe424b8e6e01e4004824b04160e6451a81610752060c3b18a6f072e2cdc01a82a1179704dc776476384160ea40c1839902c2062401582a1026e3bb47c042a1841602641cc818904de39140c787530eae1d3c75287091cfe0a8c32f8b8b05260e946c4424b80121cdc03c8e911dd208340b0809903660a84017876307321c54124849500fa01ec03f8bcb0846125c125803d003e10345e680b7181e) (ReplayFast.packedGroup 6 0xbcc36782f51f122ed41d7c0b1027a1bf408a805301a216f41f484ab078e0eba2cecec104c200c403386531bb6193211bc275036616745fd833d15ae08f409b87671d4200f400d82368b3b09d47b442379d822d1208bca4f005e018c033813702a61ee437d801f08b6344205ac055001202d411b8116854f093c2348086846f0a1413a81b3046e01ec03f80a7014602a45378ab7160e04ec0b082a7152a1c7c3c78213161a1e847248e8d0b3a08f23d0c47108da2c3c57d85e90d16363a3c7c0a7160e02a455b807f04ea0e34160818f0e9e084c3cf8b0d08e211b45878afb0bd2363a38fc16104ea1c7c1c68d89049e1d3c236846f03222bec58585990a16165238fc16104ea1c7c0c783370ea63a943a8cf0b1e410a9e0b0828504ea06cc0598ec9066e0e1c0b087a0846f0a1413a81b31ea6207c54a81830f1e2adc0b082370412084c58682a714de04ec3a8818f071a0b0c16582490d1608e45878b071d1a11c472447518ea21d3c74688170f3d0a9e7618ec1010e0e3409b8e3c846f3d4c3c78ab702c2207c54a8183050a08dc537813b0f2108de0b0827503661e440438237054d1e3e7a98285073a207c54a81830f1d207e1428275036605a47698dbd04261ce46d98209161a3a347a0881784720924163868b161e11c458347a1871a1e840c747fd9da62e523f9c38d0f1d1e8676d87528f27290c3a4479184ea021c234824f071a38ea3b5c16102d22f8a38dc285073a05e43c7449382f20e741428a4702f20e047af80c1069d093e13a81b30e521cb47528ed9190d08de12484691d5d02d602a82750366002405a80a7014602a45528ae5156e29bc2468b07067a04ec7868ec9047a1fcc0c880011d1a1c6c724848f00a502d600480b5022f3d4c55240b580aa09d40d98009046e124c24687651ea628b45728ab7067a207c3b58f0d047a02d412781910ed23a3472c8e49102e372c08b476582763d4c55b449384ea06cc3918f5315ca0cf40b584931dba08f453f8a950ed23e247718f048e8b0a1c34582c68e47013413a81b3026e04f41b68ae51f1e0cf411e87670ed239947718ecf0f42368c54a436d86da2ed40148e09041236f45fd81771b4a0e34776436d84ea06cc19e816b047a1d9c3b48e651d4a3b8c76785771b4a0e341b64577972a38241048f5d1e4108de02a82750366002411b8723091a1d145728ab7067a3b74786823d152a06443b48e8d0b323964724811708d2151c2bb8b0b030a36ec0438afb050e11ec58747459c522dbc3b28b5e8e4708dc02a82750366011c5728a6f067a207c76e823d01622a543b48a7f02ee3b8c0a68bcc846f015413a81b3046e1d14246872315ca0cf411e87671d1a39947248ecf08d22a540438185161611bc58347239c521c8a3a3c2f71e410db617b836c8e8b08dc09b805504ea06cc0048ec116de0cf40b5823d0ece3a347328e491d9e11a47a88b44846f04dc11b80548e633b04537472390423e02246c16b02c231c2153c1371d62018c55b802f027229fa11bc2750366002414382370e460a9c572848d161d0a9e7588027054e010211bc009170608dc132864a8e570cf40b582f71b3608f2391cb6f1716123619e816b08e2392a11bcb071d622e0a02ac009186e325c0238ac50e8a2d8402a82850e8e1e44631848d0e4609e4660823700fe32e42128419081a32fc6558cb3076217a41fc423784f233040b0808b003629243fe87110e261c5c7ab8e2b0eaa01440c8824f046e044c08b8817016a1f3465c859f0a951c8e0048c37192e011c562874516c201543c88c63091a05843a382850e5601ec65c808b00361c8c20c840d175a32ac65980b100720ec43c983d90e361124029472b992e002461b8047158a1d145b080550e8e022c3c88c6302c2006c39587110e261c5c3cf8e2b0eaa014c0c8848f19711cae24681610e8e0a14045801b007a1ff41048cc1058609247638051000a1c6c3908f570f3e1d5408a847d08f606442a38cbd196616640c38dbb1bd62fa2246c1610e8e022c00d838d031e1d443aa8e2b1c9a0144029848d1e8208dc39587308f230024023874516c21e4402a4a4786020d3c1c3482584c61bea3fec03d04120b2c34587fc8f2330dc562839d01521d1c142808b00361e443898e2b00a209245b547939eae16740894791811605e41ce80a9050a006c0d680a9148e00f410482c304c61bec65c85af084632ea3a3c1370276318c11dc0a9104901560238ac50e8a2d84045801b192e30dc65180550fe62b5c38d820900a2014c124823b0e632eb465c8723806a10647208caa84771fcc39880b10926033c06881b105ce0f240ec80391955015661b8ca302d6325c19e8277008e2b143a28b610116006c0048137027604f46318bad01521e4401e82090e8e1e4c161824904763a3476c8e490e460154246c48d19711e4e61b8b61027a2eb401a82090276318c64b8ca3067a09dc3d087931d1a08f411d81b11e1d1d1e0548ca301021d1c5e6c7a103491d1e651816b04ee3b8c3a38f408f2304ec63180a9027a2eb4651816b067a09dc04587111d5a1e443cf823b04921d1c3d08b6b858608b43feccbf084a32e23d0c38d0ef20bcc7c48f5c8e8f0a1c660847119711d16523800901461d1410487a1050a3b0401887468f4330dc64b87a118c6328c5228047158a024c3b247a1948a)) (q (ReplayFast.packedGroup 6 0x44c5b3801b007a1c4472d8ed317de02dc06887170eaa124c632816103223364211859f19b63b5c66e411381a2033c5d78211050a30e452580a31d8205340a98c65022600f400f8db719a1044e0b087110e2e3a8472d87551da606445f7818304ae11a4394827d19c2197c66c859f19b9034661c81371d822d9c09d823b18c9033e108836718720a54058801d007a1c443898f571c5638b408b80cf01a20bac17481ab16ce0144129876d1d321f341a08113023205b4252854a835730e4108801d007a1c4472d8ed317de060c1428a4b092e31943f98e54822f04dc09e8ec116cd043e05a804d187201540048295199e09ec0b5821105ee3da45f7810f19be08b408b827b04220bdc0b582950162007401e87110e263d5c7278e2b03d606c40d58b67027a06d20d5c211003a00f43898e2d016200c41308ec103b204dc17380ce821f333c13d821105ee3da45f7816b052a043c08bcbaf022e2d9c00d803d0e221c4c7ab8e4f1c5607ac00281ab036b014408981150672360a0d5c13b18ca244c7c4411784f6084417b82611d821e3409b8c6507221ee40c780030ea63a940f5410f84f6084417b8f6917de05ac52682950162007401e87110e263d5c727879f1c5638b40f581ef08d206dc0da85d70bb23384143810f16ce04f4089811500a2034419c84a504a61dc4354410f81463b04043813702ee31941c887b88217121c1fc40b5809a00247a98acc809b015400480b5009a042c0878b510422006c520836704ea06cc01e87111c9e3ab4790823d04720d5c1698342821f0844051810b147e043c08b8711007a007c00e8ec1188a2f2c5cf411782be028c14282751c9e36247908e7f073a0bec6178bdb02ce095c6288489090a31542ee8c48821f028c51f8285021e1d3c24b8ec1185e04dc0c78c4d071a1094761822d18a5043e13a8e4f0f3e3c8423482fb04ae2f6a085c211021605840af828504ea06cc08b81ab16be006c087803c846f12141ff41ab822e042c0af828504ea0e746c48711007a006c00e8dc3166d045e0858285022e0e740d58ec3084a125c1168a588357295424b4117814605b40b082850ed6322412b8485190a1034640410f8e22393c7568f21047a0bcc19b838a82170844085828504ea043c0d5807b046e045c00d801d17062cdc21180b7170a3b5c6e18b870e22093e237879e822f06cc13a8117047a0cdc01e87111c9e1d4211bc27507520a9c00d8703178600f20d5c1b304ea045c11c8249050a08dc388879f08d2095c13a8249046e1c4438b87550e2638ac3cf83a9054e006c09d819100a6123c0d54237807a006400f801b003a2dd45198b37046e2e2411682c703ba1a3400a83db09ba1bea11bc4251705043e085828504ea02a41ce81791b12093c3888469007a006c12b83a88217042c1088285014609d408787110f3e11a412b81b31d5a08e4124823d066e1c5c3aa8e4f1cb63c8417982a7046e16743fe4237850a028c2348257005e018c09b818f071a0b241c08187046d0a9e7b48be284af060c0434237805e38640a98067026e195c37d8a43147a295c0c880b30af1043e10880a3050a00f400c801f003a043c760826100ce0b1c2b786570df61b0c0ed410f81460a147608261045a04dc033856f021e08dc69f8a591b6d08de2128237030602dc3c88a36846f09d47b48c14821f2f3c2128bc8821705e41ce80a3050a0a9c1048ec2809b02d4026800900aa042c61e821116a2006c01e87111c9e1d1a085cc3d021608440b28c2f021e1c4401e801d1d8205345cf410f84ea06cc7278ead1e420dac11e410b987a042c6178211014609d40d9839105ee3c843ad875f1c4a3a343aa87190472063c01e8249026e0064031410b987a09d40d9821105ee3c843ad8e251d1a1c6411c803d049200743c68b9e809b02d402a82750012013405180a9091a042c5b78c711a42006c1088dbd0b3a108c01e8bfb176a348c38880b71dae1e7c2378d248217123413a81b3067a08f41088116809b02d402a8211009901e60c280fe809b02d402a82750366002411b807902d612340268b6f003600f438887131c9e3ab47158e2d1e4208f4179810b021e3e2402986fd176a11241d380d109820f1c1eb8d10809b05ac528848d04ea06cc14a804d04c21e345da80b1003a00f438887131c9e3ab437e8e2d1e4239fc11e82390b7a1b3c19f833b0216034425387070eda095a150c1510df501e60048055016a08dc13a81b300f2045c11e86f1067a0cfc5b7801b007a1c4438987171c9e1e7c7158e2d0eaa3c8473f82f30d9e0a845da8f8918e204ec0298191091e3482150cf57075d045e13a87671d1a3a847528e49007a39fc234801f00360f942e98b750b222df203cc00900aa02d411b811704ea12ac527826105ea31c42ce8bb5005e018c03381530e3e1c44727879f1cfe174c03c8d2708fa11ec69282a11a3101e614380788e3f293c01e801f1b6e34422cec0b11caa007409c803d0e221c4c7278e2d1e420c6406743e98ca6193217ac275036605dc3c68bb50162007401e87111c9e1e7c37e8e7f08d20e9c1f480871a320a1c7418d270a1611f46924117871a0bd408b8f6516de1c0c6384117871a12ac6388e55176a098408b44ab946a2b5a17ac38d04ea06cc2ce8f6514a22dbc00d803d0e221c4c7ab8e4f0f3e38ac7168f211cfe) (ReplayFast.packedGroup 6 0x37e2627c231009131361c7820b0545312627f8100988b158c0ae4c4184fa07b261fc0e901c630f62b684de987717bc5664c39810601fc0d64c3782ca0e4471d4c2f8a9e04d2614ce0303fd305e1c782190545303e2a4811a981305c43964c01896e0f061e086bc97f709d40f8437382d202cc09c837296e32dc43304bf58d86365a5f7c1591d760ce242cc859009e20b25f5c6c70dc52fa62568be38dba1af25eec5690b652f6e1e5861d0b912f660bc8a2c97a314ac30c8bcf879a1caa261c6a50986173a5e6c6f90f6f05640ab802f00cd119621e846488a7183c2dd85c908a61edc3f54bcb8dba14425e1c65b00c209a25dac03300d51fe63f087f8975f2ebc5a3844b16852ebe226844f180d1c0e0b08702975b1b4c3734ba398020bec6534b9f858e0e925ccc4990b452e560d383a2971714dc39d4b89879e17225c3c7c309892e0e2b7846296fb0f642724b758aca14cc37e4b718faa1cb25b7c4a5098d1f163c087c496b3178435e4b4b90021fa42e447198e320cb2587cb4b161e2e8c09e8b5896972d2c61447198f161c625b6cf5307492dae61f8c7302762dc25b3c4b50ab116762ce881c96c31d242624b5f8dc6202c5a8c7e50e161a7c2e54b4b973204fc5a54b0f827204ec5984b0b851207041004afb843e3d3a572c2830372087c100492d879624b2276c69b0d4a13b20e3c1c703921af256bc26d0e592b360dc822304011e8e23983ad07da1e8c21a4ac58b5a165255bc4771cf92a5623a879e8b3709ec0b987288afb166c2be4a7f82fe0d1c0964a598152295e0bc808694ab02a4528c17b010d293e24383fc949b19443234a4b85020964524c1bb048d291e00989131af60392522ca4515ba084464f4a458432082c10b8aca948712dc28483bd0d790f1e2b48533095a0f1a520c44d08962cca51fc6830e1a204251ec64f0ca6111a51bc0a1167128d62118419181128ce01a80e88e4317ec10340539cb21c840294a2d8516021a515cd8d133b194c32449778072005a489c5c10db61af240fc2b50cb6016c1344817810a01fc79e47fd8cfa0a8a3f9c4f70fc712141fe476588fe1d921c0c17f068e0a2c1c04455868e37621d4c283044a0b1a0a0c365009e11541d481408f9f0994166c0a300cd0b16166807d05891f361ba82dd06911efe142838a8f6b12246c747a192ee0d844a8479385f22faa3c8c5bb0b951e3e251851f098d1bce37985bb0fc51de635a82f08ee3159437d476f8aca137a3b6c4b50aa903ae05c812c81cf03ac00580e68ed70a2c1c44769895e137a3b3c6510df51d961dc83f88ea300dc1ec43df8cb60f561ea800f07bd1d36400870d0d091d263e188028e771b546f347318abe12bc270472b8f7a1f942e486a509891c963de84c48e4712bc272471f85ae0bc238dc6dd0a351c4e36e83108e1f0af43484707895a138a12ac76f04a91bf625684e08d9f1b0c37d46a983420e8a32fc561087a154a2ecc5630bb117c63ec85a28bb3049c2aa45bd8f9e16763df84c68af30af41d2457785160e1a255c4af0aa5129e35586fa892f18dc37d4493856e0e92247c2410c91123616b834887cb0adc34943d7855e0e821e3c0df09c10ebe14583471d790ea63da874c86db11dc3cf436b8142021a1a1c5610ab101460c7870f00a10d061a1816906810d0e1a18bd902e231021a1c16f02d605cc5ee434182da05ac600433f812e022c04a8b6c867716fc32343398ad2057218ac31519ee10746754315880e104467842f58b1212d42a942e982fa02fc09642d38cb61192153c07f0b7e2ea212bc0c505ae04b2129c0a71e6108ee25a855d0afe154a0dbc0b902ea050c09641b583b6077416c82f0835704b409880c70aa5064601b8c7a831709ec0b58e26816b09d40d9833d05fa02d208cc5c71339044e00980bb017a0ffc087c5f10bee1af2068c56b1c01033e2b686fa80ab0a14164404d877a0eec35e404784ee0cf472540258ace1172004c04d0012011c566809719b100260268025012e313402680250012015404b80930e36321202ac02500aa08440268025012e01bc02a81b3019e3482012c04d004a2a9473d8b5101223132012c04d00aa0024068810f02260094537808d0e362ada012c0290049044e08781ab0225043e14281b300da01bc0878f5314fe3e3c53780b1011a3b2455b8337022f0e740bc8386821f043c089c113156e026c58341139456125a087c71b0f26026c52a874881a3013402a810f01a2046408b811314de023455b411981a2043c02a81b3009a01bc0d58ae5156e0cf411e81190ed1044e0d9806f01120cf411e87671d4a1d1c1048e6681a3062c087800900aa06cc026806f032206d4572811301a20cf417b80b702ee3e2411e81010dba0c3c3b482d505ba3b8c43583250ef106d603781b516de024469041b59c12082406581b3067a3b7411e87671d4a15dc79082f31f1106460a68ec08317043c0658055036601340378089001206443b28a4516be2dbc0c5872a835702247a14191826e1c8c1b6873082333b8c1c882f70ef1045e5b7808d18e1043e02a81b300120134044806f021e3d4c572831514fd043e09b810f1d823e02087c10f041204dc3918ec11d7229ba089c1b315ca2a5419e873a821f3d4c068c1b315ca033e19e82f7016b1c9411e404d809a002402a80b5021e033c5d78c390422)))) (q (q (q (ReplayFast.packedGroup 6 0x369c1ec4f85809a0ffa7c1c3cf19723e066ba85d09eff145428b84850b253df61488c289ef701fc2ca4323864622027bcc0c302053dde25b86bc9eeb149445c4f6f8e161fdc6a688189edb3d9c7b4c03302b51dae1a7876b069537561e48dd49ecf055c0ad80a100cd3d8e298852f130139ae1938e6a9b8f237429588c2941b12042ca4a019aca32542cf8d6e93f727ec2958dc693f727ec2978a0c93f727ec2948a009ec30fdc3014f5b84f63d6a506c52114193d7e36586c713553d76080830c9eb30b5c06f82f090e721dc29388729eaf150c26f4f458a522322171c2e305ca005a7a1c8810636211a79ec1ad02b135e624f8d789e6b055c0ad80a103593cc61e180169e5f18143008f29890e0fda399c6270e653c9e1b08dac9db71bbc76d4f1386ea0e8a787cd431aaa101c5894f0d8cae385a351c6a305d9114e22989a8819f1b04067477d8efa1a9e35382ec9e170d844b548f786c223da783c6db0b861af2782c02f0146018a780c6d90a853bde35b86b31ded3bfe0a484e49df336143714ef783fa1822207c4210836103c69847518abe12bc3a84ef58db21af23a8c4df0e620ecc3a84d9b801e366a776c3c501961392774c55f095e3b8e01c803509c93b8635f82dd0dae1af21f2c65907c92e1e5c387ea941312942518a089dbb0d8440144c58a560f342624edb894a2d8276cc3cf0e55353e1ba81fb1a9d3b3e19589249d971b5435e4ec98ace16c2749ce930fd53b1e36b830e9d870dd475ec2bd07413aee36d83129d6302040d24eaf857a1a4a756cddd07493aae36b8ea69d5300c403543c1877e0f02753c6290dcd3a7e16e83750695353e36d8d4e9d37032c7494255809e095274cc03100c93a4e3e184ca979715145e54e87864e272a229c49908a51dfe1ba83a08deb1dfc3c087c30dea1a842644e858c4638fa741c3cf0e931d242654dd3879e374a73fc6d90bfd2476291891c9cfb1b4c3044c7b85a212a463d4e7b8d921b2c4d34d9b802e038c6cd4e6f81060e225f7c1a117dd39ae194892a927b0c9449e4e67801e077a731c4b7002d3956009800f01d1394634d86e29c9f0d541b1890e9bc313246bac7c30fd5188631086e28f1f35d46f0878e9c9716ec3068b4a9c8b1fdc3404e41879a174271fc6d30bfd38f637386ed0daa14f271dc0cd107d38ce00b82e5102712e435e47ef90261fba715c0b7062538a625c80fb0e35389e01c83da9c1308bc34b4e0189061a4a6fcc3cd1ba937ae1fb860892130d541b1890892e71484464491f819a247a480c90106b225ca6edc80b0dc5372e15b83a09b8f230c29388b897df15a45f747ff83aa1ffa023c16b008d370e05b8e6e9b83023c7354c4d84e231323b0c2110ec1305e1388c1688a70f2c22947fd813a1ff22bec46f0af936f604c8e508227121c0894dbb84de3be2640c4131901326e64b8c9a981f05b460744658ac211925f4c6c117d129661428a58958b05ec5624815813220526dbc2791d5135462af8d5099f300e467c4ccf8302333a659c181196529de2b78a769b4b05dc08043a9814e0ea26d1c60d0f211c8614887209b0f061c74d404b814e012a617c181185d32fe2f28cbe99af0a246c34cd399ae334c2038ace9b3f18941fc4d9b876613926c8c4891b130a340434d83890a3a1a6c0c49d0b4535860d08bdc9aa3049c6764d4f85ba0c3a6a6c68503120a541d24d3f8c4e2eb269ec3cb0b9134ee0dc82029a4f1ae43024a3d947a1922036c2fb042202bc00e8d2701de01cc0368d9103dd349e00e82110e7e36cc712871703de01bc01e4d258d760c4a691c2d70695206e10f881a9a331224688c1870b252fee0d98bfa9a030d8c1b28940944f159427046cd8d9a1b245134cff91660f3c4604c8d881a32aa409cc8510251fbe6428b150fde2c6a642cc8d190933f636e850b062527d61e589f493e7280c1e789f2985f031c6174cfb9c6603d2668c0b3027602346684cf9845a0964679c1bb03b933b6257855499d706040754ce18d7a369c66fc5c3002d3376448887f063a23aa66dc34f071533662f4810a99ab09ec7974cd182c60e447658f00999f12042a88592999b194c2e2843b0c8d0b0e16186590595330605481a5035a0b0c1658c7d8ad231f265fc6b10d5a1adc1138e0305060802627c0a7189d31062ee8c40997b15ac2724cbb88022c4a65cc4a509891c9640584a50e49206640c85a6996715440974051811a01421b9c54906e532ae6558419083e355a655cd31084a34da231c56108c50c5e36e8316957315142a18ab58ad612b42724ab395662ae42008ab4994f100454b4c8188163202651c095041a09bc3cf8e630e22000401e4c9f881e106c5764c9b993634cc2138d369937107420f8d5a992f101c20984111a913236208840d08263592644c2751cfd321e581840315ed31f632c86fa960f2c1c2278a7098f331e42068c7c990b321421184251ab532166a984271aad32062028af0985b1adc358851696bb1b0c6c5460784f63c42301c6070d62180a5a7cb4f185a04f45ae4b4f827e04e45a74a79887a191a53bc65b00c2119a532ca6514f2297c09d8a7694cb3204532813d1541320609f813914c531ee2dd87ca98e316ec2e44c6b8ac21b3a632c40d08322eda631ca7d080229ea62ac6d50dcd314e36b86e698a3158c37d45f197a217c23e5c6cd0f96) (ReplayFast.packedGroup 6 0x2e5e5cb8b2a872f0e5c33a4b9d974e04ec5ce4b97972e04ec5d04bf7827e04f461a493b8c3e186449d4a8f951e29fc5454bf38d821dc2546cbf7151a10445f941c7838e091a0d5c17f068e06aa857c5650b6d42b640590ab8fca1742854c5eb0401429e126826d053d42961db83d8a147071c6ec4ef19de20a7a84dc00b21354286009800b0ca60f6284fc181025942760c281049c3b09cc70e9052a137004c1ec4f2582c63c94077509984da0a8a650c2fb1941425e0e0828903fd3cd679a817702ad408e05f9022a12b00a40744251820a040c03d8250a12711fc1dc83fea123076c7a7908f85aa00d4178418d9152237c0c6883e8b4711f423885a2a11b11f4333508b887a0d0a844c0b70205421e2c085b0a10b00e40f0508385ae1af2840c5c107e6181283fc61720fb2d7c34d86991d2941ee06f8df6a0f3158c70b50778d761ad428a495f92be219a489c6c3122541d63298e168ff3126c1e586810ff21722839c17920e302940d346218c2e0f3429785d11b0a1882837c1fb061918062df86009c0338043358646a0db19ac324506b86fa0e7a834c4450aa5419e01c901ca0cb05d40964e2d9c06080a637c5ef0b2107660ec8bdf8e3e3762069c7391c5a034a0e4c2470392191a275cc6f18d213ac5ef4ced8abe33b25d9c6571765418e045801b06e1328617c8ca0a0c3101c6a2505f873a08ca82ec55f0df52fb617c82f717d9416e06684caa0b31ae435883128d23196415b8690891f19542474fe38bf63f8a82bcdf703bd414e13987fc9b770bec6dd50338daa414a817c651205d0b4e03082d29f77158c7dd44658ca6119255bc55d206504962b181248ed3157c3b44a47816e36924acc015148d1d7613f895888c309643ae445f88c21be422f47a78bba2adc3d381ee8ebf1d7c38b803d000607b2154c2b50552021a82ac0371ba20392829c5370dd5414616d82f0a09f1bc41ac870aa09b21c419488489fff326c5798fff1635412e07d85171cff401c28a4d999fca3fc2337c3f50cde39fa04fc09f00cd339e6cc815c98e706842bc4c6d98da339c1cc8c72a087158c82150498d721ac418850478bf21af2822c1a10671410e7e8855905ea060404350418db6181281fc19d074940f60ba8134a07705740ac80b9146540e601b80e89f970b8409a49af935e27927bbc17902a93b3e27e804c9cd712dc1e1498b8dba3dda366c6cd1f9524f64c08cb9131521b649e886d1cd63b3a81bc323108d40d60a18d2302f21daa489c2d51225409e33690270d2540ce2bf876c937f1bbc37889bea0630fe42c9851aa05f19a432448138db2204a816c593199e40ae0c3834aa0533f945f14fcd8c063ef438e4125824a3f325f1c4b517c53d867de8f60a04f0a041438648a04b0a04123502382fa0402768c0811da140860be80bf01fd407e0bf8134a03b0ecc00b501ba02a21fa4a1c35706aa250a80cc085048d405e05780f0a02b0ca442a5013877e111a808c4e5201f1aec178500d86260c3c0c181009f5301ec7d4500b851e0802436ce6b10d940265068558a00f12141fc411d823a055c0bb80c8a00b13ac78b49af938a0da44d75003867a2112800c32b10a91e563ca830c93970c8449346159396185267acad919de101c67a4fff880a2bfa7fec10b0d293fee0908554936b0d5c1ae89b49ff31b6c7f286bc9fef0ec47f5492b924e24a41b4892a9e8b14c47a24ff58626030c35e4ff380fa01ec1c34ff18dba204a7f7c64d0cda091a7f6c0d5002d3fae16c82db002d3f9616f8fe49fd3020c1fc45018a023f9e27a86bc9fcb0b8400b4fe3852208027f0c4990b4d27364e688a69fbf15b46bd801701ae13826e3cfbf1b8d0c5e68c85930b1a061418b49cb93960f244ea4fc580c22e0a4edc8a91f8a23aa392cf5f0dc518564f289df13aa276c392861498db0e3c1c88c6c9fbb0da444c4f758a563dd27edc8d71fb315d4468493d90fa24f44534f43914e223c18f8852957f0c841958842948b03f438d48419082084e522821d0432084c55f48419e8621027ebc6d71fa53f562b48e16817702ec05e86bc9fa70b8418747a38f46346a169c56f05a53f462b185529f9f02e40ac40478366011a7e6c4bd0aa93f2e3638a109f93195437d476386ee1d8a7e3c8c50a42234244fc89d0a42227a4e6c9cd0a46227a7e2c32710fd276629489d89f2b3e544ea4fc38c3228a27e0c52f10b93efe29788c4917314a429788b892bf14bc294895e939b14a44e64fbd8db218026efc8c30a42233a18ec87f063a2242603cc071522103460145118ad2377a03cc51700f214424d6c6cb13593eee09385589f7315a437d4fb78332050c3b54fb580fa01ec1c44fb383322f727d8c6b51bcd3ebe1d883fa9f5b3ad41194a258c1e28927d5c2850711278e4f183271325300625b8c0107853b6e1ae8eda9f5301fc2cb4fa78fd2368a7d2c56d09c137b60dd8dec9f471b6435e8cdf8b82337a0fbc5c303ee18127d0cf07002d3e7e093834a9f3b0f442724f9b80720f647ccc01503b93e5e0e681d5002d3e5619389849f2712dc48945358a6a1baa7c8c10902ad17c629585f09ba71ebc3f5451f8a3e374a786c56f1e193e3e11186e68e9b18643a64819893a20627a1cf4306320c944214f8d8ff21a1276dc3cd1db517c624f85f09c8b127c30c8bd11c893e2e30787909f0f)) (q (ReplayFast.packedGroup 6 0x5dc594818316622b3417983910666405419640f986a20204518801f166606e410081ff0db60c0c07c897686a33f8c592808114be0d443088b3b084e104459f8c3b16690d465948179166205ec59e8175164e02041a8820103fe39b42e982f316821d6423e827f0e7e45343cc87d5012a1d721a8cb2902f22cc40ba8b27159a070c0e08351165918463088b41037239b2308ca5f0126057c82b8c172182000472f827304f21844597914916594306566815f0126305c1b88e1b164e09fc0bf8b30959b2b341048fe380f6012210cc219165d2b360408fe3167e2b347f18b3f0bde297c801d11d16693f8e10e8a5e9cdb020410085eb167e3f8c59a807b1cda44f21a8c3512005415e23d847d08ee2cd4772cb3d21822cda3aec75d165d384670d80971671305e17980811c2118463088b3f14be02040dc914f18762cd42038b330072415a308cc171682297c3088e7388262cd260bca5f2296087459882f91662024c0af8e730f323b92308d14f05e6297c049818903722cc40af85fb1fc62b941048b2f073e39cc1c988a30e121e2c1998611182d454e33d82a2a2a33fc41fb514f83122cc440d8b2f073e0e4c17c8880a29b02cc0af82f91cbd452e13c827f04e62cb45988b2f2293206c1bf8a4aa28f3bbc5995145884a2ce28a1c04114bd450624383fea27f060c083513d8826297a89dc0a7044a39b289cc0a91ea1436604b90d8a26f103459a51358b2244ce20c8b32a21308a4899425384a64422899c40b167d43f600780428497105c59940f5849603d2332c417167102765a0867d08e202742e9826b010a13a43328b2502de44c45958289165a43f456b513182de0bf439480f71d4a00140f8466587e61992897ce47168144b60218a5ea257108c52f512982c6059488acb25060a2cc2858d11d14bd2f8e1478a31002203145f186bd1fe21b641034be3815a004c00884e9051e28c42f98201040e08241798be3165a03cc39f870902162cd471487370e2a022433b90b1165e4454893cb29224b443451b4be382fe0bfc1a3864117c63fc409a51239cb6448c179830501ea2c92891cd7d1aee2cd42f5912188262cfa723c471167137960c386430703437c2cb42b1868e30bc0c38485145a02245188381165e029c52f82b10eab1d8459542b199ae0ac484b8b0b0db60bfc2fa86bc87030d1c617818714620e0459b871d0aa2142409a86451bc90e068908347185e12140c38a2d011228c4235872f0f660e0459d8d83166629041d58430870302242358f410eaa16847238193026e0e3453f83810016004c2df8ff8a2431d9480387f3166e004c59d8a7f026e391a88fc2f3060a1d64592511d881a2ce288dc1370259446613b872892ef369c4bb5117946200f400c81b9003e005c6d38b32a22b0e6484c511382be058c0b08b25164e13ec05f8100a15309ac136826f04e62cb45958b41038208a485451118816373459f4e77880239dc599510f83720884100510d881a100452f802d1665442e2068a5ea213100459941e38e5e078c3d980070869441e59c910588162cfc2068dcd14bd36fe6df81eea20702640b390fea20311b459c50ff8cf6175c5b8c26f16e143f63ea86609e233c4459250fb85460e6459447f18306041427d8b3b08122ce2332c27f08e20fdc1fc84e90a1613fc2e98b3d167605cc332857d0fa61fc2796c67916712d66796851a8bcf179c5ac405780ae057287cd0f915e610346a050f98802101c58850cb8a5e432a4efcdf7138300d407249ab93be27041b489aaa1ef13f427986bc92a3256c4a2836912a13f764488fdd115143b687688c4a1eb143c35e50f39fca1c4a878c0fd0dba14527fdc5631ff53a1e2fd8a4e979315bc22e486f916a3a1c437444f94822eea15cc2b91792113c59c42b988a2112c59b42b385660ae40244bed87660f6a300c6690c012e8e5f68ba2a1df0d3c0bf8348a1db38ec43f45bd8d72190466d454b894a16f42a54cd1818a04b24eac9a5137a0da44ea4c91881a100457b4c5b98b634ac60e8c9119a22e3a875c4171aa543a62568ef4a1cf12742d350e58cb6362a871c6b50d7217fa870c1fb046532ae305841319552e7636b86ea96ab04f45aa4b4f969e2e72693c6b51a4d1de63bc86e6a1bf16542ae8558a1bb12d42ad509f8cb2385a1a1c01309760d0c84f85528ff318643fc50db8c121c7432350d98b3e059c0c94d859b0a173286bc6090c5543566c28da29f5705e41ce8faaa1a7182431750d1824e3a7a867c52f10e14336194884c8f9b09043e650cb8a6222f2864c52d11b13f6e7ed88de9c3b027470e4fbd8c663ef2863c6550b7e1922862c241048a0772861c56b20e93c6e0ba8f1a9853182461482ff0d79430627b871c98530a3c61450bf8d820c3c18981831fea2fa40804ceb868633ac2a950bd8e56376a248c00d092133c620c8cf09b33366400b50bb842e3e367c685d0a057060481550b9896a404a5f2c16902c205b45f250b782d20584543505d8df20562162c6c120b9027e37c8268804f009c04f425b84b60b1285acb750aca14cc859c03709bd42c615f8201205f16fc8174c358ada1392615c66906752d26417883d064220b209cc13f02722d225d0c27b03dd07de36c81f72102005a0f0cdd90e3e07825adc6290dd92d365a6813d02722d6a5a6cb4d027e30aa5cecb9d1669) (ReplayFast.packedGroup 6 0x39640568a31167a0c2c59b8549181e0cf459686410d7a10d41d68b350a1e4502185cb2704ef190c023c0471659096e518825b167a11e423a8b35166e450431f90f484b708dc8808b34846f142c8a04225800e094c05f8b2702d6030c060806f002628c47a08225167a2ce4236846b166a2cdc285810f212508965188479166a043c085400784a62d0405f8b2702d60264595806f044a096c3968f410e5238943e987a5046e13a413b8b350bba0fb40038f1c84ef13a405f8b2702d6142c27f8b3d167615f459c4237817e2c9c037816b01322cac12d872d0faa004c11b8b3d04ee17741fd8b3484ef01bc8464237802608dc3a5425b818202fc23e847b08ee2cf459a8b371b9e424a112c0f9044a1b6436d8104844b030c0608a310b7e1af204cc0c3018228c404c830b0d7a16fc11242538c222ce2112c0110402089459a8b392212442a112c0bf164e026406080c314620c2c35e80fb002617d484983ff166e121459e855b0a92235a04cc0c301820044518820701322cd4077c5f50bfa1af204cca31018603040088207022e07fc05f8b2700de42c45a0847b07c2082475b866504522ca45978b3f02c20e6404c872d0e120c0a037c26b044a2d04008806f04a6081c2f58b3f01de096c59a4253844a2d040778b3500de094c2f58b3f04b7102c59c425385c208945a080ef166a01bc03b826b0026002c0088a31040233ec597826d04e22cb459886410c860c1c35e8b371af6031c1d68b27223e1ce43d883db0862290459c422581de2cd4037826b0022197413f827904e62cc45968b2f04a609dc12d8201044a296212dc33b03f6194432a825b06ea091a52cc2272242297a129c273165e1974077806f04d600441298277840e07fc332822714b1094e13c8b2d0c8a09cc597827f166219740778b3500de0c1c57285ff223a297c1298b3881df01bc51880ef166e2f8c5a0827f04ee2cc25f1c01300221c842fd863f05c238ca13bc26b01f203bc59b847f010e01bc0088273165e09dc0ff82bb1f6909de0778b3708fe09e45968645002628c4170915081df01bc6f282e104ee2cc418280ef17c62d0413c8273165a292c5974be3964a004c2fd914109722f8c064427785c201bc0098a3104fe09dc5a08b2d0bf61904719cff1228103be19b8de505e601bc03980ad060a2c947198a5f01de1ce47268e6d090e12145a08b3d04f2303c5968347164d39b6037801305622d042fd83f89c672ce46f2806f060e0b840098e33168217ec0854e3380de09cc60b8b2e9bcb01bc1358011040e07fc39085ef16822cfc1398b2f044a1e6a67dc227044a296659f879ba28a297a3a5cb390be7441459a41c59ce62cfa08bc5f3208d01be5958275165a09ec5988117068e004c00582e300de09f45a0801101f228c432081c5167a15ec25c8e330a1a03222bdcde5097a165a0e2cb2b04ea2cb413e8b410c862cdc13d8b31022e0d1c593833704de2cbc0378a5916522ce403b8073015a004c2cf8549181e1d2c3d9879b086a15ec1d684e91e522cd208bcb2b04de2cbc07c826b00de09ec598808704ea2cb40088dd9056a15da037cb2b167209d4596826f165e09ec598827d168201bc13580ad01f228c42448b3d038a0e2c08b838705e60b84594838d0c82167c7fa83091e4a2c920e2c27d1682120c59b8487166a0eb42448b3d04ea2cb413d8b3100ee02b419b8347164e1524607874b0f6610d2022ccfb1462070c0e290f71676005400683f900fe108c0228a5e99f700541fd4b0b82de3a843089119165a1c443cf827b04e22cac597913b14be33ec58582271c73109459f4cfb8bf644da60bca3108322ccc6d3840d084a108c59a8b3f167632fc2f790f707f5166e0b78611000203bc7328ae5081a2cd42fd8b4108e209fc394418b8366184410882f703163c845938ea50b36446459e816f164a02fc76b8ba188462cea3ccc48701f20a1c7994665846208943014239871a18441ce8b2902ce38e486c40f584f208e2025c0f50cca2cfc007804b165e0ee459b83b116662ce42358799082a2cea3ccd0a91d6e2ca404c87f3222617a42f78b41165619f43cf839904163a72332c0f50762199459945038f3216da07ac485200e0fdc27b8b3b01ea2cac2f78b3f08422ce2158c0f904d609cc5d040f5890a0fdc2858b250a0613a480385d31d6e2ca407c8a31167203d43088c17167e178c2f48db1168209f478b913105622c9c598820900560d140208ff91c29305e07a8b39090a3adc59480f9159a0ac4135826f17433ccc59742b1a00e174c24283f709d2142c592816317422cc43088efb1e2e2cb41588b2681eb2ce475b8b29090a0fdc2858b2502c613a480385d300ee11c45a08cd9167e2b3417d80f497430bf467d8ba0959b083c7a98b2e81f303e452f807b1d6903e659c8611182e2cd407c8b2b0106108c20c842516762ccc59f85911dde360c2e985e909d213fc59e8b41164a2b3413e91311e2e2cc40bf8b268c23025c04d8610982f2ce48858b3900f639da566c479166a11f423a8b41166e0ee466c47998df21a5a3aec099012a18465948eb714bd0c0e139915281f303e41818a5f0446451459f435187fa2cd2181c22101f303e47f18a5e81f303e41a881771652024c0c28b3d03062cc4566815f007a1c5c75087890606425c5969119066711bc59c430386a2))) (q (q (ReplayFast.packedGroup 6 0x6c41dc802b002d0896622813483c7078c1158b2e83c72ce41048eb71652096c595839903c62c940b18225047b444459a42259b9a2cfc33f875d1d6e2ca411281930ea61d5c7328709213220541528303165a2cc41248b41038235f422a911f164d089675b8b290b3e08f20f1ceb71652096c59583991b9a2cfc00380f903c603fc8948305166209c4112827684b7373459f800701f2096c592840b166a31242108b3a85031d7475b90fa84b7373459f825b04ef102c59a425b9d6e2ca40b1826f1b9a2cfc33f875d0412096c59d8efd08d611bc772425b9b9a108459f423d80962cf211bc00701f20402112cb290c22001c07c81010a162cf42378e3683c73adc59480070b3e16840f1417382e205cc88a421b9c72089c0228f4a842b1fcc5d04203843a2cfc2f58ae483c72cec76b8b3c818f2c940b78f10818717a4315409987623362038c071080e2cd2038c2831e962cfc89d879a80df05c43b040078e96001c59280711462030c04c8b2b018e2c9c0b4806f04a61cb43ea85ef167e17ec5a085d31e5a1982063c0c5018e03ba0b0c3991c3902660038b2505f60262038c07114be012c07bcb3908de2cf2038c07108d2030c04c82f3002203e407b807d02c22cfc10d8215165e3c5459541618bde04461088b2a81ef08240ff8b2b042a2cfc2f4912e80e301c403a84690186174c0038b2500de02b400983f709d203c46d9875f165617ec2f78b41167e415c08840c380260fe404c82f3000e2c940088085040e0bec59540998132121459e8007164a11a40b88b390c2202b40378e5e81332ce400983f701322cf427b8b3b009644aa05fcb3d09ee2e8204cc61100260fdc2748007164a01bc056817108de03da023c48508fe2cf42a48b36800f001c0238b41050e2cbc1488b2b04160a4c598828d165a1d1c003804716820a4459580bf164e0a4c598828d165a0cf40d9806f0615011e0038047165e0a14140828316622cb459580990eb6030c2e982f717f5030e04c875b000e011c597828316560a145988281165a030c59a82f71b6d030e00380851e45026605f8b27000e011c597828516620a04596833d05062cac0d9806f04ed011e00380850186030400980111462011c5958099166a058407783ff01f6080a0b0c099166a011c5958007010a004c0fc83f8813302fc5938007008e2cac1478b3105122cb419e80990eba01bc23d8796808f001c03e800b008e08241069142808f0264003808500de004c0238b3d08fa441c59a8f2b0eba3bec596828b19aa2cc2088c4271675011e723875d0132001c06180c100de004c3968e25008e2cc404c8007010a004c7518b350bba3352023c75d010a01f414590ff165a2cfc0d98e711882297c0238b348133001c04280bf164e030c060801302da058459e8b291d6e297c8018047946245142858b3f1b5e0ffa003c0bf164e004c02381e3166a001c0b68ea31679001e07c8047010e001c5948a3702222d0489c8b2f0cfa11c40448099165608945b8400782222d047238006844b078c59a804700263caa003c0bf164e058402381e3166a004c7958099165601bc07c8047010e022439687d503c62cd40038b3702222d0411280c30182004c5188efb165a191433086bd1e5a143c59f85ed07fd078e0888b4101f2011c043808901322cac05f8b2700de177423d91251652058439687d50ccd001e0888b4108ee03e402380870112001c59880bf164e030403780ad03c62cd411b80fb1b9e0e2c59e833702da1c04607423783c62cd40888b4108ee10bc11280f9008e021c04480071662026459580bf164e030c03780ad00260ffc2e983ab07022cf20f1c1111682026459585dd0759044611280f9008e021c04480071662026459580bf164e030c060806f002628c41f68b370866078c12d86bd0c8216f459682f301f606cc790875b1d4a3a343d88729047a044411b41e3808e10cc33a8677146203e405f80c10186001c59883ed166e08940438089164e01bc056830903c60e2c1c48337071a377459782a30eea39346078b3d0a1a15ea219ca3101f202fc06080c3000e2cc41f68b370ba6043c1d68b3487db18fc32181e30d790eb611280f9008e021c04480071662026459580bf164e01bc056847307562cf41d68161224d0eb673082f30fe10eae0b68e611e820bcc72c838b066e303a11bc5bf086a45041d68b34844b011c04c8b2b018603040098a31046e2cfc8838db11669078e1848cda82d7084452f404784a611a405f8b2700de05ac59a848508fe2cf459b816d0a921cbc3d9804682d72ce4005807f081a44b2023c4690026002c21a8433075611241ec8b32800f02fc593806f02d6001c129804708d2121c24484830e5e2cd459e8b370f6615241d68434808f001c12980bf164e05ac04c8b2b0186030403780f91462011c2e9810f0bce2cd459f823707da2cb41128643167a2cdc23c854903c50fb603781b3067a3224185c75b04ef3a3411e423781f2083c10a8b2f1e66297a112c6410c861af436c90df0615011e0038253017e2c9c04c8b2b01860304009825b008e09dc59b40478026001c1128237166a094c05f8b2700de05ac04c8b2b0182030c12d872f0f660eb407c8a31086a151c18586bd0c82011a185c50d0b2d08960038253017e2c9c037816b01322cac00980c10186096c39787b3044a) (ReplayFast.packedGroup 6 0x18742e8407386ba1c2a038c1870b2901be23283d10097005c2e38245008f10f41f440458cb63f12020c29314ad00660bf8f76800f026c12740058cea120c32640038ca60cea000c00105e601c4595881b0082012c00240018082012c02280ab00e22cac000804114be001c5188ae500ea2cc40018b2d04f22d0440d81b9043e17e417f806e800701d459880711656000c0238b250082297c02580450112001c07c81c100e62c9c1b88019043e09640ec4075808a2ce40388b2b0006011c592804114be000403b808904fe166c5a08b0b007901ce1a38a7f08aa04d42b1805680e3012c000800701f209ec13a8b31165a01c45938347044a29fa038c047164a0bec0008275165a011459c826f165e000c0208a5f01120dc400f8b3319f238e2001c04114be0444000804114be000c598827104fe2cbc1018b408097000402280a9165e09bc1388b2b166201c4001c003009501c60228a370082297c0548b2f226e00041388b3104da2cb41398b4104de2cac0398045011201fc0208a5f000e28c42fd8d7d05fe0c1c7c284e9222e448c388400581560112000c00100ea011c59280450112010452f8b390eaa440459a804114be11bc2388b3d168217ec10a4003808a01f40dc820904021b6c0208a5f000e28c417f8977042e2ccc0388b2e8003010452f8007146200140018b2b0002082402582ff060e085c59781b900df02740388b328097082470940018096000c5958047164a0114044804114be386c00c8001003e397c59982f301e9000e001804b808a011c5928163165228dc0b88b3d0082297c20c8b33221a108c59a8d831675000e0258b2f02ca011c5928045011201fc0208a5f0e52386c6518ea5000613a40f683e70ba60d42025c047164a0114044804114be02a459481630ec100160238b25008a022403f804114be2cc40b78b3900962cac17e8004809701bc597804b103501be025804114be01bc10680bf03722caa037c0450112010452f8047164a2cc40b7806f0c0e2caa037c04b008e2c94598816f008a02243cf871100de2ccc063801901eb06e4022807d0082297c00381ff002e0ec411181c4818f011c5928b3102de01047088a5e80df010452f801f00dd02fe022807d0082297c104820d03fe2caa037c0450112010401e8a5e80972cc40258b2b1672011c592816f0082297c179806f0dfe2cba04ec1b912ed01be02280890082297c0238b2502de1ca473282f3000e03e40548ae516521b6c3ac8c17164e0b7488d8c36800b1ca472f8ea5000a10640f88b33081a174c2c88b348097011c0f2830c808f011c11b4045800e03e48838b35008a01bc2428b3d02e22c94025810080df012c59c9107166a010452f8419228d012e0228b39220e2cd40208a5f008e2c940b880be808f2ce48838b350082297c27f8ba0808b2ce40208a5f226601bc8838b3500960114595826f0eba0ec439480c7165a2ce48838b35009603e402383f9145a021c1fb8b31051a0272023cea50082297c025875d00de0114595826f220e2cd423f8b371c9239341068485167a2a543b98b39090e2d0433e82a3071a02140638b2d01f203d459883890aee0bcc19b834703d62c9c0028047023503d60258045165609bc3ae9107166a11fc59b8485167a2a543b98b39090e2d0433e8c4c818f2ce40379107166a012c0228b2b04de010452f820d0eba3bec56b85d30faa106459983b102162d0433e866280df2ce41998b3d00960114595826f0eba010452f820d00de031c59884710e6e2d02037d107166a001c07c81010a1603da022c04114be2ce489b8b39008a02140208a5f00de31bc899406f9672010471c8a5e808b2ce40208a5f1c7217cc025804114be001c07c85ef042a2cf4237806f16820114139820708460bcc0b98b3b0dfe06c2037c0f91e6d012e0208a5f165e012c59f874b167201bc59582830bde086a037c04114be084459c8b2f00de010452f80f903c62cb4644875b1d1a03d40438287050a2d045988471031503d60d9827502d62ce4597874b0082297c0428469090a121c0c58b3d16822cc407a82391dbd078e59c8b2f00962cfc0208a5f19f244ca0b5cb2f009608b459f4165808205aa037c04114be400c59c804114be059459585d30c22078c2428487167a2d0413e841916660ec41fd8423167613fc0378b2483c7010452f85d3226906c66248b2482cb2ce42e985f30506010452f821b16710586701820080971e6c020cb39047a012c6e68b3f00822d0459c848702c20fe2025cdcd167e01045a08799165e2ce400385d30bf62cac137820f00961ddc75281ed036200ac00b81618762092a025c04116821e645978dcd167e17ec595820f04de2ce433f82808083078c6e68b3f0096174c2eb85d516562cd4887807d0082205c7a6404b967208f40f18dcd167e012c03f8b391c1a092a025cdcd167e012c10c804b1b9a2cfc07c80a71e2a2b34595404b81f2012c5958161165e029c78a416180962cac0dc8eb716520584598816507262ce42388e1d167105860f18eb716520a3c0ff8b39225211c40b0404b9b9a2cfc1588eb71652012c59e816704ee2cc41298b2f0eba19ec12d881484a7012c59e8eb71652059c23e82b101f2029c78f8b2d04a63bea13bc47d1b9a2cfc75b8b2901f2440c59782851e65096e00387770ee63a941b681ed166e)) (q (ReplayFast.packedGroup 6 0x5ec2d8490186b20d5448148fd8a522332478c6f1138919ee33d8add0cfa2c5233dc6790cf62b62477d0b71542058c54248bb848237221a2c17f068a334243ac3cd13cd1d863b0890e90db0d544774839860a0e1a40bc6b30d62155437c8648902b1c7c6fb8382901b1714222864e8fe320ec066887a87c7359c33d8d0285c7183451440b187060b8c3b540218042023c12680b0827b060c0bb83a31da102c6058813d07c505560aa815d0ac6407a3edc4b109663e5a3eac3cf1d262e223e9c60f0b7634f23e5c525095215d43e547c590ee14ac43847b987f2146a3d9c49d0d09077e6d481de8b8f3f9400b85c717d11e9e20e840314f91e962c390f08f3f1ae435b80fb01911e6e339833a8f331c2460447978396074c00b47618ec224523bdc08b1cf11dd645d80cd10e91dce256876e8edb230c41e80cd10f91d861b4890488c710f4231475d914a2144192887a8eaf08ec2bf87568eb712d42a98757896a1db417485128eab132c3e283928e971f14176474792020d541b1890a8e730d8c1ac896c8e5f242439788fc8e6b0c2c2ac472f92120d644b740c5818a04ca396c6c117651ca62058c908e231b04874434388720d0a380c08f214d1bfe2ae90868def1944700450d8aca14322c1c6ad0b05086e2b3821a83cb1b640f2425d84ba37b2368c56b1f39009632b80248d9b1b6484046ab8dc21b32255c55f095509160a182448d4f19446154689895a42d20bec17d1c41199e240902c88f311e48024665896a410a331c2e11fe919863288fee862f122418b46458da637aa320c27d0f4d18460058dc28c0f194481345f99172377a2f9c2df1e0d177e1d883bb09c9176e323864d090e36222ecc0a11e31175e01a8dee8bab058c0c945a181c6039c01b87688b3f05a4781459b801e004c79d80fe8b231acc6924111822243e4208840908062bc2088c1110b22107420a8afc8b2334c42118aec8223044469945838d621ae411e4205851e08122bec3cf0a5a42f22bdc53117321f643ed87e5101a39445ed45778fca2f6c34f870a8aa3374c6b9451f8b76147c3068d751711153632c80ce83d3187c36883e70b7607a42ef450f857640fa074c2b701d105be0bd816e8a1b14e4270450b88e637e2282c65b019d12962528b6f0a9a032c7c8447b83b20f6223bc3d5177911d630785bb1b5634f2239cd750b9111b63698de6822304446a94435870e35dc1a44433a086110c04383ff8b163fea017c43d19d612f40728037005e11921f6c64d0c8e0a3433a43ad9eea25cc45e43ab8ad6137a17ec4db05f90e5e28b80b700f10e4e168835505d903de16e837501ee3a7a0b0c31106260a3c0b04387851e081a1c0c5390dd90dc63298d8a86db1f943bd86a70b9503a60ed81df0cb23b52055c119032900a6244818701563ab4014836d02ba03a436086f70d860bf423340e98e2a00a435686ab0d5e1afc37b873706da02ac0ae8293030e0564244837101d2333c7598735024e0ebc1d2818705760aa43198cd719fa41021b8c715030e0a4c2448fa90aa2049c39a83a505760aa43198cd708aa005479740e98d821bdc36180b9030e0a4c244857f026a0d1c39a8e55088d00a639b8293030e0db40ac815d017212241b8838b024e0d142cb8d1901d21bec36c80290d7a13c42db43718e6e061c1b681590156057405c848906ea30bc07486fb0db600a435e82d5074a0aec15481da854f037426d8f3083fb165c093838a81d31d9c38a40ab8526061c1b68159070e057409180ab0e2a1d9c32880cf0d8628ca055c7371b0e12240c3829306da05641c381270b2e1b740ae812305ba03a437b802903fa1af2014ccdf054e00a434480aa83fb0db4149818702b2361c1c381270246057424485971a3203a416e86f71f261b7428281fd002e036c18985eb03f640cc43641fd83fa0c4a074c293030e0db40ac8387024e361c244859702ba0d1c09182dd0b7e19a45f4864d06e2119c01b901d03fa1b7416e829309120c4c67e83970a0a03a436185e686e3404c22389131ca90db62b185691a310d460b187b8867b1a2437d433789f64272199c33311e20d4c477433386ba0d5c483430b825a04cc0c0855286132bc42268aee86072ebc60242fd806e39541ed42b1801a004407242a580fa3ac2144c0db01aa337a141c03706dd0a061e6892c84ff189c629427b907222fc066887884f300d4018815a84ef207434f85c884e335946a4826d88322c6a12dc0bd1cc5095632a8e1684a70b544898fa0849f1964162424b817204ba122c0b902ea04ba11ec04d07f508e632886550591086630e8218846f160c7fd42258ca629e210dc6ab1b2d086630c8a24842b01d430e8ef8822b0054123828d1999014e2968dfe8047008c046813b00a60452107c01100160772101c49d0d01080632b8d7e83ff196415b869683e319b42ed41ed87a632f20f5c2d50e26075c07d801683cb17041f985fe83c70b546fb83a1061e00d457d41d98026003c07141c5a19222fa0e0c48114a106c62ba8a1283170b747e54173865221ea0b7cdb90b2905ae35986bb0621059681185430dae0c4208dc0810401044687c841915fd03e62df862a81ef1afc36b8c531be23b1c18883a1197e3f9c81140f5844e0e82063c651214a191a05fc36504a902762b68f5681370abc1d240778bb23eec8158a0c80eb) (ReplayFast.packedGroup 6 0x47636c84ad0a6637e2082c6c31f7103060818105018204720f6c6bb03d933ae3588cea8afb14b42be49398c3a24e21b6c36106d915ee30e857a97cb0d5c6f641e182fe07821a1c56106851b4625886d09233053c26c80e6854f1344153402f8ac200ba129c6c304a516f614985bc843b087485d4433896a10ca003c167000d148e29188e2922f24642968527122d26ce8449051020525567e0835d0a5e22724a5c94b12aa0d5c4d9494b86ba0d4c4a549d981be2f947d2495b91f2276248ac8f9122a0d944ad4a3f947e1b8a72fc3cd079622aa72cc6c303ae3e1a72ac3cd133d26de1e683cb136d380636184ad16ea1a2406c8fa28b87170c7004e5185ae1c7c06c8b069bb70b5436d81fb06261b0c07d8c419f263e5a613c52911a12e5e06f8c4096ab0b5c509c6c303aa0dba0f6c2d917b607b47f5495799c61164665494d9cf637fa49fc81d0fc21c2c40586e30d361b2c4428b89110519e62588f9687c719e41f1490b834215a47e7904491eb24fc485835711e924fe1ac83651299192e03d864a91f715fc71b48ed830e1efa166cddb04c3098416644a9942612a450c448d927e23b41ab88fa823f348c246811f0486021a094c1290ab11816357860492233b9c1194139972e04e45aa8c2691e70e841d181971bb90d7e1af88f306ba24421afc35f06ca255a726c2bd04663b9c14783a09c93061c1d14e47868a05fc4a1c0eb05e11e864a187a09c7307540e68e1a9c6f0ffc25a81251e1138ce09e83a3030e146a712c6bb05b601e2710c1870306146270ec6951036180a70dcfeb16760bc247cc35f11f12afe55f903691f30d7447c485990b2220a70ac2f11383083c4e0493f86ca0d6449f4e119ace1cc2706c65b01a132ae4468321114932067d485b2960f1b045834aed99563204576841715f9272e4e588469c073fac700cbdb05e1154e256855f0aa61564686858b19a137e65ba877307e60e5a066c363019937be2ae87349bdb0d941b088fa83f301f40fc8fac9bd701fc1644de5850e08ca6efc0bb01c9376e018803502b9374e25c8dce98bb0abc7454c2180f60b1a5c8cfdb17222c64610906318b9324e5c88c5d0276324a6bac6f1137924761be8d749233247448c4dcf8dba412a6e1ce9904d136de26b86fa9b5f2b941d04523917e148c4654d998a4e232a67cc5c512d9261e1938878928f0c9c4c34333866633e41ac8365128d365e00a800f03b9362e811830c9b13002c0334d8385223eb26bfcfdb17a935f6256851a8c97065c2b181210f6d0ffe25a83fe839307243254d75832e0e8a6b3c4af0abe1cd405c85589a7b424467d4d3180f601fc2c94d2580f63dea019c03302b9343636084af0d7933f63608d7b1ff12566007895899f70c4c64cc2d5020202dc1784bdb81c2326216ec2dd17b60d2a67cc35f066533ae35b85f50a351dce344877299ab42cc270477387b21dca65fc6b70a0e4102651c59717b932462578c909943277c15880fb12dd326606c80168b0316046b04c918d823ba43fa474b8cc64032066c4a3019a1d2c2634c8d8e3e0b5c0e681d50d8616fc12d8ef499131be426f4c6f896e3e8a626c1a318930aec1d24c4581720392620c7db09c11c3e334870e986f05e470a81a6986715946194c358a661dca619c5330b61139e22286468967139c03084b297eb159c5fa4c2f8ce219cc0434c2d89b20bc2615c0391af5305e360856d0ecd30561e280cb0e0d303e15d82ab010d2c1e2568fa2950b05dc08241a580fe020c0d24a6f80661f3a259c56d0e621384259815a86130c24583844b08a229ba0adcecd02b5139e2b6873109c2139c25984b107b22a140198ecc950b2a141ec4c058ea212aa5fdc1830a352fc68108f3497cb037c8074339805a3a4419c4be38ad21d9a5edd0230621123e08c848e976714f46f84baf8d861d9a34ec617079e1a745d7457d879e15f434ec69b0d3a2e1c2e44baf9db2376a5d0c6bf04012e66361820096e315bc83a44658e0a0e921e9c14f0749012e1e883d3009501be03783d308c9155e329843d008e192c2df87148357158421e80470356155a5b7c4bd20d2005a025c3d9211604ac0254b4582321af25a0c1cd1f2e17144874b3f8ac23cfa59ec3d1075507861a38130837706ec0f04b3b81b63fb259cc0b702010c261848a6a966f1c7c1c54b35880e32b2599c7cf02b92cc632985670d9d2c2e3f08b0a965f15140884b2d8f7e0e8a595c6570d9d2ca60a784928a170f342dd850a964f1aec5134b2581be30d2391c55f0e4519fe06f867e96171bbc40e4b0385ae3e7a57dc0df201e30d2577c2fb19312b766508bf895af19643674acd99422fe417b8be6952b16ec30685c8950b00dc7b44a7f8df2295a53ccd8f0c9124e630f860f12711ca63948b1520c2355a52fc0390369181635c86b50d7618147be90e294b3088c86b4a578c8e193414681c694a302141c54a418c1607fc49d4729991a1ca45814a378dde0d946d649e786c6279a33fc56d09cd19e633c867f1a1928c61be83a288e311c470e493b8c3a24ea512c40521d528366a48d5b080235924f3d05b019a1d2a4b9cd591ac6102c6b7422184423ae24b7c6dd0a2e30b435d896d93163662496c2d50621244e1c8839917e1243e35e84bd897a12ec00b4303975e0c0c5a2845118292426076816317ca05c461949078b6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ab4543830914c223bc0468431031e04ec55244799626316460d8f6b1a090cfe779833f104e2aa457f8a7315b62a6458c808f04de11e2413c40d1896304c6ac8cf702da36ea19fcd03162230646a98c571ac609bc19f84788faf1dec20e8b768eb31d64563841d19591d66211841515811d3e5638b63067e39e22d4c6e10222293c19a81138f0e1e243bb871714cd001e75c8113000e194434b8007056e044c2d48669149e3bd42a087ee8b53001c15b86510b51044e3a78007022637dc38f82f10d721d641d081790c0e0e2a3acc1130e3e1d3c0038651056e292c5648b570eb1044e3a780070ca21b0c01a80e500261f5c1d081790d26044c0f881a30a7a3ac23ebc2b713811d3e3a780068eb340bc317474f8ca2124c1d2868b0b53270438f82f114961ae432443318ca219a434942759cfa30a475f83a0800f001c10bc2d70e3e00d407280b9218a0d3a0f3c759149d0016002864881172bd465d8b008037007c17d8b42800f001c04585f91d26006c2a0893b1636064c10b82111a16332c1ce881b15ca41243eb419390a62114413885106b241fa0b1c28d048d014641d883d105a20c436586208037064c7498007011617e449d8b1b192a0e946118163071a0b9c7608a4b1726006c028820f13be206c76682111995014612481d700a204ec09f8c5f188a2f5a0c9c00701161502049c1190c91022e37686e7175a314c35a86b105e200d4045853d01ca16bc12a820e81170e8c1d289431d1a292c32a8a78800f18cc3618d95000e022c1d0862d0a7a16bc0d182551559022e52586330c5a1b4c7498de7073a02a429e86e50b5e24b412a881b0e8a18b42df8e7d0e3a193a003c3a50c661b0c6ca8e930a7a001c7748942800f2cc42cc83a31c8e1b845258ec1071a1b0c17386550df618b41ea85a90ba616fc86387d70bd617a43df815f0ebe022c5368ab3011a024c0c98275066a0cc43a782fb03ce001c54d4c879a9235042128af2988f00dc1ed4b7b9e521fba1c2c3f7070a36e25b4c3d502212d961fd811096af3bbc6f34ac98a8214f42d78e1694c733c4681470398fe311c5bd870315ed1d6679485f70099175622c82fb146a306218ac5d5159108365ff820d15320bec3ac420d862a09bc106801b14c523b601a8e228bab32bc20c8cc288b3084422c832d0f121c5c3bd8b6508322da2045c75f01160bec476409391de1e0c3c38e5b0ea6321c543408b8ebe08442ea84590116024c5ab4adf9d1a0ff2534cad315b22b5456f8a6908a2177443a4c9d993a2b1c2048ac2993b10442118cb4986330c4105821115b530c6564821719392ffe6188ac88f271e4c17d82f717fd1e4e3c98ca49de72b2465b840d198529c602083e4841b02541068ef305451d7e538875e9deb1b9c777c6b51c293ba66fb908f05620772772cf9907b5384e40d8e1307413b7e7d787ee9daf17e42a082709dab0ec43f74ed19bee423c6228e9e9d1f004c00780e498f33f6c6b74c31995e101c65b4aa380fa02040d34a8b85f6308a3acc32d08b21e0c5458e8f1545175659a832d11da1e1c3a987831cb617543ac8c79083230c2766cc2319960bec4ab4b6d9d6e2db2749c9b305aa3a0269ecb1b0ef62e4a67dc3f70221334e16a86db061e0df416a86db19f52c8605481a701020b1a57ec5ed009a005a3ebc6c30fad1d7e3af8ac6955b1b4c69e8e150d720b5c1778aac8ebf2b042008ac284eb334c57e8a71166a09d419a87890ebd2bf65638a97154e2bf47498b12955b384c0da800f1d1a01043224a758a7a16bc37d409194ea2a7c5568b17160a2c840488478966b0844538ca71083210346544a71966a32d200ec01d00360002536ca6b14e210045364ec987fa0442763c233070e0e82576c3fb0e532bb43944eb187b60442476cc11180d025e2b388ed0b6500f619a87890e2e00f43bd809716fe101c5bb4c118832101c6084c87811a064a567cc870e2e1e2419a402195b22a9c567802115013ab63bd8b7996f210642128b7a96f32e3c20f8b7694cf2a8419f877b007a298e00f8b7894c329845338ed314c51c066698cf50e0229c2751c3a5155f30dc1d04aa196222b6c8298b1c950f2a1c5578ed31541321e19f877b1ca60002591cc9b190d19ee33d8b22989315943ed84e501c21e363c68c4900c53a7626d8e7187a239c26b8c8dd0a4a233a5cfc56b0fb60eac27083d10cfb03647cb43e387c635c4685867d1ac92e16042807f1b722e7a510c6c305ae1c7c2e18b84836306c45104d3d85aa0df469e4e99839a308274bc6b90785170e35c85c10b851f5e6fb89df0db602ea3ddc7d70f75286624c89f6836306c450c4e9384ea11e2746c0851d2d29460c38a5100e13a061788035035d39de2fa83129ce701fc1fe4e43806e06446c0c01301c9308662986d705aa423c0f181dd06fa088c67d4b8589a21af254ac8010fd20f342e486a516c1275e7498a9492870e941d187bf050a30823eac2230bca402a24ec60d0b761f52012c5671d9200944838e80838b1b1c0e2444b8d8e1b244eb4277889611445c242738fca09da101c49d0406439c6c086850b4609cc0b38e4284af095c4a14e7183da0bc2736c529115920ce29488329cc30fcc6fcc54500f137b635a8a778a8a38924d8ca77203a01124a4c0df14be2bea3f8c7f111810d4e1a9835d1291254e4a983571361) (ReplayFast.packedGroup 6 0xcd43c187891cb61c5c3bd8459089a2d1a22cc423081a2e02226c74f1da62d4a218c2fb11210c2e0b78c05048a008449c8c9d1fb611e2004d09b0dc21b0c173853909b6135c3728aa30e3e071c1858008804318ec46d849b115d00260048acf066a1e143c187b11cb62984010846b089a10c2135c3c30c6e18220b8c4cd01f2006c00186c303aa07344e0862b1c06004c0b885d505de2bf408841718006006c0e681d51c06004c3ed85d3136608b411181d104120e3436182e70a8615943678c4d18920e941d090111ee6066c1778b6f185e092c57e83c30c7a336c13588ef0ebe0bec22c8a6d011611f40b8846f1e71063e38e818e899b000c00d8d3f03aa073411689271af60e941d08e030b8a13343b78db91d91133636185390dca1af416b8c3684a7194433490da8037000c361801b0ca21d9c12984d309ba135c38f82f10d6a1ae416d82d91bce419c3538a570c5e07fa129c01b000619445f986c30ece094c1c2854314ea1754334902f01c21a4467943858dce1e6c37642538036000c3288bf30d861d9c26685430baa038406c84d504a618bc679902e84a71b0c3288bf30ece0e14129862e899b1b0c001801b0ca22fcc3b38de3124e0e146cb83fb02221944162872d0d861d9c37284cd09b21c7c17886b90c0e295c0e3906d088d0e1615b84931b962a8c403827182f2028445d838a8037000c00d82710c6a191401c892d1f3624ec1078d9719e62cc408c83850bf6288231ac003003609c432280390d86195431a87710ffa24ec17885fb1fee28866428b1a8c8b1b9c37686b509b60bc2138c01b0006288449d8a73041e365c13885652022038467981190c8909c66cb85430bf609c42ea8b1b0b7e038464d8cf3070929ce36186550ee21ff42fd8769105b3f6c4164a218036000c37386ed0d6a1ac417880e109b209546798d970c8b0e14394401b94e6000c00d86330c5a11b432284d704a9006e3198a730036000c31686459c2616fc369846d144214e46cb8b850c8a250c61b83a101521d1200dc00314e626cc1c686c30caa073c0eb87710c6618b437090c31c2e16fc369846d058a384c2668e0321b617a41e18643003637241d280a11b85006e76082e7003529ce0018df7211e249c3198a7309b618d48488cd31dbd18d600184db0d8619540e78771127618d42fd83d916360ec46424a738006249c3198a731b2e42446698aec94eb150c1384a7385aa423c6fb80030d8619540e787710ffa09c42df895919f9249e6fb86c31be21b5c26c84d11b52095461046878d0e434a21fc43f010d082e3af820b124e29a617d88ef980e3044477479985f6331a380ce0f1b5d11f65368b1715b21c0454b847d011e1e62533cec11cb92706319862b0446334a00dc58d00363f6c04548ef994e2a4a2a4c6df21050a36097833e81672dec347402395522a645848a7315e62c6414688ef15761524059802292af17b4088401b8ebe2cd400d49398b1a0cfa105c75f04162cd456a8cf508022b4a496c03909b606d2459c71d0e5109c637689390bf609c2416c58d1add1ff62a186e71c2e1e6e35a8c2c8c8336e41d2463b8932127c459463587a22f6a2fdcf451ae1175680784e280072db4001403d8ec6376432780410749001e35983c28007001c3618003007a19442bc81d5039a074453a80910d2e1a4c3128a4f022100f600381d5039a0744048803c851b2bcc5398451162106ee17d864081230f541ed83b30ca6333400985c50c9a0a342fd403d800e000c2ea81d503a2024401e811081231c741fd8a4f0b06004c32780e503760e8201ec00703a2073400186c30a823a643a983a10dca00f456f83fb05ae013201ec6c3000615041d2800703a207541d08a750a7a2cc403581cd0ea61b942d681791d320e1c62686e11d2608243af803d0d8618d431d879a807b0e3417383350f0e1ddc135828b05260ddc12b801b14d21c043fe809080370cd43c4871708b200f43bd801a8c6b1b0c043848b0c6a1e6e6ef8b368f1b2b0c2018ac08bab001c0ea81cd03a217542df83d507b60ecc32983e900261e6c2fdc24701ca1c7a2eac00703a207340ea8d3f0bf2150400181110e3a17543c685fb04651e362df86c30bd217b43278ddf17be0e822fdc111044617ec64385f787c633fa2eac5bf0ca60fa422f879b048e1e3438f43f785f621621c2c71d1e52193a001c007057a3a4c104838d05ce3b0410f822d125a15042fc80030432308c6658d3d05f61c62001c92d0a82001c116821f1d82073415582af05763a4c1c685bf00060e741fb819b010e30bc3018fcd06760fc437c838487ef17e42a082e7034e36e40ba8d230fde0fdc1d885d50629000e003822d125a150441682af057a3a4c1c680030b6e0e8c2ae87ef1c0e16d2001c541045a087c2df85f91d8207340ea86c305ce01443f7871d00060f5418a85d505ae1c7c0f38ddf01ca191c359801301721be47b08559090a3f6c64945d5990e409413885d5082e2c42001c5bf00060fa422f85f716aa292a496c0071a7e075411686e70d6a0bc4072801307f638f4598884587aa1ca2416c007045a087c0e682af057a08241c682e705e6314c7688cd30a8217e410c902512ad209e1ea901d07d11d4e6298d3f1d8d063e527864e811b1ca438e83fd149e0cd432784690f0a1e0c3c3878908aa1ec472d87530e2e)) (q (ReplayFast.packedGroup 6 0x30222cfca970b3e2a9a2bbc253062a0bec4478725101624144a289a106ca15da3a9c7530ef610742118cee8ef72b6420a8ad28ea7298c56d474f8ca2178638f803500061b0c34b86930c5e178436c8e511bbd191632286ff8a8a106a303c6071ac11a4631984d48cff0d2c0a58bae8c8b12b4592463b879a230231cc4db20a918d6042807f058d181e2c385851bb9175669484191a2916a62f190f689331b646e2839686e72c7c54183731579109e87b872888431fbc734841b893202cc213841b08422bc22c7cfff1936327c591454f8a9e002600484070832346a2a7cd1315c21034687401b80362a722a4c5bf01a513365a78a65080e2d3400084cd02762e6a26ac3d50165034e4098c6f002d02be05780d3202d134e6328bbb080e2f12227cc6315010ae615c844f177113365d28407174d12fe317872886e72aac586837315391266059847d88fa107420a8b1488fb2bdc2118d4488f3194434b40998cae1a5c04c869288d70b3458a8d2b1a0e30747ad8cc6859b0b3424c849f12610b3649a849b125d0a36583862e811b214c298884c80072db4001828d16e202320b8c1871f650236001846b011a3a2c2b481a1059a4112046c003051a11ac7458171011a1b0c06a80db08fa0b546298261045a11e466f862c88fb000c06d80d5051a05c4235853907aa1aa474582850ad2068404686c305de09840ac817f0df6098c08c84790dce2eb435983af0716063c093847d189a1ffc0438441078511f664082c688f33a2c29c86e5045a3a2c2b481a102b21bec35e82631b2e16cc2a784be88d7000c14681710a7a41ec2b680df15f619147ac909b09220cd4367846b033a33940ad84ab08f208b452883a088f315b412a894888d715b406f86cf15f600e459983a4851b05c400186c30a8606842b48e8b0a82037c57d815d00723ee474e87ce82e3000c361837102e2379c376808d08da18b411683a50d6a0bc4001814d0412144406f83ad071a0b9c13685a884a7306451a8a9882e305c401c8003051a094c22ac0df1ce1094e129830b9daa0f6a146c171000609b60a383d50922037c61584e084a7094c0f3800284a7000c0b8808d028e18cc5cb83d4841b2b6c681840d19ed079e3298b5c82e3000c33f85f90166023400186330c5638e411681d1074a0e840ce81110b82005438e83f1007902ce64380b3082e09b2059cb11083e3592046c0b3000602340b881e703f33c341ea41e7828e191474e8629213e3e6a0b8c0030a82150c74e8c730d8631f47cd408d8166000c0b881e701be023427041e781662cac1ea41718166000c0a3c56d0ade0f5208bc68d0e5102ce3618767000615b42b4853d0df2045c702811703fe1be46cb80b2822f000c2b68569075a19dc1c682e7022e08242bc82bd1d7a189411181d1039a053c0a881471bee1c7c4d98dd915be083208bc1171bee0bc470986b50d72379c129862e822f000c2b1856d0d86035406d814f0926365c0ee84bf1b5204442f683fa811b12c401c80758e5a0f6200dcc1d0832302a004cae308022b9a001cb6d00061b0c00d80090ca21d9c2bc82bd1d7a2fcc162880702f236e42c780a103aa073434b8eaf1c0618a43128223149e004c2a185fb02020a32004c01b0012000c0b881cd066a079c1198039078a074404686c30fb6380c00985c506163b1c0fc83a705ae1c7c670811709ba1b1432783a108aa156403a844d8c3a3f0a03ac459042a20cc2948e0b089a01d222cc83d11aa28dc43343a79cae0e82185c0130d860b541858976866b00e41d98e0283cf006c10f81cd02e200e4046800900061b0c0f38e0300260ec419a83a705ae1b7c4bb43a780360234001800902e2087c0e680391c060ec419a82190b8a292c32787ef0a3a197414a88eb0d5628fc47443359a4e0bc426d87ee83cf006c10f81710012000c6fb8cd309b63b7a0b8c0090036000c0ea81cd02e2079c76382331bee036416a86c30fb6046435e830b860e0e820f3c01b001205c411981cd03aa074400181f90fb6380c45985bf0d860f0c07785fd1d0e0b5c0e3864e82e30024459801b05760aac10f81cd03aa074404680030d8605c43ed8e030b8a0f0c0f3818f0a9240920f3c5c507860fc404381e70df2137c2a1819b1c9216ca0f3c6c3067619340f382d7204905c66fb8cd301b205c4525830b148e28c4080430b85aa0c4c2c886b1031e0f0c70141719d3e0dd46c5408d8012006c104800305ce1b841c086e7175a314c861864503a207540e686b30d6226cc3a98e03103622cc1d3806b071a0f0c1fe8db9011a0e8a07cc58d00423f6c6b140098006006c0b88009061603e401c86c303a2073470187db07660cd438f82f109c21ad453f433582e200e400d81d10006002418589c1173e01ac0e68e0307620ecc00987db0c5626cc116822301f2182c104838d0d860b9c17784dd12ee179c362864f074211542ac8335078a085441985291c161744226c3651616231a185c0f90a86136c26b86cf189a37dc0e8871f21420734116906707423a3401e400982e200e400d800321860f641d3909b02321f6c248901d1a7e3ebc3708209071a0b9c0e88223045a249c03583a5074226cc0048de70d6a0bc426e8e170616313401e86ff1d1a09141a78639066b113419a87830f0e396c3bb8a611542216464e82fb151a2a5c8298a9e889b) (ReplayFast.packedGroup 6 0x3cc61b83a11496431c04640f385ae250c0eb8fea815701a403680030daa1b9c3618d3f045a0e941d08db9154605e41fc80ab00990236590894280db01a400186e901120234709806d074a0e84551817905460e2c38f9055041502be17d884280db000c374821700061b54374873b0d8601b415a826303ae385c2b884b5015e146c2d5858b165902be25a902109f63a042ad84451fd501b600186d50dce18b470986d50dce1ba470a86b900da1822046c06900061b5437386e90dc213a41c682e7041208b40ea822307aa0e941d08179054630dc38f80e5015a1d7c47782fb065e1e0c72d80f280db1d14054894280d30234036806903aa08b42a2842080d304e40fb8765011a01b404480030d8612b40e681d51c060ec41f783bd00d20b5c87b8d8f1912191a034c08d00da0aac15d81f7000607340ea8e0307de021c0af83bd076204e40448219045a13043b282af00d20a5427486c305ce11f420d90f709fa13fc1778553137e12fc05788b4897f3d7c392880b10221c3425f88f51bfd12fe342849f093620dc82789b883ef07dc4228139011218aa0fbc139011218ac0fb82f106131ca431c87ee83ef01b404682ab0272022431581cd03aa380c0098003095a0abc36186b50d720b5c0e3872920ce07dc327421195a22b2c5558f6515d507de6c787b5010603fc6be413980da0234001813907e607dc11683d50dfd07de2e1871105b63e5a09cc06d011a04e41168844827301b404680030b861c4416d8f97001e206c11681f680f32994108813880db1904046808900da18d438f82f114961ae403c876508fe098c32640798c6a01b417882db0d6a023400184ad0d8612fc184807904c636da31ac2ef0112023407080d900da18c400186c30d2211fc0e78017009a0ec427e841a88ff18d423f469180da023436184bf06121374412406d811a206c04480030ba6126417886330c0a0bc449d83150e0e13fc00d802117a6331c0368b148933000c07080d905de2c1a046c089011a12641ea862b0dfd1266348808d0006126417881d507aa3fac1f98b2e8933000c361803505de073412d85451b8e126426a4691811a190604485bd8a8a371c348408d811a1c7c751408d811a022417780d901c2000c583859f839a122e3158ec6811b19040448003071a023417882d90916092452081d70c66380c26c8d3b04260b346838cc7162a2f4c13780951de2394a26cc3f30c09122e24582f1000618cc30283150e0e24ec70984ff0426006c42182cd0f31023617780d901c2022400186c309b229040e78633160e2f6c69d8213059a02346b284db1d9e12fa26cc0d901c2000c583848b861211fe6cb83f886133e6c25f408980061b0c04486d50dd2378c753830905aa277c74084b902c10c2604480030daa3a9c6f186e906120adc70a86bb05ae11fc6cb833c88ff3a346dc83a2867b0ab415b8ddd07f205d2184c3a507422a8c0bc8b370112000c36a8ea7074a2a8c1d081791b720dac374830907421b0c70a80350cb20f941348ddf075e16f2184c3a102f202ae16b838a8113000c04482bd056e02ac6fb811785aa045c70a42c18d86151465041178dba1b0c25688ec815702241608117010602ac5ca43039f12151428c40ab822e020c0558089056e0af43df82d71c290ae636c8cdf0c11045e0558089056e0b0415682bd0006021c09e811705e206f41d1854514aa41da0dec1870a8a41da08bc089057a0adc15682c1010e04f40558003022e0e8c2a28a5520ee385208bc11701120ab416082b7010e02ac00186c30ec6061c0bf819521ba15c436783d50d1a1bfa0cad0b907720a346da90a2822f022415682c1010e02ac00181bd030e05fc0ca90dd0ae21b3c1ea8116837b0af415b82ad0582021c09e83a30a8a295428c419580060af415b82ad0582021c85c8175006a1ac43b18bed14961944324868b0e5102ae0448003056e0af436184ad0156020c6dc83a30f7e1c7c01a8e351ca223b4358819508fe12141f784ab1c06092c0de4195832a0ae4245851909b20cf215cc48914990656240859f0a3102ae04482bd000612b416082b7055a021c055871f05e2292c35a8175051a0652057c2b906060c2400e80ae832b0bc435c871f1496065218ac0391fed0a36817876482eb04f47198a550a3502ae04482bd056e0ab41608087027a000c36180e101b20c541d1817514aa348c6768709015612b428d85190d6a18e414687288e1336343b384d90a310c5606c80e101120adc15682c1010e000c3618763062a1c24055c6a701560fe400a90248e130e7415e82b7000612b47198e210db2167e31c84be862b05fc0c38ced1b1a1d9c26c8e20835f1d6418a4089800602242a281af08df37dc84782d517d2036408c41af874a2a8c1d08179071602242a286c30e3e13643b3408987420e9455180030d8602246fb908f05aa1b7421181af01f60c1408c90be88471b7418981b912de096c61d804d01de3ff2044c3a1074a05e4551808907150a8e7c4905101fd022636187670e3e022426e83d481130e946dc83a102f2069c38f8003006a1d3c0e6825b191a3934305822303a2082416b808915460dac33b86c3054603940098db102210a8e38f80031c6a13a41c680d90ed204bc2c987530aee1d6413782a30eee1c247508e6508de108c3eb446f8b3e10545488af508de))) (q (q (ReplayFast.packedGroup 6 0x3a340ca803c811301a403c8003057a0adc044819b1bba1614619858505461b0c70a90770b5e1d9a044c079056e1b0c03482bd1b2e000c03683a31c2a1aec35a82d721463a34817833c80f301a40018b8b01122fd40e88e130c6624ec03c83a50426066c151809707aa0a0465880af1815025e29981b50fdd01e60018069171602240e8893b0c66384c0eb81cf17ea1b0c12c8ec104c61dc41ea80a90746025c38f8e4708fa01e204bc2ef012d02a636785af0841025e03483a300062e2c31986c301ca004c05c834f042d0226034800301120e841d2819b0546025c38f82f10d761ad435c82db05b22d640548e8d1c26365c1fc81a317163a340208fbc8153000c5c58f9707e6122a04bc0690112000c1778035012e2e2c361863303ba38540df84ad0a6630cc35e85090fdd025e01a83a503360a8c0018b8b039a096c24586d9022d022604480970e3e05d40544079832601e402840a98112025c17886b90d6a1aec034800310362e2c1d180a903360b1c151828716b23ef423f4097800601a41788c4d05560b6c7cb8097073a0d14116881b0d9a1c7c1048ec1071a2e2c5ba80ad07aa159c2d985870f7d02b610c84e908361ca427b84ff0eca0dcc381805116f210645fb8bd2812f1ad435d83a30336021c15183ef16b1022604482ef00d2000c5c586331b2e38542998e010ee611fc0fb4089806a01a4108839d0112025c6c083da812f01a4108839d011208b46268209006a0bbc760881b00062e2c274838d05ce3a0407280ad0172025c64687630432161400d890901e21cfc6d9878b0e2e0cb475682fb1595025e034800304220e74044803501ca004c177822d039a025c3618217908a3a342a483f8842308b41558069189a082401a8ec11036000c5c5838d07463e240cd80870b0a30cc0728013015a02e41ed8d230682292c39484e907ea0864108801b01e238bc75641b58a6630d41d8877282eb0e744a14117897e2d62044c00300db14cc857406980061b0c03686d50dd21b9c0348df7211e0b541588ddf1d0241243ea831280d301b403480891656045c15b84931b96203c5518270822f000c36a86e91d4e385416b86b90d76378c32b86c314ae1d9421b81751d45022603486c3167e0222046cb2d07490226001806d0daa1b9c044862d00061b5437386e90d86023416b871f1d020ac40ea822d04b6377c1d283a10b8a36e41bc9030811b000c36a86e7011a30dc11683a0811b1b54373822d07490226001806d0dd21b0c044808d05e20ac40eb8548811b01a403680030112075c04640ab879a132a046c0030daa1ae404486e90d86377c16b8feb1a7e10ec2308ea2811334fc3748e1505ae0234557894280db022403681cf03a2000c36e82d5211e37dc36180ab04b6045c7408160822f1b7409c82c080db000c0448df7022e01b404480ab00060b54361908f039a04f64b685c50d6e04642a28dce81570224237800280db022400186dd00d201b43968ee901330b542bc862503f603ca036c08905aa423c00186c300da3d3c0ee86331d7632fc2f94089836a02241d28069165602ac04c813d0eca203c0dec0a108bd04f60da8331011302ac03480890eca085c1788ec1062a117a044c1b5056e0ab415e80ab0112000c36c83f51bba04f410b82f1037a1aec1d1854514aa14520dac0ab011201a424c83030eca0cbc17886b9062a117c018859f036a097432d864c865f167c31880351c621bfa181c0ab0112000c1f9830305e20b6c18a832e8607000c0558499011200d47188303097f1b0c01a82ef039a034c2f185f504651266055808900d2085c1788ec105b60c5422f83b9065f3e5c181421780d2022405582170eca3b0401a8e3108bd085e04480030d86085c01a82ef0932073c2a443038c661bfa10bc0ab00060fd436c80890d860aac15d82af010e3c1410b8283045a1bfa10bc003191a01a405583f30db2022436186bb0d720c540e3845f0a8a106c2f48a2b0ac2162c3ad40ab811201a400180ab0cae31ac10b83a506060e8210bc08900060cbc10b4175855a0adc0ba8ddc865f02240558069065e0adc24cc2ef1c290cbe32b8c6b000615e415e8ebd0607085c32b83031a321a4a10bcded05e107b67af82148157022405581ed043218ac178803501ca15146e380131ab62c6c1ed8c9683db37b400140ab800602240f682f1006a0ac405541ed80061b6453b40ab8db2096c2a28396811301a40018089015607b41788315156907b600181ed0eca15ac59580e101b2085c1fc8017039e2e1210bc56b07a2194c22e41ed87e6170c0f68710815702240348003095a1b0c5cf8e9d09fa2ae406c85d705de0132044c0690ad62cac04480ab0c6207de3f78e9d0e5102ae2b58b2b000618cc30285c30e210226034856b165602245cf8e9d0c561ca2044c069173e3a7424c8ab880d3000c36180691bee423c16a86dd01121ba46298ddf1d020c4c11185e50e01022600180690dba0b548478df70d86022402680ab03ee401c2a28ddf1d0236720fbc00300d237dc847808901561b7409cc2d50d86377c7408e7681570b5436e86c3009a12b406c85d6811302ac0348df7011218cc18440ab80d20224036862b015503ce82f830e815701a41848df680db376c00140698112000c03486d50dce01b4055862d00061cec36a86e70d8616a41f985e905ae) (ReplayFast.packedGroup 6 0x2d63068a1c8167288c50d85751429027e6118d5b14023bac6b740999996338c6118c5f016a34ba001cb6d000500f60108019983a331c1fb8b8e8007000c01e801901321aa41bd837d1d161b0c7dc8263013e044a04cc03d003237dc059809916522b5a04cc0b3003237dc00186dd05aa423c36180990e763a9c7a788ed09ea0c4a04cc01900061b7405981e3211e0b5401e907b0d860dbc6fb8545022e02647a788ed0626141c2c7409980320dec00186dd05aa423c6fb86c30af20af404c81cd01e620e421141178006006436e80b3007a37dc16a908f0d86045c0ee8f4f11da18bc0df83130a0e1a1c77b86cf0d160f4a08bc03d003241ec2a2908f05aa000c36e86c306de38e402681108167006484782d500061b7401e907b0d8605141b781d11bee035408b8f93009a18b462980b2828b006484782d500061b7401e907b0d860dbc6fb80d5028a23b47a786b7062614042838df10165053e3298004828b006416a8003007a1b0c09cce390b8a262a059c5450112163a00cc03d000600641e386a91d162e2c30381710166044c5fa8117055218cc1f7884482271b0c74586070d520a1428882c70146358482284f109f223b2059c03d00323a2c35482850006027e62680870b0a358200cc03d003202cc56b82b70926372c0a78151013e065c1458b36816700f400180b30e82006436190e507aa315436a811703a20054009800f096e18b47d18cdf07e60b5c13a8e6b0906044c0cb819d00820aa41d041138daa0e941d1808d056a1cdc5fd40b3807a006408b81d10166044c1d24117839e075c70d4113807a065c151801900060054009800f136212dc00a893b0c6613a436185bd0c8a15b406f83350bbe0bc435a84d91c5a35f4109846b059a1c54078cd6d183a331c6af81bb1aad02ce00c81d1007a1b0c87285bd04c6033a034c0130db2398200cc01900d20e84001803d074a065c04b838b051e3a3415180b30e821b547868ea71bc60f546cb83f90415025e04b871e816700f400c8069074a065c151819d0742000c1c682e71d1a0e2c5ec8041051e02cc17886bb0d6a0b6c0788dc70a8a37e46188f7f062a158c14681af04a62d9c17d814502260cb2078c56d175d02ce01e83a5012f053c5d74069807a01a417880db01be000c04b8c550a8a02be185841a812f00f403482f101b6035400c80030d86022436a873b074a065c0ce80970ffe175c3168e1309e602b661782b8812f12dc2e286bc81131b0c319862b18de38e2034c2db0d6a1aec01e800300d2022462a8df9062a1912044c06905b20b5c35c86b50d76006401e80030d86182c04b86330c5a1cec1d283a10a3a0674746804104ea0f845b88088812f182c03482d905ae0b6c35c86b50d76006401e80030d8638e400782ef00da0e941d081970546428c413873b07421474746807907c2237c4628bcf079a1ea4214849f11d101e600786b90d6a1aec735851b199e164c2b184391ecd01b66fc83f30c5501a616c82d70d72006401e8afb12920cd4034823319ae0e9c148864e80d300f457d831505ae000c3a089490d721ad452c862b0ce60e9a00cc03d000601b403482bd00320bc406d8ee500f23154322407980d20af46cb803d00320bc459d81bf01b633cc03c4019807a01a417782bd1b2e3fac018801901061ae435a86bb041e01b400180ff012e19bc62a85451cfe37e204bc06905ae1aec36182ad0d6a071c35c80798d161a3432440199bba0064479406980da206c01e80030d8601a417880d501b601e40ee8ee5037e025c39d8c550a0243dc31682b90cba02a6477875f05f622244468e451109025e319864480f300f417880db01aa000c3618e39045a31bc62a8dc70a8a1354329843b199a2f243a187ee80d3025c036806905de297c16c81dd0062117c40d86b50d720b6c16b807907c2000c2de873b0dce14743058088812f1ad4177806d00d2297c01e8003012e1b9c322409790361ae416d82d705de01b40348a5f05b20774018807907c2365c525803d0006182c3198cd90e7628ac28e85631c2e194c044ce5f011242ac3d44089804210a203cc03d0e5218cc3168e7d0e8a06740aa83a280d30b6c35a803d000638e411686e700d101b601e80030ada037c57d8f5912920bc401c845507b20ecc15582bb05b60984332815a80d31ad435d8dc70a8a37e418a83f30c5602ca01ec069000600f46fb908f00da0e9404480790d86080436e82d5012e277c7408e15002612e41898b59044607ec7fe40978a6630d46d3877281131b7416a86c317ea074404489df1d0212e45ac813902c1022672c8c3480f300f400186dd05aa01a40368079062606e46fb8a6707420e940d1837b06fa423c1798b8b071a1b0c17390910412088c0fd82190112277c14184b9010e2d6424388e90cf61c6475640898d8630d406c8da7002d01e600186dd05aa1b0c07d8e81095a30d46d4897680db000c01e86dd05aa01a4036839d033601e40f18c3517ea3962036c03d00d2000c1d1837d00da01e636e82d5211e37dc3618ddf1d020c4c10f8ae519d63ba42c282a8807b01a40018b8b00f202241d083a50346025c01e865914e21784746403d80d202241d281a30d8601e410083a10336025c15180031f3630d470a86bb0d6a1ae416b82d90079025e0348089074a066c0d180790ca207c4757403d96b2)) (q (ReplayFast.packedGroup 6 0x3dc42d843098aca2e2c08e83090ece18aa166cd2915d2103468e42c182aa42bc01e427587a23e5a0aac03d0aca1b0c28e85330a7205541789011039a075435d82db078a40746f7876704ba3f0c22c425d9cf608520aac03d0aca2ebc06c8f97000600f429c853309a214741998281137e09747e1815484bb18744a64155929a23aa078c7511acd02d623a88e281631b4c78040af8b763a5201ec1d1007901a67ee85d515d100f6078806901322d6c07880690132075401e806d05e2039405e80b92116004c74081cd0122000c0d48dc7015e163412e876b1c323f6c6498b48815f371c04c81d500da073400186c30a9202ba04cc53d0a8a1b54753406983aa00f403682f101e2039405e80b92116004c7408653039a024400186c3013201a439980b50ed60d2c21a807b010640ac1548e1901623ad41fc83ad067d02d639981d501ca02f400980030706042c05a83ad02a902d636a839680d31b0c00181cd03aa03c4048803d00da0bc4740809901ca02e405e801300d21dac03d80832056386475a845f0a2633ea034c0f1000607340ea803d00da0bc407280bd0172422c13a806904b9026607280bd0172422c00986530a7a151436a8549059a042c28d8d311d6a04ca036c2d71fd604540da403d81e201b401e806b8c5238f201ec06d01e207540e68091000600f4399806b01323fac00b83fb05e202e405a876b00f63ad408840b5875a07540e680910e6607340888eb5045e01f403f8d2512e6283437582470cea205c05a4099802603947d882f080d701b439d803d800601b40ea806b01e2073404886c30a7a1b5404c82c11fd6005c1788549097202e405d85b9007a0b363b5808320561ee201ec00303aa01ac166822f044200f4181c6190c1e238217ac60f13550b36199853d02661fcc1fc8765010a01fc86e82c9122226fc3058e9482170fe40858765010a0722160c00303aa004c07288150e3e07340488fdd0042397c68940998a7a06a48108e810c2213fc16b82ef01fe01ec75a828280db07540e680f10122000c2a28dc700da02641608feb002e0bc405c8dc70a8a01ac0d482cd0ed601ec0418eb519f50b361c18fdd16d62d22160c0130b8a039438f881501f211140aa409983aa03c42a2806d0ca202646e381cd0122000c0d486c3056e3fac00b82f10a9202e4057c0af016302c47f48e20815f0b04057822d04460ab2160cf53045e08847fe8c6d0f2628343078996856f004c2e280e505e21c7c35a80f90772389204cc6c31d02184435d86b50d720b5c7f581031c4a0ee452b406d800606a407881d5039a0244036821701ca02e41778dc70a8a1b0c15b85bf00d2377c04c8957015d02660e6800304123ad47a9822f044201f403d8fb501321dac12342178e3e20547ee821680d31b0c0348feb0a910ade10c862b04b300846b24069802612dc07280690e3e09d2036c5451d02184435d86b51fd6040c036859b083503c6078865104b23d4c70442b58f2631b410a899a84b303c432882b703aa073470185c51af61b0c12c82d70d7a0ad436f86250d4e19a41dc8e1c856b194415b80d1058a0ad215bce170c520e1215ac71f00060b5c36185c5039a07547288435051a0ad487b83b10836182c46f85770a6223aa15ac013053640ac146851909b617141e1842f0ebe23bc17d888308a6222a12cc0f1039a075470185c501f20cd40e685c501f20ee40fbc00302670e0c12c40f98ca2198432340c7a03a198406340f1839a075470185c5002635ec00186c301e204cc16b871f0d7a03e475a807b1a4a0a6c2af8b6e81f3004c08185c51af606a407c855f088a04a45b78d250b2a12142448085078633341c482c90c7207dc3698435055a008464e82b505ee0bec5fe42b5910e149444442ad98da1e4c44041f7835217ec63688a881f3004c081858d05360204041815f055207dc3698fdb086a19d41fe8911199a1b9407c8021193a2c4c60d8dbb1a0907de2fd8543167a03e2099c1d5000604ca04cc5fb0a8631b43c980991336185c4cc41338502004c0fb86d100d604ca140c0130abe111439a41f7870606a40dc858d1fba07da12ec3830bf6150c0aacfdd04b903c600181cd03aa380c2e280131af61b0c10484e905020b5c38f8e510d7a10d436a82190c560a341568eb51d2201f403d807f053619d42af806f088a055426f83b1004203c2156c003039a075414082d70e3e39443618d7b1c06171435e86d50c5610d400982331e0a0aa414d855f00de055426f83b106110aa6040807b05910a6e097876a851b40841f5834a8503380c009828105e21b4435a806b02661714222855282673f741998383035226fc0998869161e20bc41d802105361d32143cb0f16910a0e1c184cd0ec2153a140ce030b8a35ec36182ef0a921af436a8275843218ac1c181a91fba063463b427195d2101c68e425d8b1a3f6c69642599fba153a10bc5451b8e0084694421181fe164c6be420b87e619d432741f79fb6063463a41e387fa40640c741dd941216720ddc8cf11ba230c47188b50a3e239a0dcc4451acd06d635c81751fd5066e1a18016816b02d40d84005848e00120cac4451bdd064e406871516dd05d621d83e882c31714327415583aa07343618b4109f22dba0a2d0090aa9045e22182f482270f3c50240f387fe10fc33240b5816a183450b85751421) (ReplayFast.packedGroup 6 0x31a058c0b10421091612282911bc9091633a8deb1221084600c80030a8a150c06f856d0fb618ac1788bf10d6a146c24487b50cea01f46c140b18006004c0c8865d00321514058854301be2bec2b687db09d20f147b68bf10a3612240c082110a8e174c28e8383048a00843d18d20848b26bc10a869b135a1b2c3fc89a0841b333c28d41ed935e27541e681ec8323074400c8e3907662bec0c8853d034907de1a9895283231b0c31f80191c7206441d98afb03ee15140d241f7876604720c8c0191c7206441d981a5822208bc0974191803238e40c881a5088a16320d2c6b5003238e41d98afb077e004c2418df9013234fc33a8081032b11147594191803238e41d98afb032214f2070cd2b01c2347a0c8c6b5003238e41d98afb077e004c00a863f0a3603fc04086371bf2026469f800482c71bbc4ff413b8a5e20043f4816306423e2c4e7412f8276103c0978d45081234da0b1c99f0fa6268a0a0cdc7027728345128d41081634ca097c4150806355a08ec6d518010426534875e820711141e140f184320f545068d651a92332c3b2827715163952072caeb1a56103468f40bb935e14bc4ea40a7935636ac17a827480df20743f08dad0f2227d2028c44509760f0a01fc65307d2058c323403d87960f344f4403b85023e5a00dc61102050066001803d00363ad47488eb7014e01ec01f8fb5003200ec117850300de1bb412b8fdd00a100ee01e801b1d6e42bc00cc1d100363ad403d8003007e00640378257044208bc03f8fb51d22029c75b803d007602ec5c58d3f0dce0ff435a82f11d1e06447ee889115ba031462d80e18802345a062c40b080a344a05dc06f04ae3f7423c805180a2113463b8b730276310a037c2d70e3e31143b5403b8c2203fa00cc51d00363ad40018e91007e01ec01d803d0d861594299853904a202ec16b871f0ed607440e6822f04422f6c06c84d109b604bc03785c50ece2d042228b6f0d8a0f0c2b983e1089a0064371880b102220243f287ad0f8e10ac2e583cb09da27b205dc01b1d6a00f475b80c505e207345ed80d909a202ea062c01b1d6a1aec01f8feb05b600f475b80bb8a6615942d981951f51006e01e800301760b5c38f81cd03aa006c69f80c50dda2d6c11680e51bce1acc16b84350e3e0a342b28bdb01b2137c19a83b11bce1ac42db81a5054a19d4483864f0ed60e2411a80e1193a03c444882fb151e10445fc40f181e22242070c0e1059903c617b82f917ce104454440e18f263d1c10640c581760b5c38f803d003614e469f8b8b1d1e0fec62381cd086a0a34062401b81760b5c38f81d5007a000c00d80e101cb039405c876b069640ac0bc85b481c300f436185650ece02ec38f80d90d86073416b803d0aca006c0ea8d7b09be25dc3628bdb07620f1459e80cb03a2000c3f7862b023a241c3b5810901c2219c45a88e7107a126c0a040e1842a39b447e849b1c1639b40a08832803702ec16b871f051a07540e680030d86006c0728e8f188e150405c876b0a92020c21a83f9018b23bc218875e803700f436185650ece02ec38f84db007a14cc06c81d5039a35ec5ed856505ae1b0c00d85ad01c2031437d834f0c7a055200dc0bb0e3e03640e68bdb05ae000c00d80f12056361c1c4829b05162032078c03d0aca16ca00dc0bb0e3e136c01e853301b207540e68d7b17b6159428e82d7051a0744361834b01e232cc37d81550fc601340778afd0d8a08cc3298f050032187410a801b1a56106457540199f8622d4473849b0031006e30e821500360f2c7aa41558e520f0c66f862a81e302ec38f84db007a14cc16b828d00060314394854f11de088c11682f90ebe22044438f49072213aa070c71f01b215942d68b6f0489031638f80d9039a2f6c16b81d100061b0c1dc804d09561b7c2fe829b0bda0aa411940bb83a2031405d82f10d6a379c0ea81cd01c2024400180bb05e207547f581cd018a03841c1803d0d8603c41008fdd056e17e472f8d1481e3000c034c3830836044431583f30bf201a205dc0e11d1e031401e8c4701762e2c3998e8f07f6311c08840bb8006038474780c50836044405d81a51b3e03c205dc0c50222106c0708e8f007a1b0c2da8485200e36d42f180bb1f2d03c6361862b0bc617b40ea8dde818b07440708003007a03140d280f105e207340ea82db002e05545c58d3f07fa02440fb4155841616b42d786bb05b641942aa86c30d721ad415281a50a822d647fb8154841705dc15141559e7e292428e876706660e0c0aa854f1b1a082a062c003066614740708383007a03c417881cd03aa1ad416d801705061b9c3058fdd00da1aec7548195137e03145878a9510610a0e07882f105b607340ea801701c200f40018541050e0244141428785e21ad435d83831fba0b04062806d1d520a1a160c57f04760ee428d4283a04213fc07f807b00c60a0a078c0e11c8603c401e8d3f1716000c07081d501ca004c1fd813284eb16ec2e487d3079a26dc4cf8369138d03c60708e4301c21504078803d0ace000c329813308ce117478284bf0ec903c607085410a3a00f400182b101960ccc0788ab70aba15fc05c81d516dd03c64df80f111863a0c45a4155937e26bc078c61d127d03860e8803d02aa038459382f081c3055401e856500061b0c06c80e10cf2137c13a83d901e20ec416081a50612)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6034801901be008c0018d3f00d717e42a083831fba11346974069803238e431380030046006403583b115f61504117806880d7008c3138003003207441178009801e0e0c0368fdd02660024136851d04ba23aa011c0190d86008c16b871f1c72075406a8c6e8047008c0ea81cd0d861522011c0191c720064003802300d6003c036843b008901ae1f981e5078e15a436183d5092e031a02ac23b0afe38e41dc8e368047006471c8023000e2e2c35c86d907e62962011c6d9000e00642f485eb1c7223ec0078b8b05b61aec36c83c70ad21b0c011805516b2146c2c38b5d026a4174748845b08ae055202ac2db0d761b0c810820b01fe05640408061038e06d2011c3d50d721aec36c856904d61bea003c0190d8601e416b8f590e3e38e406585c50046013400386510c8e10bc1e0805500d61b7c5ad851d1fb6025c46888c50f1e235a04bc8bd0a96234a035c07905ae00647ac8e390e3e0a342e28023000e1944323804d0cce0ee404c851880ab0ecc1dc862503ca3a14301853f0442163a003c01900f238e416b81d10046073438f8f59000601ac04b8007086a02a40268ccd051a03c2026c1270ac612ec2228558800f025c00c80791eb2050439989fb00d607440118003000e3ed402a83e3195628a2003c097003201e416b8f5902821ccc4fd800300d638e40118ccd0e3e0a34361834b0692052c0a186fb0c7a001c1dd80ef009a1354362822b0bee0ad2003c3d5000d050604b807900323d6429e40f18b1a3f6c5d18887110a223444588830a3e222204bc06b004601e416b8019039a074471c800303ca10d404b80a99f6a01547d64097812e1b0c03c82d7003238e42e2810f1eb2008c66681cd00d6079421a871f051a0d2c0a48dc703ca03c204bc6c300f20b5c00c8e390b8a3d64087854480d701e400c82d71c72008c66685c50e3e07540e68f5900061b0c116822f044601ac05483d5021e14f41d680971d92047e0428e6e821f12dc765406b80f208bc00c82d71c72008c666871f01aa07540e68f5900d618aa04bc28d0696050c156406b8d862bf41ea8b2e8047006403c8e3905ae07442e281d5039a3d6400186c3004601ac04b80a9016309dc75a824481531ccc069853c812f006403c8f59004601ac00186c30c4e02a41b8809681532ea41498e6e812f006403c8f59004601ac1ea862704ee088c117865d05ae1c7c146811f090e02a2011c0190d860dc403c801905ae074436180031eb238e438f828d0a8a371c01180970cd619a41ea80b11f6a3ad420d40b180f20b5c00c8f591b8e1514001871f16060d2c08f8143057e31b430a409786e20f5426a8141004e08841dd810f01e1008e00c807905ae3d646e385450e3e0a3471c80030d8608b4117822301621944335866d18a22d7437d867f012e0f540a58153071234441a7815f0c861d4c12981af1b76008a058c62b0bd2179c1da811080f3006403c8e388127009c673407980f202c40e88092818726d44b54093801e004c00a8651012640943494079816233340fb8079077a030c00c8275002a02c432381610caa091c8128d7700fa3eb20fbc079077a006413a80b103ed030e00c80b100f209d41068003077a003c00980150c8e058431586f90caa091c0f1807d01021cec03380c30fe62dba106c3bd03ef000c1f983f1001e004c00a864702c21be432a824700fa020403380c30b2a2dba003c5c1000e17fa07cc07d1221038635986b10785031e35d8e96814f08bc2a74079801e004c00a80b10032000c2e280790c8e058437c8655048e01f4040808500ce030c25d8b6f07861654053874107a9029e05885c500f2191c32a816119ae0054123801900fa409405340c3826a3cf2053c0a70c563eb2053c00f0026030c15c854304d901e603c80b10b8a031c07c801907662bec22281d100060e0c05380c581c2031468784171a35029e4df8951136a029a03cc3b300f208bc088407983a21b0c2e280c70dca0f0405880f900320ecc57d83bf001e000c29e82ef00f21be47b38bf1041903e63138e3e818f0ecc0588019018e03e20d6cb731a56114468b4191937e18747af87251bfe202c4a58ed903ed01e622083b30b8a004c00a8019000a020407f82ef00f103e657d862b0a8a04ba063c3b30b8a030e57d80c7018617fa063cafb018618241148b2e81871b6429d8210816300640588275018638e41d881908187006471c8019016209d400a83bd0186074407c40c38162006406183bd001e09d424380030d8634fc13b867507da0ff404086f90caa1b5403381ad018e0132061c1d10186006405883b115f6005439083bb001e000c36185451b8e1084013859b01e2085c177810e8187030c0584275877238e20f3c8010e922d843f484c283230b4c0bace39023b171408ac11502e902c600c81e7003202c408e8b5b1d4e1ad417880df013104760588019023a06441ea80df0ef1064657d8e3c823b0744058862704ee064400c8003023a00e41ea826d028e426c74480df0fb61d047b3827502b90476058862704ee3ad40c88019023a044213bc07d00fe19d213acc39207a2b147e8411d8d862bec29e825705e2075406a8119023a38e212bc6bb0d720f0c71c40b1803202c410842518b8a03e2108c9d907aa0692063c2ef02b902c600c8e3903a202c40078013002a00642a28afb076e) (ReplayFast.packedGroup 6 0x293c04f407d9b160d2a039cb39049602fa01dc1cd03aa009c6bd800720f6040c028803f0ca2187400183331bee03645f9803b1e8a03e2013c027000e040c028800300f9009e3708007020601442fc80270e3e032c355861d00060134371880b0fca1ef404485cb0f2201ca03ec6e10bf21aac30e891516bd01460ea81cd05aa1b0c36e896d0626171407d8f96804f00fc0e681d501a2040c30e86770dc2082408585f90a8201441198fad004e01f406f40518dc200fc0e681d501a21504117865100a20442085c22d04563b5a06fc24701bd014e328855f00a62dbc22281290cd61652081c223043e11e401f40ff897a040a078cdf7000d037e6658b9319c6342c04781b3049a099a068cdd107ba419c12840bf8b1a2e42034c119022a005a029c11909ce005a01fc00705aa00fc07f8007007e11bc0ea81cd01a2000c003803f20f6256c30e8d7b1bee014c03480bf078a36b43778529141502fe01f81d5039a35ec068851d0dc21dbc2fd4069a0f614746fb8bdb167a1b0c16a80d902321af430e86e10abe1da45b78445076240ac2ac862b017e1e54110806914a6104451740bf868e064a034c307069208d47058833017e39b2029c51d00a626fc6bd895b17b601a426e80df1e8901a628e876f1d2a16ec6cc88d880a71cc40dc8bda807f001c16a86c3007e1b6c0fd85bf0cc631043a5403f81a2147400382d50d8600fc38f81cd03aa22e44b6825b0b8a373c08c404d809a38e201fc0d1000e0b5436188b9039a07544b685c51c7200fc3618003000e187406888b905aa07340ea896d0b8a1adc28e833300a61e94098811902161e7a01fc1d5000e034445c86dd007e37dc06a80f0807f1b0c003861d01a222e416a81cd03aa25b42e2851d007e01a4053410b817a373a029c9bf038a231402988de81bf241c2d88597010a12242208a4902c102a637886a1137602a44de40d1800e0b5406880df01ff1b6c0fd85bf217d037e068800720f6037a068c00705aa034436d81fb1d760c3c0c18ddb1931034600382d501a207346fb80db0196035400186c30c3a04644b686ab0dc6202c3f285cb0f221a7c039c6a50f7a131c03940f185aa1b0c5a040d1800e0b5406f81fb1d023aea01fc6c3087a073401f86b70d62422c32f82e901a2412206fc0030c3a037c34c86c706be03c207cc9bf01e337fc36388e481df12241f640df8dc6202c3f28b5f0fce368c1af40d1a146155a063c65301a102ee3a88e1081631bbc50d40a9879e37845c440a7916e23142be88de80e7258403989ce812f08dc0434093869243bc1c440898d42131c0b1407995d6345c20c8d2a80db160c0c7406b810a081a034c55d0ead019e0d88d6e80ab293c34740518eca042c00a8250804716e474a401980460064138400986de00241ea40239a1e2b842088d14803310742018ae280130f6c3588114800f1b0c00c80070ad21d9c004401b883e109468940098012008c16b81cd086a1c7c00c828d0006001c7db80d5019607540e88e391eb215a4361804d0232014400d806b1faa0dc403483d500ce0d24121863d112201e4036822d00a9019e08f817119450156033805480f3227c03c406792260e64577405597c20bec630401b80a20064011871f01aa075408c82d70006001c7db81d11c723d640048b8b0c56086400d8ccd07aa019c02a8eb504563ed40d68ce918ee0e6444d405587aa0b5c0ea805480a30064011871f01aa075408c8e39009a002416b8003000e3edc06581d11eb215a436183670692090c028806b1faa0dc4034863d07aa01b411680890fc616ca044c3d507861acc6f3851d00f20e3c1c88ab118d2101c6334079913a229444d849d114501b637389110d660b2473983c280d7008c16b801903a238e47ac80090c56086436f85410bf2006c5098d49199a397a028c02305ae006438f80d503aa046471c80090006001c7db81d11eb21b0c5c584b70c56086435e801b0d8a33341ea8051025e147472f821518fe0e4445340558d86109c2104051948643dc2da4023803238e400c802305e2037c00380551faa194c1ea8b8b039a074400485c503c6014400183830032008c17880df000e01547ea865307aa2e2c00481cd03a217140f18fdd0ad201a4394865307aa029a02ac01900460bc406f800300120154315806a80ab006471c8007003215a401181cd03aa0bc406a80790006037c0e883830012022410c801b00aa33341ea806d1a2d01e62bf8b6e80db00f44df819112aa04ea02ac0bb03d9008e02a801900121ae471c800f05b21aec003856903a20bbc011806d088a01e428681e307aa095a033c26100ce009c07c40798032002471c80070ad2003c01181d100da0bbc315801b101a024c5258cd7046501a675a8eb71901015600c8e39001e1ad4003856900aa008e17781d105b6056c0368f6700ce01ec09a401b8012000c0584009800600640048f591a7e008c0e88e39009a006c2fc88c310ce229c76d88d48037008c73d801900123d644748621118900260018d3f0032002400d82f101be008c035401b803238e400c800700060e0c004802303a2006c116822f044634fc17880df0bf21504156819f03321b0c0ea80d5039a2bf46178ccd16d1002600c8e39004601a40038d3f003215a400180790012177c035400983a201a469f80230032000c69382210011)) (q (ReplayFast.packedGroup 6 0x1a2021c1330086027662e81b4808704cc0b882af01a202740d586591b96074c28780ff06f6021c021862504460f5437085431e8a0714009812507f63f6c58c8d59080e351a0e2c10120b21bda0d5c6e10a863d140c1c3d51cbe00846a0409d826615340998171055e034437085431e8a187431581fb1a9e12cc59c8591013a0f1485686e30d9223420b8c6e10a86001c30e886f025215f42bd8f950ae630147ed4133800e1b840da82af02e2060c36d81fb026607141be81ab189a071a0d5c65b0dc215042fc85bf00d219c40d541c583f61b6c1cf906f1fa636920d5c0e700e206ac8768d7e826704cc0dcc54302aa1b6c0d481fb03a61e5c6bd8fe51fa63b1475d837d1671060e32d82af000e1b843158dcb06fa383407385f90a8243b451c82010df603fc2b08d7e82e306d437082f3044608bc0dc85d30db6060c6a781c50bf205c462683d706fa071e32a8c2f00d105c630e8170838b0abc1c68209049204cc3708f450a8602ec7ed858d1992342458c826f012a36fc14f41b9845e06d4370862b0926372c1be81b900820f5437085411b720ff40d241b989261964157824f02661b847a2854301fe36e47ed83fd1ab22c642068d6282e305c483e41b5800e06ce37089da835b1aac30e86e113f61b8c40581ad0c3a1b8c40587e50f222d4447f83590f9a25c20d6c7bd0fca1e442e58b510d4a0d8c17584c7123505c60038747035a393c0b841ad8e5e245c2938738825304a445041a980220b7c0fa900c83471f344df412382460d3a077c0ef0c8d01862b1812516dd0116030856f008a40ea0cfc1551fbd066640e877d1d29064e2b7845b1dfd01160ce8197055e2f0c11f8087086e0112082c0151ccd040e08181050269064686a8bea831f16ec0a4404b895e012c6eb404187ca372c249866b0346010201ac0351916038a0c2c4912109060e31281fe82eb1b8404489da8273001c09c41738ca218943874171800e261434e897e82c71bd43518dac81531a7c05441618026366a028c0510639057e2708cd508f6137a0adc0131ba505562588b3c82a72964319414b81ae0a9a039c0730fe9052637787ca82831864285413d92fe1f4c4c8413b97de09947dc413990560d6443540978b02025a099c6c10caa1dc2097c97b079e260a094c32710ed045636e80fb09723dfa089c9871145043e2658cb90eea20d2085c6c90d8e251c225400990e60ca40044091895e157c0488d0c820b36245f74103834215a43db40d3891a2f941b1886c802f034c00b86bb07e6146a07fc59509121a4a078c4ad0dfa335407840f996ea1a24256853301e307646e780e281c3061467640df97d6239206cd04d0a5a43347b140d1832e41aa063c17310a1030e2ec83a4817f14c443b40b5930225e41e4893c813f027c1b183611051027e42b83651055024666881448113001c80088a880a3000c028407d8dee021a039c0070d86388a034c5bf21b5018e55f8f42806300c41304053840622aa028c05106560c8a028c007139501360eb81cf1c05009e298886080132134293884a800f001c0138ddb001100fe30c8a9480131b0c03e8027007e38e400482d70b8a043a004c03f001207440ba403f800e024403e86e9004f01f4013800705aa37dc06a8068804f001c078804d007e009a026c07d0dae01ca01fc07d000e37c429c8062804f01f436b853d00a6088c5ce40258ace3cfa004c6c300a200fc16b871f1c7207340ea80d50012001c67c80688013014401f81d5039a0b5c71c86c3000e33e4028803f1eb200240e8871f0196000c02680250ca2041429f89fb0b1a02cc01e83d51a8d00960588025004e257c473852306ba3e9c400402781120d740138968811307744008a031f4e281201fc0510d8600fc00382d5027100fe028809f007e001c0e88df701b603540e6811907aa14f40f181a4807f027c028800900061b0c2b48767000e074416a8df70196036c06a81cd1c7201a40618089137e00fa034c6d700d1027e028907b000d014602880070123002403188ea811311145a08b6f07aa1f8c070405180a207340ea871f00fa03646bd81191dc2001a028c00700fa01440788063095e0a0433e407d801223aa029c00705aa3a04189405180a6001c03e86dd1f1e014203ec00700a6018c00380530dae03c4039c2d501b201a67c7900c80a7000c00481d1066626fc05a89f8807f20043f4803f13e6368c02940638dae0b547408f8f0625014e08989f6807f200c40087c30fd2173c35285bb0992280a01dc0ff002d00be35b85c516f9009601289e0804f25744b3849d12c500964e689dd139212744e9400983a200fc0048625000e1b6c0fd86008013009c063803f004e2e640ea81cd000e0b5437086c3027a1b8401f802700122e6430e86ab0a7e27ec371880b004a000c017804d105900be52e89150e15009638f81d5039a1b0c117873d1d1e02445b24009807e001c00480510446087c23c4009804e07540e68007001201a406c8df68013009c0ea803f000e187416a86e100061b0c00485f90a8200946fb8175005e3114740858d18f20bcc1048223045e0c3405f8ff300c500966eb8024804f07540e6803f0ca2001c30e82d505e61b8400182090d86040c028802720f635ec754803b0e3e2f6c5f980d90b8a06a4029858d1e8a150c03e837f092a01cc115822f0d2a) (ReplayFast.packedGroup 6 0x17ec2a18d62817f0abc15d839d179a1bea04bcfd71eb901ee5c58c5303423a2c287891d1e260aac1138103017e025a02fc04521a2047402f83db1bad017e329843d00be2e0a030d0d100c2192c3f18595091200ec042807b07b1037e1ff8117181e143c1d0837b086500fe01f83cd0149035e46888e901a323140a088e4817f1b5c35f86b70d761d2a034d02301c200aa01dc72301ba035c08c803a808f03447558047171609fc37488e5118a01a430680bf11bd01a646288db0c1e18ec034404781a23aac023827f11ca23a40a088d0808f034436b80470097379c29c88c4808f034446280471fb6237c75588d711a223a437785251bf9011e068827f0dae011c472860f116e1f4c1e587eb0f5e237c6b988d0808f12bc023865f21161ae48118311009637d206cc3cb0aa21f4a068c00713b50326480897506c6243204ac3cd0129031e063894106ae25d2063c36106aa253a050c3d50a76028205fc3cd00d102f637881e6817714ac05340178db607ec00b40ad932a0d6c4f240a783ce1a7c3508b870b9d029634f86a1098a186423940698a56079c63886a100d21faa04ac619093e17c45e88e450a561ea43ec87f70b4610b42d38685012a0e540b38e1e814300f44fd809d81123502047c3cb10e900ae2af802a811327bc50c8a1e80cf0b440c740478cbe0894023908b1a4a06046c8406590021fa43c88199131d00ae2578144804f194c32f843d01dd00260ba800300560194867802702ea00ac28e851100ca019c004809f0c3a43b446b86ef0331019e032802b004e147445c855d0afe16c2032c00903b605d4013802b0a3a14440328c26804f05d40018027219600aa013c02b017e00ac03380890012027c013861d0a3a3d1446b86ef1e4e30540cc40678056019c004802680cf00ac04480bf0ada18741b0851d1e8a235c37e86ef00cd022680d84af0abe00ac28e8cd50e6202240ec85a11fca02dc7a280f103f63aea044c02b011212bc2af851d19aa1b040aa819f1e8a06fc8144089805600240ba864b0a3a1cc40448f448057002430e8869005621fa044c0d701ba157c08b85c7181e11145b38143074901ee123880c80cf032c0cc40658dba1a245ba80e305c203ec18981fb01f1015e3f2836d1dda1742015c36120f900a6617899c802f189430040098012000c0448009a036195400481b3055e3a2c00b8bf3074a039c30e90ed14763f242d78fbf17ad00260d98067203606cc03d8009002e07fc03280290cb6015a014c06521c200ac124802903f608242e9838d0c3a1b8417989fb0a7e296c6858ccb04de07bc7528777053e36f40478c9505422e4a032d0e1005607fc30e86e10052150c0dc806480f700240d98017203643841d083a506fa41c2033c2af2035002680d80090366019c282804480cf1954004861d019e029a032cf4504b1002600b81b303fe00241578017036607fc004806500ce039c03d83a503fe2a8c6dc867507ae36e4551865b06fa069c1b5881f014a08cc666830505fe1e5c25c80c908c6078203dc1ad0365019e7068065802e06cc0ff80090caa0192004c61d018e201403381910a3a002436e80d90d821c1c256803903bd019e427832910f1019630e80a7002e06cc03383a503a601940e981cb04d21dfc6bd80a100f63adc11983a10dba35ec36086fb060a0bfc162809d17d22d1409889190f3d02866dc8aa30d82069c4038bd90b563d44522871321e61c9c2ef4067802e06cc03383a480cb028403240678f9a07fc5518db90cea05bc30e86e11e8a150c1f180bb00cd027636e815b1cc63dfa014c1fb0d9a3f94014879680d31f0c262405b8db60b5436189df1d0202f475d83110bd617bc2f28c2880871b7416a81cf1bee3a3c74081eb1c1e0c4a00bc0170006022400bc017203501061ba82dc802f005c02180410369010e00b80430dc218ac0da83d706fa0dec62681d303f6021c2c283f51c5202b2014c0fb1d75005e02181b5002e00a46e5837d0c4a3b0c36e80070dc2072c0e9872d1b8e15140ad8797146626c425b819b21da3dfc51c8119092900a600b8625008606d4370805b0a8a056c6e5837d06f6196476186dd0c3a088c3cb84b70052143c07980871efe0fbc1808bcb062e3aba014c6e11b8e001c014405b836a005c1278043095a1b046e5837d0c4a196476186dd0c3a074c02d80fb06022d1202dc4ad000e3dfc28e80cf0053037c83e880b1c9e1f9409e4017836a010c370862b03f6353c00b80570396074c01480fb01fa1e5c25b83f317960ae475989b1068500a60e5862b1a9e07ec36e906f1d7641641be86af05c200a202bc6e10a8a371c0c14017808606d425686e10c560abc0e9805b002e03ec66f86c10139005e2b682af01a2074c0e584ad0d8218ac0fd86dd20de3aec82c82e11fca01a400b83f3203a054c28b814b0e6e067402b405b83a6072c25686c10dc218ac157805b01f6337c04ec4950741016e25686c10c56353c0fd86dd20de3aec82c837d05c23f9400b83f305023acc0a940298c56074c3cb801707e6054c75987370686067402d802880d318ac0e98797002e0fcc0a981951cd5010e099809d0266010c00386e10a8601a40e581d3033e0112034cf450266010c32d80070c3a04a42828f95079a01a4312810b02261b8c2dd8d8480d3001c370862b13c61b6c0fd8e450cba))) (q (q (ReplayFast.packedGroup 6 0x19c192804d113900fe3ae8033108e011401f8923079a0254052861900c900fe1ad803f1091010601d8df10a3a03dc020887700b222f444a83cd017901060028c530c1637c428e80f70082017c43d8c530c1637c428e8067809a21c2032cb610d4a2d2a02fc05f11d101361e68bd1093e1ea410e842c808324944998929079a1bc41aa81e68077005c002803b1bee013400a804105aa1b5c62986e90c4600ba020c03b20f6005c35f82d5009a37dc00a800512b21b5c3168535005d00ee00b8065000a00ec36b86e70c46182c6f3851d0dd2093c02081a300ce01a44c6406780ce26444c480d91c1a25fa033c8e511a2226403388d680d3236444a88c91fb631ec4694065800a019401dc03b10a901964748c530c1637c428e86d70dd2010446f805f10fd01863fb8d4d0b4d017e44c849f0de20d547b7405986aa2252029c2d5041e403470787fb06220204080402985aa37dc06d80d51e9e403200bc025000a005c014402b80b20f346ba80af117d00a636b8de70a7a0b5470a82d50dae1afc6fb8d9701b62cec7a781bf0a020c4a00bc029004a014c00b86d71bce314c311860b20f61ba402f88f910d20a5c0c682d516a21f243ce851d07360d9c188802b01da01a434d86a50b763f6c27788ca80570b54188816500d2348c015405f805222a202cc0a71aea36b2029c0250052014c00b88df00b2017c43288c10c760d7405d405f8c360a7424f8f8d0d0a0f343fb885d06ba2d4202cc05913a2187c02383cd0ba21fac74d8df680b3127c30d885b113a0a641e68f8c80a700a401288df000a215483d88a911f2187c4348b510fee35e447440478a562272022c52b109100f600b803b91520c9443f4033909a22841928876805f00bc8058e2b201900be188830f02362ce2014c003004b00140ed4017800a2152005c1d90bbd0026629862d000b002400380050016005c75580ac802f3aac0038ec3132a0d544e2400b8016005c003887e802f00141ad88a880170024002800b000e005c01282af0f9a3a2c06440259a02031c1ba86a911ee240a00bc0071be2005c07b80d3003b026c2d782548017001c00e800910fa0074002835500161f340048896803b002c32a87cd000a001c35f8d3f18a637c412a809b0c1614740c48919003a00945b880cf18a200bc01487ea805f1e4409785d080531f0c3ef80b51fc2169c24f897c804b1f3409c401d8136095432a82af04920e34104835505d60d8c7278b71019e05440a3822f044626dc0008a7b17622eac00e826f1b81002e002800b000e00244ca80091e15002e002800701ee1e82002c089000a011c00580178342026c5b8807a801700140238df10a72001c8768df10a721474629860b01ee005c00580a91529005e07b8df10a72314c3058d3f0d7e35d4012803280171afc0124005800a011c004800b057a194400b850f123a07c434940179d56001c3b68eab1d8623c40b982bd000e019430584788017002c02380170052158c06f4029808e005c0028009005e00a46e38545007a0f5404e4029808e005c002800b005e002400380450052238c17188e30b7602c474a40298ade194c6a785bf023a151401d837d022a04d402c8c2f005228b421b833a8077353c0fd86dd20de0c3c0be82791fc900be09b8c531be203dc5b8802e806720743f08dad0f22023a017c9bf0a3a182c1c68b510fb21fdc54a88bd00a6230200bc00911d6005c017800507aa001c0738e5f21da00ca017c6bf167d008e269844e802f001400480170162001c3b68dc711860f343a44017800a001c07380471a7e008c78989bf013600bc1ea8e5f002e00ce0108bba805f3c4c1d1837d06f637c428e8c530c160e9414a8c0f086e194c0e4865d137e2d443fb8683152a281a011c04718a634fc002800701ce002c1c68209154636e433a802307aa00bc1ba837d073a34444df81311cbe005c5dd8bb117362f045df816d08e100be07083a101fa089c1864023808e34fc5518db90cea314c305800b199a0fe401783751a2238a43cb89bf1546008c524814e805f011c69f8db9154619d466683f90016038407e817b02d61c6a00bc7f11c9609ea005c0470016005c2b1802f057a3af43b3850f123a0dec356807c805f00240028bb30142011c00280170016001c02f4017800a2ecc4fd853f000e039c004876d1472002c00b86511bd200f423b4017800a2ecc4fd853f000e039c004876d1472002c59f80a0801700140238bb313f6002400580b3005e15e40198017037500ce058856f10061f0c3e888c3094a2352017c189176627ec05980b101dd002e5d9853f13f6001c073876d0b1a02cc5ea40058112011c07b8089218600cc04486d7008e1ba4629860b1a7e00141be800b137e01ba015c9bf1d29002e2af8091005603ac096800b005d001662980f50dd23aac69f8097061a01a4002403381121b5c02386e9035237c428e8c531a7e15b45b8891d04aa03c46ec806d00660e940c4803b137e3f6c2d289f108ea287201dc007192100ce2b681a90d820e7405f822720460c4c0c580610076037401940f1923a314c07a809681df1694511400586fa0f5c04180810cea0df400380050df20e8c0bb816b061a41240fa8cd7147a058432740058cea072422380150b8a0012044c00911d5005e00b808881c30e841d18db9181d02262c680b30112) (ReplayFast.packedGroup 6 0x5041d589a4801b0034013846d0e7637c4468849f0a4a0f9c6a983fb07fa019400980831986041c17d8c18801b0b9c18d800c801f313c031400d801a009c0048de70d6611b4376873b001e006428880e700523f1c02ac025178d006602a8a0e801f1dbc0318231126d003633b80270012379c359846d0dda1cec6f88069001a0fec1fe80650026003c04181af020e0bec1298c3f09c63f1a006c067001a01bc03582f70bba006489f80b7176e1e9c5e3406f844618b2006c06f00d60094006807900ea304a006ca9314fa0be400c8387001a004461f4079883a1044601807585f20064111820480df0bec2ee8c1315261074601406b97fe1e3420e8411195101a6376873b00660442033c06700d235746a58407163901a60348d3908222be2034c403083a2c12033c3fb07fa01940098083035e041c17d8c0d184a105460f406587f60ff400a806a80c711942714051824e0142004c009004f11b447240098e76009c0328de70d6a032c17886ed0c161acc4fe873109c600241e2898905d636b2013c0cb004e379c35a8062804f019c5ad806500be032c6f386b10d6611b4167806900de3b1445e85bb0292009c4ff406f80d2019c5ad80651bce032c359846d0e7601bc39884e30b1a3ebc1f380211fb63552037c8bd00b627aa034c0cb1bce1acc51385110d6a0bc4876406790aa032c6f3805f0d6a0bc418d887e80cb019402f86ed00ce18a418d885480cf1304236873b01ad019602f8de70d6a032c178873b1312019c43b8065124a128c0f487bb0989019639d80651311019e6f386b501960bc4260851121d901965ad81411325018e178887e80bf37c4448405d807201ca02dc60f01b101560a088bc80a304840a1808c809f42247bc80c0809b000446f403f82f22a8c8388910803700144484001800a224400d883f000200ec81983810dce1b4c01f88b1115a22ac307850a807f00ec376851d070240cc01f887f059e01345d088c1019a2332026c03b07021b9c369903301a2234201fc00700990006000803b807e00140018cdc80030004224838107aa00ec32c90330dce1b4c02a869705661ca201dc6e70da60e0481980d6800300ec000886720660e0437386d310be21744318dd50f821fa43e940018892006c0268ea9000200fc0278449079601446268eb480a3001c0c28b7914d5000600d8449009a3aa4003804f0702039c8768000809b215418f831b10fe000c454401b8036012e00288a911220c7c18c804990fe00be00388548037006c2b480050d523a2c28881a1050a35840c380871e66028c0ae8159121600bc00184f7008e1ca2017c18703f9006e03f80850ad20014026804b0dce1aa435a86d30036024c70b8d77005e012411c8fac805f013402586a9010a15a470b807f047200bc002804d0dce1b4c02586a9010a1ad400d903300be1c7c39490350fc62f72017c005009a1b9c369804b0d52021435a801b012635dc2b48e17070201fc02e8fad0072097c679401b809a1b9c369804b0d520014819807f010a014402d8ee71222084c495802f1f5e006a02dc6e70da640cc01488210672016a02fc0051dce24444204051809a1afc2b486fb009a1b9c042804b0d52020c35f856900a216cc66080070da640cc1c0805d00b60fec131882280b71aa4002805a80bb01fc04281f907be0b22028c04d00961aa43768005070215a42d6848500a2001c01e805c80a3020c03f808505863684165404d809a00fe01f89da809b01fc2888d61090a16142a086c1019e2f8c0268c5d00a21ca47488821208901460d0856909b6133c822815703263a22026c1a11d161444028804904ca1ca426d9044809715a400286bf20661bb41c0811f0dce013437d8d610342000c3f1804b007b3a4401e404b8006012c394405d9fba00be072802f1a36104c573405b87063f74062405980ba09a2029c0751c4d01461d283a3050a0b1a026c6d30db21502025c2fd07aa116c822403f800e00fa023c4db207101160f981c30125010e2a3858c808315a481d403f800a018a01ec15d02b202e484a403b800a0142019c5e9149d006e03c801b15ce105c570402f884a102c571402b91821484466402987fa0fec03f90fc8017002c1fd402591ca0f9c46840179e1e022c20684191a6900263778a0a800b022436b86bf000a00245c58de70a7200ac01282d5002e00ba012c0090056157412a8024802f005c6fb802901b60a240e7890e805f0b540298df7039e00ba015c6d700121b9c3058de70a7214740198df70196231401580aa806700f4004803300761afc07b803f123a04ec745403f8dae1b9c3058de70a7214741e68f81021d00ee00486d7009500ce36b8de7000a14e45c58025002f0b5400b402b8f821fa472040298dae379c29c805b0dcd005e0148e148013001400b803b005637dc0e781d705aa1b5c35f8bb304b600246298623008603545a24009802e00ac01d8bb300121afc0e781d705aa1522015c03d002e00ec36b80331bce1b9c311860b0a3a19640028dcb092603dc01f802b10ee22f444a8e5f115e1d547c1891f20f2234a015c02b10fd00fe1be837b07ca19ac0f8836b103e03a43218039037900ae249818900560f3439587d91fc2226445b875516e238ea015c89306aa00aa019c03b002e0924002804100661d7401f861f008a1f141928046808b)) (q (ReplayFast.packedGroup 6 0x23a440c8b71116d00461d280550062004401d8003004e08b471e40118072000c020400f804e003c01d400b8076127c004851d079a1cac3ec8060800700ec00180110016004c00484d7176a116c70b40138076000c004800b09ae004470b8e0d04ca030a001c03b0012002c26b825500050036014803a8007009c006800300762194007c629057a11e2001c03b001a34fc01d867700160f1400880090006004c007851d10c6217c430809f00f20f9c24f805908510036002803b001a005c314801c802f00ec69f88e900760024009800b078a000c43f84d7099e1474181800f00ae1ea446888e50092237a006c03b0012004400584cf0026003c0068db9005a2b1400b8021107e00643728036803300ec005802d0022004c5518d3f001e1b9c48886b5073a3c6c1a580231132018c0868c58802f00ec69f86291c99003601d80090022003c0058d3f1f5e136c0098579004220fc0128bc516fe04fc641400b807600640058c4f0022004c006400b807600640138629003e00ac02e80090022000c009800f0a3a005c00583fd0ad636e404d80210035007e01d8009001e006402e8003002207641fd84d10dca004c00f816f002e008c0db806b00b5007e013809b003d006e04f806311be1bbc6fd40178086005a00cc01b074a3d4c01d8027057a1b9c3598013001e00640158cbd005d00660138019003f00440018034803700ec01380191a7e314c0088013001e36e4542816f07fa007c1ce8f1b057a008c00b800f02de3c6c01183a90036018c5d1401f807600440098aa3004e34fc629800d1221006601d8d3f18a6004400982af013600fc1eb401180aa004200bc063002d004601d856d0022006437386b309ca0374253801f032e0e8c1d2817f0f9e056200fc03b002600640078c53182e00cc046856d0dce129c00886b309ca03741d287cf02b201a402183a3075e364c5d6806300da007a019c03b0ada004400c86e70d661394009800f0e0a014c017c04300c600846a18d69083e2c4a00cc0271b9a00ec00280110ada004c0078019005e00ac02983a3006601c42408a5100d201d2019c03b002600440158053074600f40378022803300ec00486e500ba0044009800f0086018c00c86bb00be005a00fc0211e1d006601d80130012003c03180430ada001402786e51d4e082402e8011026e0e34272805500422c4c60d8d43080e007c6aa8351006601941fe8c8f1ad633142348143029a09f462c8b8d02d20062008c03b0ada385c01d805118a62eb4013801100e6087c1d04073851e3b9a008c03b0012009c0288c53175a143c0078faf0ada013c26d80031f5a00447d5801b004a2b32008c15d002229ba028c03b001215b437284cf04aa0142037c17f036e0232031cfd911bd01663d487ab04e5014e0178063001e050c0ce802300ea07040408df28093127c1f38613085101161e4852b1971007632b8e04800f01240038076802b090402286550d021ecc32e829500b2123a003c06f00e6021a000c03b002a001c43f80130002182c029801d013e23141e68162802b005400080070026039c1168e8a80a7009c029807b000e43b2029c0cb004e0056029803b000e41147458015006101ee009803a80f3186443240778aaa235a03ac55911ad01ce2c488d680df162c46b406b8256235a034c12711ad019e2b188d680c7157c46b4049896a235a00ec01d0011006600c8e74808b0b94091403d9aa2235a017c4af11ad00ae39188d6804733b446b401580121be400981a1009200f429c801517ba00ac00c802f01ce008a015c0150a6e16cc37c804500fe020c01540458a6e16641fe805d009900562cc8045002a0132022c005066d005629b8539008a018c00a84a080c7006403188550562001c011d0ed0045005600a8063800a006442a86270fe62244477810905f20e1c2a74045808a01743f9404591de001400c88550c4e224408482f9044e35dc2a78e8b070601141c3405d8c4e009a01bc03700b9017e01b823c80b700dc2eb4055806e0dc2029c0371f71014601b8ee300e5012601b8fb903420042023c019009100e60038026806f1afc01d402b8e3a176c2df8582805334fc013c85500330064001801b063e22a200cc87f0636006a009c5390011004622d905d02ba02e4023400f8dd200ea006c3a120e60e92004c00310fe004c008800d05ce379c359846d0dda1cec004876f09c61da461e800f036216340ec83fb002d002600680130e7600ac006801300220b9c00480190a22039c01c4019801a004c00c801105ce00246f386b308da1cec6f88027006e00a401cc63b177900de3f181a48053039c2b180510aa9009e0d8858d0c76351a00ccdf100260034428831b1119004e0098df106362242009c0130dd9004600680111be2223417386ed0c5200e4082805280231bb418d8011002718a442a4011859e009c2dd83c5001a0024376860b1bce1b1435a86b30e7617343f6878105da0e4c1b186f31242270c254851100ed003600888df0e7611b40068faf004e127c46883e70a4a354a008c0130a221cec236800d1f5e017c17380091be2015401b908901c600440128c1305f20bec68e8387196d004e288800d05ce379c359873b00723f1c2b2850d02be038c10d8011210900360138de70d661cec6f8800d134e004c4d4876f02822692009c05b1342) (ReplayFast.packedGroup 3 0x25803b0006009c000800700120264005883b0076000c01380090002026400588c10076000c0138009000202640058005008e14741e6888d059e279a005c03b001a000c00480070a3a00e4876800f0015003600188c48017009c000800d143a1864005400f879a275a003c0110342237c01d80110026068400180090a7a001c3778e3d0c16003c02a8189008e147424f85a70fb21f743ef87bd0e1a3b7400b89eb002a259200bc045116d001e0ce8006801f003c474400780ce01a4003837704860d32009c0130c16000c00881a1001e2314474800b11bd004e01d80110312003c02380090a3a013444c86f106aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30728 : (runProg 6 (evenMask 217) (s30728,get4 s30728 0) p30728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h82 h94 h100 h104 h114 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30728 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u67 67),Z5772,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u36 Z1819 36),Z7262,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2661⟩,⟨⟨(R u71 Z330 71),(R (R Z4800 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z6743 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z7468,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4949,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1379,Z6866,Z1379,Z1379⟩,⟨Z2225,Z7722,Z2225,Z2225⟩,Z3320⟩,⟨⟨(R u71 Z746 71),Z5375,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,Z7018,Z1600,Z1600⟩,Z2429,Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z999 82),(R (R Z5851 u63 63) u127 127),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u36 Z1835 36),Z7287,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u36 Z2683 36)⟩,⟨⟨(R u71 Z362 71),(R (R Z4831 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,Z6764,Z1205,Z1205⟩,⟨Z2054,Z7598,Z2054,Z2054⟩,(R u57 Z2943 57)⟩,⟨⟨Z629,(R (R Z5055 u63 63) u127 127),Z629,Z629⟩,⟨(R u28 Z1401 28),Z6882,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2244 36),(R Z7782 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3376⟩,⟨⟨Z800,(R (R Z5463 u63 63) u127 127),Z800,Z800⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7069,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2472,Z3627⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z4752 u12 12) u76 76),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u117 Z1058 117),Z6271,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),Z7367,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4865 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,Z6810,Z1228,Z1228⟩,⟨Z2136,Z7622,Z2136,Z2136⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z677 u46 46),Z5206,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1469,Z6900,Z1469,Z1469⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7808 u104 104),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3441⟩,⟨⟨(R u65 Z849 65),(R (R Z5580 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z7151,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2547 121),Z3712⟩⟩,⟨⟨⟨Z293,(R (R Z4777 u12 12) u76 76),Z293,Z293⟩,⟨(R u82 Z1114 82),Z6714,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1973 u104 104),Z7414,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2848 u53 53)⟩,⟨⟨Z486,(R (R Z4895 u12 12) u76 76),Z486,Z486⟩,⟨(R u121 Z1277 121),Z6848,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,Z7677,Z2185,Z2185⟩,Z3071⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1518 62),Z6965,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2382 126),Z7837,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3505⟩,⟨⟨(R (R u82 Z915 82) u114 114),Z5650,(R (R u82 Z915 82) u114 114),(R (R u82 Z915 82) u114 114)⟩,⟨Z1765,Z7193,Z1765,Z1765⟩,Z2640,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3858,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z970,Z5794,Z970,Z970⟩,⟨(R u36 Z1823 36),Z7268,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2665⟩,⟨⟨Z334,(R (R Z4806 u12 12) u76 76),Z334,Z334⟩,⟨(R u71 Z1167 71),Z6751,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z7476,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2908⟩,⟨⟨Z599,Z4972,Z599,Z599⟩,⟨Z1386,Z6870,Z1386,Z1386⟩,⟨Z2232,Z7727,Z2232,Z2232⟩,Z3326⟩,⟨⟨Z758,(R (R Z5389 u63 63) u127 127),Z758,Z758⟩,⟨(R Z1604 u127 127),Z7025,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2438,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4734 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R (R Z5872 u63 63) u127 127),Z1006,Z1006⟩,⟨(R u36 Z1839 36),Z7298,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2710⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,Z6775,Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z7605,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨Z641,(R (R Z5114 u63 63) u127 127),Z641,Z641⟩,⟨(R u28 Z1409 28),Z6886,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u36 Z2250 36),(R Z7787 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3385⟩,⟨⟨(R Z807 u76 76),(R (R Z5493 u63 63) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),Z7076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2481,Z3653⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),(R (R Z4758 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨Z1076,Z6427,Z1076,Z1076⟩,⟨Z1924,Z7377,Z1924,Z1924⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z436,(R (R Z4869 u12 12) u76 76),Z436,Z436⟩,⟨Z1232,Z6814,Z1232,Z1232⟩,⟨(R (R Z2161 u46 46) u58 58),Z7627,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨Z683,Z5224,Z683,Z683⟩,⟨(R (R Z1495 u94 94) u125 125),Z6919,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2310,Z7813,Z2310,Z2310⟩,Z3447⟩,⟨⟨(R u65 Z856 65),Z5606,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1723 36),(R Z7158 u104 104),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R (R u50 Z2581 50) u54 54) u58 58),Z3718⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1126 u94 94),Z6720,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z7437,Z1977,Z1977⟩,(R u117 Z2852 117)⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1291 28),Z6852,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z7703,Z2189,Z2189⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u7 Z716 7),Z5310,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z6977 u104 104),Z1554,Z1554⟩,⟨(R u126 Z2390 126),(R Z7846 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3522⟩,⟨⟨Z926,Z5715,Z926,Z926⟩,⟨Z1777,Z7221,Z1777,Z1777⟩,Z2645,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),(R (R Z5810 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1827 36),(R Z7273 u104 104),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2671⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z6756,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2033,(R Z7481 u104 104),Z2033,Z2033⟩,(R Z2926 u128 128)⟩,⟨⟨Z615,Z4986,Z615,Z615⟩,⟨(R Z1390 u92 92),(R Z6874 u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2236,Z7770,Z2236,Z2236⟩,Z3351⟩,⟨⟨(R Z780 u12 12),(R (R Z5411 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1612 28),Z7031,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2450 u127 127),Z3606⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4741 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1015,Z6030,Z1015,Z1015⟩,⟨(R (R Z1894 u5 5) u53 53),(R Z7302 u104 104),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R Z2717 u100 100)⟩,⟨⟨(R u1 Z392 1),(R (R Z4854 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1220,Z6782,Z1220,Z1220⟩,⟨(R u121 Z2117 121),Z7610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z649 u69 69),Z5145,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z6892,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u36 Z2259 36),(R Z7798 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3412⟩,⟨⟨Z811,Z5510,Z811,Z811⟩,⟨(R u65 Z1689 65),Z7120,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2501 u104 104) u128 128),Z3663⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4765 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1090,Z6579,Z1090,Z1090⟩,⟨Z1937,Z7385,Z1937,Z1937⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),Z6827,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z7661,Z2166,Z2166⟩,(R u57 Z3034 57)⟩,⟨⟨Z693,(R (R Z5234 u63 63) u127 127),Z693,Z693⟩,⟨(R Z1499 u125 125),Z6926,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z7820,Z2336,Z2336⟩,Z3470⟩,⟨⟨(R u82 Z901 82),Z5614,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1743,Z7162,Z1743,Z1743⟩,(R (R (R u50 (R Z2586 u18 18) 50) u54 54) u58 58),Z3739⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4789 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z6726 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z7455,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u117 Z2863 117)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4924,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6858 u104 104),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2216,Z7708,Z2216,Z2216⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z723 7),Z5335,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u63 63),Z7005,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2396,Z7851,Z2396,Z2396⟩,Z3534⟩,⟨⟨(R Z943 u3 3),(R (R Z5737 u63 63) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1803,Z7239,Z1803,Z1803⟩,Z2651,Z3822⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u28 Z988 28),(R (R Z5836 u63 63) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1831 36),(R Z7283 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u50 (R u36 Z2678 36) 50)⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,Z6760,Z1195,Z1195⟩,⟨(R u36 Z2041 36),Z7579,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z624 u5 5),Z5014,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u28 Z1395 28),Z6878,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2240,Z7776,Z2240,Z2240⟩,Z3357⟩,⟨⟨Z788,Z5440,Z788,Z788⟩,⟨(R u28 Z1623 28),Z7059,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2454,Z3611⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4746 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1046 u5 5) u53 53),Z6154,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨Z1902,Z7337,Z1902,Z1902⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z4859 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z6788 u104 104),Z1224,Z1224⟩,⟨(R u121 Z2125 121),(R Z7618 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z653,Z5185,Z653,Z653⟩,⟨Z1450,(R Z6896 u104 104),Z1450,Z1450⟩,⟨Z2280,Z7802,Z2280,Z2280⟩,Z3424⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5535,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u65 Z1698 65),Z7146,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2507,Z3689⟩⟩,⟨⟨⟨Z288,(R (R Z4769 u12 12) u76 76),Z288,Z288⟩,⟨(R u82 Z1103 82),Z6666,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1968,(R Z7389 u104 104),Z1968,Z1968⟩,(R u126 Z2813 126)⟩,⟨⟨Z476,(R (R Z4884 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z6834 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,(R Z7673 u104 104),Z2175,Z2175⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z702 u94 94),Z5244,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1510 62),Z6937,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2346 u125 125),Z7827,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498⟩,⟨⟨(R u82 Z911 82),(R (R Z5624 u63 63) u127 127),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7179,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2622,Z3759⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4794 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1145 7),Z6733,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z7461,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2884⟩,⟨⟨Z531,(R (R Z4936 u63 63) u127 127),Z531,Z531⟩,⟨(R u28 Z1347 28),Z6862,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2221,(R Z7718 u104 104),Z2221,Z2221⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z739 71),Z5366,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,Z7012,Z1582,Z1582⟩,Z2406,Z3550⟩,⟨⟨Z950,(R (R Z5752 u63 63) u127 127),Z950,Z950⟩,⟨(R (R Z1814 u67 67) u100 100),Z7258,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2657,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u67 67),Z5781,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u36 Z1820 36),Z7265,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2662⟩,⟨⟨(R u71 Z331 71),(R (R Z4802 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z6746,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z7469 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4950,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1381,Z6867,Z1381,Z1381⟩,⟨Z2226,(R Z7723 u104 104),Z2226,Z2226⟩,Z3321⟩,⟨⟨(R u71 Z748 71),Z5377,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u127 127),(R Z7022 u104 104),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2431,Z3581⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1000 82),(R (R Z5852 u63 63) u127 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u36 Z1836 36),Z7288,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2697⟩,⟨⟨(R u71 Z363 71),(R (R Z4833 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,Z6767,Z1207,Z1207⟩,⟨(R u57 Z2086 57),Z7599,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2944 57)⟩,⟨⟨Z631,Z5078,Z631,Z631⟩,⟨(R u28 Z1403 28),Z6883,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2245,Z7783,Z2245,Z2245⟩,Z3378⟩,⟨⟨Z804,Z5468,Z804,Z804⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7073,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2475 u46 46) u64 64),Z3644⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R Z4753 u12 12) u76 76),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u117 Z1064 117),Z6326,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z7368,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z4866 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1229,Z6811,Z1229,Z1229⟩,⟨Z2145,(R Z7623 u104 104),Z2145,Z2145⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z679,(R (R Z5207 u63 63) u127 127),Z679,Z679⟩,⟨Z1470,Z6909,Z1470,Z1470⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7809 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3443⟩,⟨⟨(R u65 Z851 65),(R (R Z5585 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z7152,Z1706,Z1706⟩,(R u121 Z2548 121),Z3713⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4779 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1115 82),Z6715,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1974 u104 104),Z7417,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨(R Z487 u76 76),(R (R Z4896 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),Z6849,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z7683,Z2186,Z2186⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1519 62),(R Z6966 u104 104),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2384 126),(R Z7843 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩,⟨⟨(R (R u82 Z916 82) u114 114),(R (R Z5651 u63 63) u127 127),(R (R u82 Z916 82) u114 114),(R (R u82 Z916 82) u114 114)⟩,⟨(R u36 Z1768 36),Z7196,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2642,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),(R (R Z5795 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1824 36),Z7270,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2666⟩,⟨⟨(R u7 Z335 7),(R (R Z4808 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z6752,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2024 u104 104),Z7477,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2911⟩,⟨⟨Z602,Z4976,Z602,Z602⟩,⟨Z1387,Z6871,Z1387,Z1387⟩,⟨Z2233,Z7728,Z2233,Z2233⟩,Z3331⟩,⟨⟨Z772,Z5390,Z772,Z772⟩,⟨(R Z1605 u127 127),Z7026,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2440,Z3586⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4735 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1008 82),Z6006,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u36 Z1842 36),Z7299,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R (R Z2713 u100 100) u114 114)⟩,⟨⟨(R Z386 u104 104),(R (R Z4849 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1213,Z6777,Z1213,Z1213⟩,⟨(R u57 Z2100 57),Z7606,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2949 121)⟩,⟨⟨Z644,(R (R Z5126 u63 63) u127 127),Z644,Z644⟩,⟨(R u28 Z1412 28),Z6888,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u36 Z2253 36),(R Z7789 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3386⟩,⟨⟨Z808,(R (R Z5502 u63 63) u127 127),Z808,Z808⟩,⟨(R u1 Z1666 1),Z7099,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2484,Z3654⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4759 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1078,Z6470,Z1078,Z1078⟩,⟨Z1925,Z7379,Z1925,Z1925⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z440,(R (R Z4871 u12 12) u76 76),Z440,Z440⟩,⟨Z1233,Z6816,Z1233,Z1233⟩,⟨(R (R Z2162 u46 46) u58 58),Z7628,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨Z685,Z5225,Z685,Z685⟩,⟨(R (R Z1496 u94 94) u125 125),Z6923,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z7814,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3449⟩,⟨⟨(R u82 Z891 82),(R (R Z5607 u63 63) u127 127),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z7159,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,(R (R (R u50 (R Z2582 u18 18) 50) u54 54) u58 58),Z3722⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4785 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1129,Z6723,Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z7438,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2854 117)⟩,⟨⟨(R Z492 u76 76),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1300 28),Z6854,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2207,Z7705,Z2207,Z2207⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z719 7),(R (R Z5312 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,Z6986,Z1565,Z1565⟩,⟨(R u126 Z2391 126),(R Z7847 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩,⟨⟨(R Z938 u3 3),(R (R Z5716 u63 63) u127 127),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1782,Z7223,Z1782,Z1782⟩,Z2646,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z979 28),(R (R Z5815 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1828 36),Z7274,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u36 Z2672 36)⟩,⟨⟨(R u7 Z339 7),(R (R Z4816 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z6757,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2035 36),Z7483,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R Z620 u5 5),Z4988,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1391 u92 92),(R Z6875 u104 104),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2237,(R Z7771 u104 104),Z2237,Z2237⟩,Z3352⟩,⟨⟨(R Z783 u12 12),(R (R Z5416 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,Z7032,Z1614,Z1614⟩,(R Z2451 u127 127),Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4742 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1021 u92 92),Z6078,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1895 u5 5) u53 53),Z7304,(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,(R (R Z2718 u100 100) u114 114)⟩,⟨⟨(R u1 Z398 1),(R (R Z4856 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,Z6785,Z1221,Z1221⟩,⟨(R u121 Z2119 121),Z7612,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z650 u69 69),(R (R Z5156 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6893,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2269,Z7799,Z2269,Z2269⟩,Z3413⟩,⟨⟨(R u1 Z823 1),Z5511,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z7122,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2504 u104 104) u128 128),Z3670⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4766 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1098 u18 18) u54 54),Z6647,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7386,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R Z464 u12 12),(R (R Z4876 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1248 57),Z6831,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,(R Z7662 u104 104),Z2167,Z2167⟩,(R u121 Z3046 121)⟩,⟨⟨Z696,Z5236,Z696,Z696⟩,⟨(R u62 Z1504 62),(R Z6927 u104 104),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2342 u125 125),(R Z7823 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩,⟨⟨(R u82 Z902 82),Z5615,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1756,(R Z7165 u104 104),Z1756,Z1756⟩,Z2613,Z3754⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4790 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z6727,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z7457,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2864 117)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4932,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1341,Z6859,Z1341,Z1341⟩,⟨Z2217,Z7712,Z2217,Z2217⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z725 7),Z5337,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),Z7007,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2401,Z3545⟩,⟨⟨Z944,Z5745,Z944,Z944⟩,⟨Z1805,Z7241,Z1805,Z1805⟩,Z2652,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5837 u63 63) u127 127),Z989,Z989⟩,⟨(R u36 Z1832 36),(R Z7284 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u50 Z2679 50)⟩,⟨⟨(R u7 Z343 7),(R (R Z4827 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z6761,Z1197,Z1197⟩,⟨(R u36 Z2042 36),Z7582,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z625 u5 5),Z5016,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u28 Z1396 28),Z6879,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2241,(R Z7777 u104 104),Z2241,Z2241⟩,Z3372⟩,⟨⟨Z794,Z5441,Z794,Z794⟩,⟨(R Z1630 u64 64),Z7060,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2459,Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z4748 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1047 u5 5) u53 53),Z6162,(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,⟨(R u117 Z1903 117),Z7347,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z4860 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1225,Z6789,Z1225,Z1225⟩,⟨(R u121 Z2126 121),Z7619,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z654,Z5190,Z654,Z654⟩,⟨Z1455,Z6897,Z1455,Z1455⟩,⟨(R Z2289 u100 100),(R Z7803 u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3425⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5541 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u65 Z1700 65),(R Z7147 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 (R u50 Z2509 50) 57),Z3707⟩⟩,⟨⟨⟨Z289,(R (R Z4771 u12 12) u76 76),Z289,Z289⟩,⟨Z1106,Z6694,Z1106,Z1106⟩,⟨Z1969,(R Z7390 u104 104),Z1969,Z1969⟩,(R u126 Z2818 126)⟩,⟨⟨Z483,(R (R Z4886 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1271 121),Z6835,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z7674,Z2177,Z2177⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z703 u94 94),(R (R Z5246 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1513 62),Z6938,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2347 u125 125),Z7828,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩,⟨⟨(R (R u82 Z912 82) u114 114),(R (R Z5631 u63 63) u127 127),(R (R u82 Z912 82) u114 114),(R (R u82 Z912 82) u114 114)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7182,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2623,Z3760⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4796 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z6740,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z7462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2885⟩,⟨⟨Z535,Z4938,Z535,Z535⟩,⟨(R u28 Z1349 28),Z6863,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,Z7719,Z2222,Z2222⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z740 71),Z5368,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z7014,Z1584,Z1584⟩,Z2423,Z3564⟩,⟨⟨Z952,Z5754,Z952,Z952⟩,⟨(R (R Z1815 u67 67) u100 100),Z7259,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2658,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u67 67),Z5786,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u36 Z1821 36),Z7266,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2663⟩,⟨⟨(R u71 Z332 71),(R (R Z4803 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z6748,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z7474 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4965 u63 63) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1384,Z6868,Z1384,Z1384⟩,⟨Z2228,(R Z7724 u104 104),Z2228,Z2228⟩,Z3322⟩,⟨⟨(R u71 Z749 71),(R (R Z5381 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u127 127),Z7023,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2432,Z3582⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z5866,Z1002,Z1002⟩,⟨(R u36 Z1837 36),Z7289,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2699⟩,⟨⟨(R u71 Z365 71),(R (R Z4835 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1208,Z6773,Z1208,Z1208⟩,⟨(R u57 Z2089 57),Z7601,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z632,(R (R Z5087 u63 63) u127 127),Z632,Z632⟩,⟨(R u28 Z1405 28),Z6884,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 Z2247 36),Z7784,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3382⟩,⟨⟨(R Z805 u76 76),(R (R Z5472 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7074,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R Z2477 u46 46) u64 64),Z3645⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z4754 u12 12) u76 76),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u117 Z1067 117),Z6327,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z7371,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1230,Z6812,Z1230,Z1230⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7624 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3018⟩,⟨⟨Z680,(R (R Z5221 u63 63) u127 127),Z680,Z680⟩,⟨Z1485,Z6911,Z1485,Z1485⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7810 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3445⟩,⟨⟨(R u65 Z853 65),(R (R Z5586 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z7153 u104 104),Z1712,Z1712⟩,(R u121 (R u117 Z2550 117) 121),Z3715⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4781 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1118,Z6716,Z1118,Z1118⟩,⟨Z1975,Z7428,Z1975,Z1975⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),Z6850,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z7699,Z2187,Z2187⟩,Z3105⟩,⟨⟨(R u7 Z713 7),(R (R Z5276 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1520 62),Z6974,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),(R Z7844 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨Z917,(R (R Z5652 u63 63) u127 127),Z917,Z917⟩,⟨(R u36 Z1771 36),Z7199,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2643,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z5800,Z976,Z976⟩,⟨(R u36 Z1825 36),Z7271,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u50 Z2667 50)⟩,⟨⟨(R u7 Z336 7),(R (R Z4810 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z6753,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2031 36),Z7478,(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z2917⟩,⟨⟨Z609,Z4977,Z609,Z609⟩,⟨(R Z1388 u92 92),Z6872,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2234,Z7729,Z2234,Z2234⟩,Z3335⟩,⟨⟨Z774,(R (R Z5402 u63 63) u127 127),Z774,Z774⟩,⟨Z1606,(R Z7028 u104 104),Z1606,Z1606⟩,(R Z2448 u127 127),Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4736 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1009 82),Z6007,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u36 Z1844 36),Z7300,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R (R Z2715 u100 100) u114 114)⟩,⟨⟨Z387,(R (R Z4850 u12 12) u76 76),Z387,Z387⟩,⟨Z1217,Z6778,Z1217,Z1217⟩,⟨(R u121 Z2112 121),(R Z7607 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z646 u69 69),Z5138,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6889,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2254,Z7791,Z2254,Z2254⟩,Z3388⟩,⟨⟨(R Z809 u76 76),(R (R Z5507 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),Z7101,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2487,Z3656⟩⟩,⟨⟨⟨Z247,(R (R Z4761 u12 12) u76 76),Z247,Z247⟩,⟨Z1079,Z6471,Z1079,Z1079⟩,⟨Z1928,(R Z7383 u104 104),Z1928,Z1928⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z459,(R (R Z4873 u12 12) u76 76),Z459,Z459⟩,⟨Z1234,Z6823,Z1234,Z1234⟩,⟨Z2163,Z7637,Z2163,Z2163⟩,(R u57 Z3032 57)⟩,⟨⟨Z689,Z5232,Z689,Z689⟩,⟨(R (R Z1497 u94 94) u125 125),Z6924,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2318 u46 46),(R Z7818 u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3455⟩,⟨⟨(R u82 Z892 82),Z5608,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z7160,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,(R (R u50 (R Z2584 u18 18) 50) u58 58),Z3733⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4786 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z6724,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z7440,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2855 117)⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨(R (R Z1313 u18 18) u58 58),Z6856,(R (R Z1313 u18 18) u58 58),(R (R Z1313 u18 18) u58 58)⟩,⟨Z2210,Z7706,Z2210,Z2210⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z720 7),Z5331,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R Z6987 u104 104),Z1574,Z1574⟩,⟨(R u126 Z2393 126),(R Z7848 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩,⟨⟨(R Z940 u3 3),(R (R Z5724 u63 63) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1791 u3 3),Z7224,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2647,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R (R Z5816 u63 63) u127 127),Z980,Z980⟩,⟨(R u36 Z1829 36),(R Z7278 u104 104),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u36 Z2674 36)⟩,⟨⟨(R u7 Z340 7),(R (R Z4819 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z6758,Z1182,Z1182⟩,⟨(R u36 Z2036 36),Z7484,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R Z2929 u104 104) u128 128)⟩,⟨⟨(R Z621 u5 5),(R (R Z4990 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1392 u92 92),(R Z6876 u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,Z7772,Z2238,Z2238⟩,Z3353⟩,⟨⟨(R Z784 u12 12),(R (R Z5417 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u28 Z1618 28),Z7047,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R Z2452 u127 127),Z3609⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4743 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1023,Z6079,Z1023,Z1023⟩,⟨(R (R Z1897 u5 5) u53 53),Z7305,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R u117 Z2746 117)⟩,⟨⟨(R u1 Z405 1),(R (R Z4857 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1222,Z6786,Z1222,Z1222⟩,⟨(R u121 Z2121 121),(R Z7613 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z651 u69 69),Z5175,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6894,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2271,Z7800,Z2271,Z2271⟩,Z3415⟩,⟨⟨(R u1 Z825 1),(R (R Z5520 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z7139,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2505 u104 104) u128 128),Z3675⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1101 u18 18) u54 54),(R Z6654 u104 104),(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7387,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z472,(R (R Z4881 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 Z1265 121),Z6832,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2169,Z7667,Z2169,Z2169⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z699 u94 94),Z5237,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1507 62),Z6933,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2344 u125 125),(R Z7824 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨(R u82 Z904 82),(R (R Z5616 u63 63) u127 127),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7167,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2619,Z3756⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4791 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z6730,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z7458,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2876 u127 127)⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4934,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u28 Z1343 28),Z6860,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2219,(R Z7713 u104 104),Z2219,Z2219⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z733 71),Z5338,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1580,Z7010,Z1580,Z1580⟩,Z2402,Z3546⟩,⟨⟨Z945,(R (R Z5746 u63 63) u127 127),Z945,Z945⟩,⟨Z1808,Z7242,Z1808,Z1808⟩,Z2655,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z990 28),(R (R Z5846 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1833 36),(R Z7285 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u50 (R u36 Z2680 36) 50)⟩,⟨⟨(R u7 Z344 7),(R (R Z4828 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1200,Z6762,Z1200,Z1200⟩,⟨Z2044,Z7584,Z2044,Z2044⟩,(R u57 Z2940 57)⟩,⟨⟨Z626,Z5022,Z626,Z626⟩,⟨(R u28 Z1398 28),Z6880,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2242,Z7778,Z2242,Z2242⟩,Z3373⟩,⟨⟨Z798,(R (R Z5442 u63 63) u127 127),Z798,Z798⟩,⟨Z1640,Z7061,Z1640,Z1640⟩,Z2461,Z3615⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4749 u12 12) u76 76),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R (R Z1049 u5 5) u53 53),Z6210,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨(R u117 Z1905 117),Z7364,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z4861 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1226,Z6791,Z1226,Z1226⟩,⟨(R u121 Z2128 121),Z7620,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z657,(R (R Z5192 u63 63) u127 127),Z657,Z657⟩,⟨Z1461,Z6898,Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u100 100),Z7804,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3427⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5550 u63 63) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u65 Z1701 65),Z7148,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2521 57),Z3708⟩⟩,⟨⟨⟨Z290,(R (R Z4774 u12 12) u76 76),Z290,Z290⟩,⟨(R u82 Z1108 82),Z6695,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1971 u104 104),Z7392,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2825⟩,⟨⟨Z484,(R (R Z4887 u12 12) u76 76),Z484,Z484⟩,⟨(R u121 Z1274 121),Z6837,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,Z7675,Z2180,Z2180⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z704 u94 94),Z5266,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1515 62),Z6939,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2377 126),Z7829,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3501⟩,⟨⟨(R (R u82 Z913 82) u114 114),Z5645,(R (R u82 Z913 82) u114 114),(R (R u82 Z913 82) u114 114)⟩,⟨(R Z1763 u114 114),Z7185,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2632,Z3761⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4797 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z6741,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z7463 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2888⟩,⟨⟨Z538,Z4945,Z538,Z538⟩,⟨Z1358,(R Z6864 u104 104),Z1358,Z1358⟩,⟨Z2223,Z7720,Z2223,Z2223⟩,Z3317⟩,⟨⟨(R u71 Z742 71),Z5370,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,Z7016,Z1585,Z1585⟩,(R Z2426 u63 63),Z3566⟩,⟨⟨Z958,(R (R Z5760 u63 63) u127 127),Z958,Z958⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z7260 u104 104),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2659,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u67 67),(R (R Z5787 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u36 Z1822 36),(R Z7267 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2664⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4804 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1165 71),Z6749,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z7475,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2905⟩,⟨⟨(R Z545 u67 67),Z4966,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1385,(R Z6869 u104 104),Z1385,Z1385⟩,⟨Z2230,(R Z7725 u104 104),Z2230,Z2230⟩,Z3325⟩,⟨⟨(R u71 Z751 71),Z5385,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u127 127),Z7024,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2434,Z3583⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4733 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z5868 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u36 Z1838 36),Z7294,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2701⟩,⟨⟨(R u71 Z366 71),(R (R Z4836 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1209,(R Z6774 u104 104),Z1209,Z1209⟩,⟨(R u57 Z2091 57),Z7602,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z635,(R (R Z5101 u63 63) u127 127),Z635,Z635⟩,⟨(R u28 Z1407 28),Z6885,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2248,Z7786,Z2248,Z2248⟩,Z3384⟩,⟨⟨(R Z806 u76 76),(R (R Z5480 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,Z7075,Z1659,Z1659⟩,(R (R Z2480 u46 46) u64 64),Z3649⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4755 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R Z1070 u69 69),Z6426,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1919 u69 69),Z7375,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u65 Z431 65),(R (R Z4868 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1231,(R Z6813 u104 104),Z1231,Z1231⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7625 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨Z682,Z5222,Z682,Z682⟩,⟨Z1487,(R Z6912 u104 104),Z1487,Z1487⟩,⟨Z2295,Z7812,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u65 Z854 65),Z5598,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,Z7154,Z1717,Z1717⟩,(R u121 (R u117 Z2551 117) 121),Z3716⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4782 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u82 Z1121 82),Z6718,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1976 u104 104),Z7436,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R Z489 u76 76),(R (R Z4901 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,(R Z6851 u104 104),Z1288,Z1288⟩,⟨Z2188,Z7701,Z2188,Z2188⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u7 Z714 7),Z5305,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z6976,Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R Z7845 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨Z922,Z5712,Z922,Z922⟩,⟨(R u36 Z1773 36),Z7220,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2644,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R (R Z5801 u63 63) u127 127),Z977,Z977⟩,⟨(R u36 Z1826 36),Z7272,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u50 (R u36 Z2669 36) 50)⟩,⟨⟨(R u7 Z337 7),(R (R Z4811 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z6755,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2032,(R Z7480 u104 104),Z2032,Z2032⟩,(R (R Z2925 u104 104) u128 128)⟩,⟨⟨Z611,(R (R Z4978 u63 63) u127 127),Z611,Z611⟩,⟨(R Z1389 u92 92),Z6873,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2235,Z7769,Z2235,Z2235⟩,Z3341⟩,⟨⟨(R Z779 u12 12),Z5410,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1611 28),(R Z7029 u104 104),(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2449,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4738 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1012 82),Z6023,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1871,Z7301,Z1871,Z1871⟩,(R (R Z2716 u100 100) u114 114)⟩,⟨⟨(R u1 Z389 1),(R (R Z4852 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1219,Z6780,Z1219,Z1219⟩,⟨(R u121 Z2115 121),Z7608,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z647 u69 69),Z5141,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1416 28),Z6890,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u36 Z2256 36),Z7792,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3390⟩,⟨⟨(R Z810 u76 76),(R (R Z5508 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1680,Z7112,Z1680,Z1680⟩,Z2493,Z3658⟩⟩,⟨⟨⟨Z267,(R (R Z4763 u12 12) u76 76),Z267,Z267⟩,⟨Z1084,Z6578,Z1084,Z1084⟩,⟨Z1931,Z7384,Z1931,Z1931⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R Z461 u12 12),(R (R Z4874 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R Z6824 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z7654,Z2164,Z2164⟩,(R u57 Z3033 57)⟩,⟨⟨Z691,Z5233,Z691,Z691⟩,⟨(R (R Z1498 u94 94) u125 125),Z6925,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2334,Z7819,Z2334,Z2334⟩,Z3469⟩,⟨⟨(R u82 Z895 82),Z5612,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u50 Z1729 50),Z7161,(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),Z3737⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4788 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z6725,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z7441,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2857⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4923,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u82 Z1322 82),Z6857,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2212,(R Z7707 u104 104),Z2212,Z2212⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z722 7),Z5333,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u63 63),Z7003,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2394 126),Z7849,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨(R Z942 u3 3),Z5736,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1802,Z7232,Z1802,Z1802⟩,Z2649,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3873,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z987 28),(R (R Z5831 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1830 36),Z7279,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u50 Z2677 50)⟩,⟨⟨(R u7 Z341 7),(R (R Z4824 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R Z6759 u104 104),Z1193,Z1193⟩,⟨Z2038,Z7572,Z2038,Z2038⟩,(R (R Z2930 u104 104) u128 128)⟩,⟨⟨(R Z623 u5 5),Z5012,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1393,(R Z6877 u104 104),Z1393,Z1393⟩,⟨Z2239,Z7774,Z2239,Z2239⟩,Z3355⟩,⟨⟨Z787,Z5438,Z787,Z787⟩,⟨Z1620,Z7055,Z1620,Z1620⟩,(R Z2453 u127 127),Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4744 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z6146,Z1025,Z1025⟩,⟨(R u117 Z1900 117),Z7326,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,Z6787,Z1223,Z1223⟩,⟨(R u121 Z2123 121),Z7614,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z652,(R (R Z5177 u63 63) u127 127),Z652,Z652⟩,⟨Z1447,Z6895,Z1447,Z1447⟩,⟨Z2274,Z7801,Z2274,Z2274⟩,Z3422⟩,⟨⟨(R u1 Z827 1),Z5532,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z7145,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2506 u104 104) u128 128),Z3677⟩⟩,⟨⟨⟨Z287,(R (R Z4768 u12 12) u76 76),Z287,Z287⟩,⟨(R (R Z1102 u18 18) u54 54),Z6662,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨Z1960,(R Z7388 u104 104),Z1960,Z1960⟩,(R u126 Z2812 126)⟩,⟨⟨Z473,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),Z473,Z473⟩,⟨(R u121 Z1268 121),Z6833,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,(R Z7668 u104 104),Z2173,Z2173⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z701 u94 94),Z5242,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1509 62),Z6934,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2345 u125 125),(R Z7825 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3473⟩,⟨⟨(R u82 Z907 82),Z5620,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1760 u100 100),Z7168,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2620,Z3757⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4792 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z6732,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z7459,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2878⟩,⟨⟨(R Z519 u3 3),Z4935,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1346 28),Z6861,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z7714,Z2220,Z2220⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z736 71),(R (R Z5339 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,(R Z7011 u104 104),Z1581,Z1581⟩,Z2403,Z3547⟩,⟨⟨Z947,Z5750,Z947,Z947⟩,⟨(R (R Z1813 u67 67) u100 100),Z7244,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2656,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z997 82),Z5850,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u36 Z1834 36),(R Z7286 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u50 (R u36 Z2682 36) 50)⟩,⟨⟨(R u71 Z361 71),(R (R Z4829 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1203,Z6763,Z1203,Z1203⟩,⟨(R u36 Z2047 36),Z7586,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z2942 57)⟩,⟨⟨Z628,(R (R Z5041 u63 63) u127 127),Z628,Z628⟩,⟨(R u28 Z1399 28),Z6881,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2243,Z7780,Z2243,Z2243⟩,Z3375⟩,⟨⟨Z799,Z5454,Z799,Z799⟩,⟨(R (R Z1653 u92 92) u94 94),Z7062,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2463,Z3620⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),Z179,Z179⟩,⟨(R u117 Z1053 117),Z6270,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1908,Z7366,Z1908,Z1908⟩,(R u117 Z2757 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z4863 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1227,Z6807,Z1227,Z1227⟩,⟨Z2131,Z7621,Z2131,Z2131⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z663,Z5194,Z663,Z663⟩,⟨Z1464,Z6899,Z1464,Z1464⟩,⟨(R Z2291 u76 76),Z7806,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3428⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5565 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u65 Z1703 65),Z7149,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3710⟩⟩,⟨⟨⟨Z291,(R (R Z4775 u12 12) u76 76),Z291,Z291⟩,⟨(R u82 Z1109 82),Z6713,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1972 u104 104),Z7393,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2831⟩,⟨⟨Z485,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),Z485,Z485⟩,⟨(R u121 Z1276 121),Z6838,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z7676,Z2183,Z2183⟩,(R Z3069 u127 127)⟩,⟨⟨Z705,Z5268,Z705,Z705⟩,⟨(R u62 Z1516 62),Z6940,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2380 126),(R Z7835 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3503⟩,⟨⟨(R (R u82 Z914 82) u114 114),(R (R Z5646 u63 63) u127 127),(R (R u82 Z914 82) u114 114),(R (R u82 Z914 82) u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7191,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2637,Z3762⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z6742,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z7466,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2897⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4947,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1378,Z6865,Z1378,Z1378⟩,⟨Z2224,Z7721,Z2224,Z2224⟩,Z3318⟩,⟨⟨(R u71 Z745 71),(R (R Z5372 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,(R Z7017 u104 104),Z1591,Z1591⟩,Z2428,Z3569⟩,⟨⟨(R Z964 u67 67),(R (R Z5767 u63 63) u127 127),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1817 u67 67),Z7261,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2660,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30728 ok30728)
