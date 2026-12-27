import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33939 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 6125012661583527231496) (lf 90117)) (node (lf 88521223381137) (lf 83571340247064) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933703852103) (lf 918833286741590068) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273482311) (lf 1035945569153761366) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 92919001391241) (lf 94567328940076) (lf 972858889278242836) (lf 92919001391241)) (node (lf 8486322024707362447494) (lf 1035913683048103964) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 13429734147099646853164) (lf 1130494775330652172) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 1204243) (lf 9329164360) (lf 8191291205416773091360) (lf 1204243)) (node (lf 12282405043) (lf 7822338313941447966760) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 918839882200711232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105719896) (lf 1130525562596212762) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 119307280490633) (lf 8043591147639215128600) (lf 8560289168072744091736) (lf 119307280490633)) (node (lf 69823216705583) (lf 954857687458938924) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224362949183415074970) (lf 123152416637000) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473723) (lf 16443621486) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 810731505138958360) (lf 114358336749576) (lf 1204359)) (node (lf 2617548835) (lf 8264916049926136627228) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485877828) (lf 963869284760207412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143526599) (lf 1080983764853407834) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740957888517) (lf 1035926879670681652) (lf 7674737328758622568468) (lf 24740957888517)) (node (lf 127554691580068) (lf 8043555127638289121320) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125297862) (lf 100064014663734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1130491477332590612) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 117656804900950) (lf 8191246172719034187814) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 8486484150990983086120) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571270) (lf 7896161332227578953792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 1103473179177041956) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 7527109335172172431384) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953567392) (lf 94566456524844) (lf 12953567392) (lf 12953567392)) (node (lf 69825498701911) (lf 8043744298613848326220) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244363) (lf 1103509465208782916) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 810733704162213916) (lf 8560226073697495678984) (lf 2483134469)) (node (lf 55528894308389) (lf 837755297430192156) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300482) (lf 1080962874132480052) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454243913) (lf 1080990361923174502) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 1035927978913873974) (lf 14496235542) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 810740300359565352) (lf 102816082649251) (lf 102816082649251)) (node (lf 1080987069898670284) (lf 102263037689914) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023669) (lf 1130531059751780372) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 6715317487938654404632) (lf 114362497499206) (lf 117110136283269)) (node (lf 450613) (lf 819749695013699628) (lf 450613) (lf 450613)) (node (lf 5973401625) (lf 981890280339488832) (lf 5973401625) (lf 5973401625)) (node (lf 3326223) (lf 1130512369261789222) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 83569595187224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 112158642618444) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440987) (lf 1130534361910591562) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 864783491727163403) (lf 7674566187574735667212) (lf 188423)) (node (lf 30239724199971) (lf 85770363273244) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 864791191127326774) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960547) (lf 1103490769484300296) (lf 7449960547) (lf 7449960547))) (node (node (lf 1695919) (lf 105562176782400) (lf 118757591285786) (lf 1695919)) (node (lf 4228243499) (lf 8043645199630836695080) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 981886980462428218) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 134704133701654) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346069) (lf 756688306993168408) (lf 8560226106682844512324) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 1008900880974020652) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 119311374647448) (lf 1080976068271767624) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162407) (lf 1130534359763107882) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 954846692342661144) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 8855301945472603127860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 8855473099850629562452) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3441003) (lf 7453115184498247565320) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 8560009900915381501960) (lf 155659)) (node (lf 123705863938193) (lf 6346436651858344083484) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 7896161325630509187124) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798918) (lf 117656200757334) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 756688309476966532) (lf 819754091852234763) (lf 8191075026037589147668) (lf 756688309476966532)) (node (lf 57727112241189) (lf 1035913683316555804) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 963870382527004726) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 1103486371706159116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422773267) (lf 1008922873824018516) (lf 91270471270436) (lf 3422773267)) (node (lf 12550856883) (lf 918826690074476584) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 1008911876090298432) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 1130494776672829472) (lf 2007261) (lf 2007261))) (node (node (lf 118757994471572) (lf 810731502924365848) (lf 118757994471572) (lf 118757994471572)) (node (lf 106115691405495) (lf 963864885371519020) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853197) (lf 7114358856) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 1130514569895690302) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 83571943997464) (lf 7305793433487435923464) (lf 1335435)) (node (lf 11476967587) (lf 6715425576528734748700) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 8855419039062914973748) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 123152416669792) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 98965107228724) (lf 8191291198819703324692) (lf 81000834017446539126980612)) (node (lf 127554691563656) (lf 774711503340535848) (lf 127554691563656) (lf 127554691563656)) (node (lf 62128917192777) (lf 100064014712886) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 16442884116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339626131) (lf 123154362876000) (lf 8560262118987189125158) (lf 99516339626131)) (node (lf 4228309015) (lf 1008898682622050344) (lf 4228309015) (lf 4228309015)) (node (lf 1108007568621101254) (lf 8855392024062220468288) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3178761) (lf 1103490771363348516) (lf 3178761) (lf 3178761))) (node (node (lf 837755303000948874) (lf 7822284261949826400280) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 94566456573996) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 981896875664425036) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260753) (lf 1130514570432561222) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9463472261) (lf 85771235688476) (lf 8560289124092278980616) (lf 9463472261)) (node (lf 99517413499043) (lf 837755299711893532) (lf 99517413499043) (lf 99517413499043)) (node (lf 981896882577490058) (lf 7527109351664846848054) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454227529) (lf 1103463281693196296) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385035) (lf 100064618856502) (lf 936856480001851414) (lf 385035)) (node (lf 837764100167843978) (lf 7896026211044618059816) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080987069898670224) (lf 8265060181606887161914) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007219) (lf 134700912082966) (lf 2007219) (lf 2007219))) (node (node (lf 7822230218758660702340) (lf 702645111867277336) (lf 118760812511306) (lf 7822230218758660702340)) (node (lf 450585) (lf 8486322023603420708908) (lf 450585) (lf 450585)) (node (lf 5973385241) (lf 105560230625344) (lf 5973385241) (lf 5973385241)) (node (lf 3277079) (lf 1130522264866586662) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682651) (lf 83571340017688) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 837768493448773684) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 963886875604074580) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277151) (lf 1130525566220091472) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 963862688294420520) (lf 104463000387596) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 954848890023739420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301325) (lf 963870381587365942) (lf 121510062301325) (lf 121510062301325)) (node (lf 58830516477995) (lf 1103503963624030216) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 105562176831552) (lf 104464342564896) (lf 2214731789)) (node (lf 7449600047) (lf 8855301938875533361192) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 1008908578226700346) (lf 48933972369429) (lf 48933972369429)) (node (lf 974951) (lf 138003608223766) (lf 974951) (lf 974951))) (node (node (lf 1677910025) (lf 6715389545532692463640) (lf 8781623064364780814404) (lf 1677910025)) (node (lf 105015911276699) (lf 1080958476085690412) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 116554944118856) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 16443293766) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 8855401009271242670104) (lf 4228112407) (lf 4228112407)) (node (lf 127007486173379) (lf 963869282075738164) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859683) (lf 8486484176279750525014) (lf 1859683) (lf 1859683)) (node (lf 3309935) (lf 5903624711100845686792) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 7453232278088559411208) (lf 548899)) (node (lf 123708011454617) (lf 7822176177757792567324) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 8855392017465150701620) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777123) (lf 1008926171754922074) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 352267) (lf 918833289090400308) (lf 118757188632596) (lf 352267)) (node (lf 2751766537) (lf 85770363551772) (lf 2751766537) (lf 2751766537)) (node (lf 14966989007) (lf 981884781036519478) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 1130517865075179532) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 116557293109332) (lf 111061815083046) (lf 14161191059)) (node (lf 12550824083) (lf 954855486690852904) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1080969471201968192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640382) (lf 1103486373048336416) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 819738699897421848) (lf 1269787) (lf 1269787)) (node (lf 105565935583414) (lf 8486484153190006341676) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101304989) (lf 1080990361923141704) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 1130534361105285182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 1008889888475185176) (lf 8560172030501967134728) (lf 1597603)) (node (lf 12013854883) (lf 810733701947621404) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1008905281033994292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 1080987063388291168) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112710479126669) (lf 100064618414134) (lf 10737680406) (lf 112710479126669)) (node (lf 58827831894059) (lf 7527082322370501181480) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901350691461298454544) (lf 864793389747929146) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124957392) (lf 1103490770289606676) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 99516339658901) (lf 9329000548) (lf 7969876238833885413418) (lf 99516339658901)) (node (lf 135802505322663) (lf 92367433269288) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 963875880085143616) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 1103509463061299236) (lf 3178765) (lf 3178765))) (node (node (lf 981886983751221386) (lf 8486367048604578218008) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 7527091336166825705524) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 1008918475173527628) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473749) (lf 1103503967784779846) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 85770967482396) (lf 7674512144379207122956) (lf 10000375941)) (node (lf 99517413499013) (lf 864776897476165660) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 864791188845625398) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161833) (lf 1130488177992351752) (lf 7584161833) (lf 7584161833))) (node (node (lf 1187979) (lf 981886982408585274) (lf 936859778536783894) (lf 1187979)) (node (lf 3020251173) (lf 8855256902879259574312) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 8265096210403906191418) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 137999849668630) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 6641584554839210524696) (lf 127557845188696) (lf 84023517438318590189256710)) (node (lf 434217) (lf 864785691287486508) (lf 434217) (lf 434217)) (node (lf 5973286937) (lf 1035933475868033088) (lf 5973286937) (lf 5973286937)) (node (lf 3195163) (lf 16845717546) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 918817893981454360) (lf 121506840682637) (lf 121506840682637)) (node (lf 116561924366530) (lf 7527136372163099492404) (lf 116561924366530) (lf 116561924366530)) (node (lf 123710025212113) (lf 981901275455766612) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440993) (lf 1130525566756962392) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926016521) (lf 92366090600455) (lf 130851279847436) (lf 40134926016521)) (node (lf 100617059377319) (lf 963856088875843612) (lf 100617059377319) (lf 100617059377319)) (node (lf 990906280989769868) (lf 100062672257078) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 876621) (lf 1130484879725854732) (lf 876621) (lf 876621))) (node (node (lf 5436088337) (lf 117656804573256) (lf 130852622024736) (lf 5436088337)) (node (lf 12819226791) (lf 963862685005971496) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 1080966172667314234) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 1130493676758532122) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 774702705502683160) (lf 8191327255104513048646) (lf 2214797333)) (node (lf 1126004372998078618) (lf 918828888695078956) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558295504352788506) (lf 1008923970718318664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 16443375696) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293663) (lf 981868288764755992) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035941177349128326) (lf 1035926877187407924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007363) (lf 1008923970986836054) (lf 15504007363) (lf 15504007363)) (node (lf 3424627) (lf 7674512142180183867400) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 702645114081869848) (lf 93467615510536) (lf 1204357)) (node (lf 1008911880453062808) (lf 6641602571436743295004) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 57730333810761) (lf 963869283015376948) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777095) (lf 119855223963738) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 981883683873701940) (lf 7453367392674450538516) (lf 1400971)) (node (lf 128104447402149) (lf 774711499716657192) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714443) (lf 1008906379203444790) (lf 16040714443) (lf 16040714443)) (node (lf 131957436235982) (lf 1130534357749841932) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 7969876236634862157862) (lf 1220629)) (node (lf 1387137825643986964) (lf 8265105207707556298792) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 8043699256020504772672) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 1103500666699710496) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 819738701776470040) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1008900881645305900) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 131949851967560) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293511) (lf 1130517868833275972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 756690508365234204) (lf 8560181037701221892104) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 7896026204447548293148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 98964503035956) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 126452293746788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 981884783385329718) (lf 12751192086) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 8264952085320225423400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353741) (lf 981886979388538938) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 1130522263658627092) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 131950455947370) (lf 108864805060676) (lf 117110136316053)) (node (lf 135252212596902) (lf 7527082324569524437036) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510288983) (lf 963875881829974080) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 16845684774) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 918817891968155672) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8264961099116549947444) (lf 15235342531) (lf 15235342531)) (node (lf 123160269373646) (lf 112158642569292) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424599) (lf 1130534361642156102) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 85770967695388) (lf 909804095509020684) (lf 13221666949)) (node (lf 810740302977712260) (lf 1008892084880998428) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436448781) (lf 8043645207327418089526) (lf 5436448781) (lf 5436448781)) (node (lf 131957033582760) (lf 1130496974085505032) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1433739) (lf 954868683179196480) (lf 1044953867785797654) (lf 1433739)) (node (lf 95119165653132) (lf 864783492264230952) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916739) (lf 963872581550260282) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 138001460477974) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 7527028270378879615000) (lf 7969885260326791331908) (lf 1253401)) (node (lf 335897) (lf 918828887084433452) (lf 335897) (lf 335897)) (node (lf 123709622493337) (lf 963882476215304264) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490077) (lf 1130514568553513002) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 8265096191712208519192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 1035944469373681748) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391845) (lf 1130534363252768862) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869319544422404) (lf 819749699241558060) (lf 8560262104693537964044) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 981870487788011548) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 918834386253217846) (lf 5436465227) (lf 5436465227)) (node (lf 925741) (lf 1103469879031496716) (lf 925741) (lf 925741))) (node (node (lf 10805715081) (lf 9060515912) (lf 8191237162221244547104) (lf 10805715081)) (node (lf 1466419) (lf 1035920280117641256) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1035930177333149754) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1130507970409906202) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959257) (lf 810731500642664472) (lf 8191327257303536304202) (lf 5972959257)) (node (lf 35738356244535) (lf 8265096202707324796972) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 1008926169741606984) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277113) (lf 16443490398) (lf 3277113) (lf 3277113))) (node (node (lf 53330676293657) (lf 1008889887871205400) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 7822338320538517733428) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 1035945568885309526) (lf 7047258181) (lf 7047258181)) (node (lf 3408249) (lf 9126985736) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 6272586614173472079880) (lf 155653)) (node (lf 106113677893785) (lf 1035911485635477528) (lf 106113677893785) (lf 106113677893785)) (node (lf 57729796874311) (lf 918833287144243252) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616135) (lf 8855473100950141190230) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6198790635083801870468) (lf 94567060553772) (lf 999880487445118996) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 85769021325340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 954863183272247350) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 1130496974353940492) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1008918476045942860) (lf 8781587015776552484896) (lf 1543675923)) (node (lf 12550840499) (lf 7896125290236420390952) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 954868679756546112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 1130534358689366042) (lf 2056411) (lf 2056411))) (node (node (lf 119307817394313) (lf 8264952076524132401176) (lf 8781695132953935151192) (lf 119307817394313)) (node (lf 96111964126363120197550110) (lf 8043744281021662281772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 1080987063388209224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506491) (lf 16846274670) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 819738704125280280) (lf 118756383326216) (lf 1335431)) (node (lf 2885984291) (lf 774704904525938716) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485877768) (lf 8265123228703135580212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407143526567) (lf 119855224012890) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 98965107064884) (lf 8191246162823429537812) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 8264916056523206393896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 1035927976967716918) (lf 1712209) (lf 1712209)) (node (lf 7584211049) (lf 1103473178103300116) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321931657363) (lf 119855827943514) (lf 7969930279830390702118) (lf 86321931657363)) (node (lf 134152566636692) (lf 981877084857778216) (lf 134152566636692) (lf 134152566636692)) (node (lf 999917878962176198) (lf 8265096213702441074752) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3318163) (lf 16443015204) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 837753100688637976) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953567392) (lf 1035922479409578028) (lf 12953567392) (lf 12953567392)) (node (lf 69825364451415) (lf 8265105227498765598796) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 1130531062973005892) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 819740903148535836) (lf 8191327221019652587528) (lf 4630618117)) (node (lf 55528894341157) (lf 7527109337371195686940) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 98964503085108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047274569) (lf 126452293779558) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046286980976582794) (lf 100064618692662) (lf 15972810774) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 7084369471799921393704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322190992) (lf 7822338323837052616762) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056437) (lf 1103512760522489876) (lf 2056437) (lf 2056437))) (node (node (lf 6641530511650192507012) (lf 7084252369413516525592) (lf 118760544075846) (lf 6641530511650192507012)) (node (lf 4362526761) (lf 7527091331768779194412) (lf 4362526761) (lf 4362526761)) (node (lf 53332287332425) (lf 1008911876358930496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 1130514568285077542) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305586188) (lf 1035911484024619032) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 819754096684089396) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 1080976069211586636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473755) (lf 1103500669920936016) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 92368037019688) (lf 8191075021639542636556) (lf 319495)) (node (lf 56628540203047) (lf 918820092602056732) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 8855301946572114755638) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960523) (lf 1103496267042521096) (lf 7449960523) (lf 7449960523))) (node (node (lf 927837190414745734) (lf 105559827677195) (lf 7969876230037792391194) (lf 927837190414745734)) (node (lf 7449468971) (lf 8265006128515753967656) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8855419042361449857082) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 138002668584982) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 756688307395821592) (lf 8781587035567761784900) (lf 18143619768329)) (node (lf 1414164371814563866) (lf 94564711465004) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123159866687640) (lf 112158642372680) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211559) (lf 16845881406) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 8043744270026546003992) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 864790092957876276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714698912) (lf 1080980466318524500) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457387) (lf 7674476113383164837896) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 90169080578056) (lf 548875)) (node (lf 123708011454621) (lf 6641584557038233780252) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259986953) (lf 8265096207105371308084) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 1080981566769725526) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 756688309946753156) (lf 864790093561856052) (lf 104463537258516) (lf 756688309946753156)) (node (lf 2751782921) (lf 8855473069064303984668) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 8486466144289054965814) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 1130507969470382092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570256915) (lf 116557293060180) (lf 118758262374436) (lf 5570256915)) (node (lf 12282388643) (lf 8855355982071061905448) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 105559827742784) (lf 48934106488855) (lf 48934106488855)) (node (lf 16779215068) (lf 1130496975696117792) (lf 16779215068) (lf 16779215068))) (node (node (lf 118757524668552) (lf 8855247886883911794712) (lf 118757524668552) (lf 118757524668552)) (node (lf 106115691405487) (lf 963864886713696300) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853149) (lf 131948912345160) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 1130517868430622782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 954846692946640920) (lf 7453367386077380771848) (lf 1597579)) (node (lf 12013838499) (lf 6862999529118679597084) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 981883683269722164) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 1080987063388242016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098442) (lf 837769595309211702) (lf 8191327227616722354196) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 6715425583125804515368) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 864793387868880954) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124957392) (lf 16845537300) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117108525670547) (lf 123154363039840) (lf 108863060230186) (lf 117108525670547)) (node (lf 3691307031) (lf 1035920280117870632) (lf 3691307031) (lf 3691307031)) (node (lf 1108007568553951430) (lf 954868682575216704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 1130514568150859812) (lf 3227913) (lf 3227913))) (node (node (lf 981870491076804746) (lf 7896071238244798824472) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 1080958477025542188) (lf 5033746499) (lf 5033746499)) (node (lf 105785658223678075989245982) (lf 981896877409255500) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375445) (lf 1103496271203270726) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 954848891969896476) (lf 81373255860236) (lf 10000343173)) (node (lf 99517413531813) (lf 864776895194464284) (lf 99517413531813) (lf 99517413531813)) (node (lf 981897982089117834) (lf 8043618185729653817398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047258185) (lf 1130484879457419272) (lf 7047258185) (lf 7047258185))) (node (node (lf 385055) (lf 102263910105146) (lf 972885277557686294) (lf 385055)) (node (lf 837765199679471754) (lf 8043600163634562908200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069898653840) (lf 8486421110491804434490) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056439) (lf 137999446966294) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 8855139800492854706200) (lf 118761215164496) (lf 7822230220957683957892)) (node (lf 4362510377) (lf 819749697295401004) (lf 4362510377) (lf 4362510377)) (node (lf 6510288969) (lf 1080969471202197568) (lf 6510288969) (lf 6510288969)) (node (lf 3293463) (lf 1130525563401519142) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 8043699234030272217112) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 837768493851426868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315872) (lf 8855401042256591503444) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3318163) (lf 1103509466014089296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 981877086803935272) (lf 108861046964236) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 8855392004271011168284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 1008906378532159542) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164155175485482) (lf 1103509461182251016) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5435957261) (lf 105562445267008) (lf 107762877497376) (lf 5435957261)) (node (lf 11745452199) (lf 864783495888109608) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1008908579568877626) (lf 48933972254741) (lf 48933972254741)) (node (lf 974935) (lf 134705744510998) (lf 974935) (lf 974935))) (node (node (lf 48929945346057) (lf 774702703623634968) (lf 7969930297422576746566) (lf 48929945346057)) (node (lf 105015911211163) (lf 94566456295468) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 116555346772040) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 16845946950) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 963853891597418520) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 981883680853655604) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040483) (lf 981902373625217110) (lf 6913040483) (lf 6913040483)) (node (lf 3482023) (lf 6124985639985762959368) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 7674593206973476683784) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 7895963154052764991516) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745221) (lf 954862085505450036) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608643271) (lf 1035947767908565082) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 614411) (lf 954862086109429812) (lf 130851816718356) (lf 614411)) (node (lf 57727112224777) (lf 1080949680932519964) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 981884781439172662) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 1103500665357533196) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013756563) (lf 116557293273172) (lf 118758396592166) (lf 12013756563)) (node (lf 1482805) (lf 954855487093506088) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 105561572573248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563509310) (lf 1103489671583268896) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738724379) (lf 7527091320773662916632) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583406) (lf 981879283881033772) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832804045) (lf 126452293746760) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 1103490773510832196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 83571944226840) (lf 7674737322161552801800) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 8855247889082935050268) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1035926877187637300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8781695141208057757862) (lf 123153758896224) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552868493) (lf 918834388602028086) (lf 936836688792256534) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 7822230227550390878248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573325) (lf 864793390150582330) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175136976) (lf 1130514567077117972) (lf 16175136976) (lf 16175136976))) (node (node (lf 117108525703317) (lf 131950455947364) (lf 8560262121186212380714) (lf 117108525703317)) (node (lf 104465887019174) (lf 1080956277062713384) (lf 104465887019174) (lf 104465887019174)) (node (lf 5973401685) (lf 8486466149786613104704) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 1130534359360454692) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 864774698452910104) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 7822239241346715402292) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1035940071327170636) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490133) (lf 1130525565549002822) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 1035913685262712860) (lf 720652908340887564) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 8855301932278463594524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 7527136373262611120182) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047028777) (lf 1130491476527284232) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187975) (lf 102263910383674) (lf 999913472794427414) (lf 1187975)) (node (lf 95119232770189) (lf 819747499614322728) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 954865382295502906) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 138000118136854) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 6715371531134182948888) (lf 130856380121176) (lf 84023517546404981246148614)) (node (lf 434201) (lf 7527136367765052981292) (lf 434201) (lf 434201)) (node (lf 123709622509781) (lf 1080969471202246720) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375389) (lf 1130507971483648042) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 8855355973274968883224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112163408068740) (lf 7822284277342989189172) (lf 112163408068740) (lf 112163408068740)) (node (lf 123710025179345) (lf 1008922871475208276) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490145) (lf 1103509466550960216) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79790579942186610048679940) (lf 92368037298216) (lf 7969885229540465754124) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 8486466129995403804700) (lf 127005338443943) (lf 127005338443943)) (node (lf 990904631520952460) (lf 1080963973643829302) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 876589) (lf 134699569823756) (lf 876589) (lf 876589))) (node (node (lf 9731940489) (lf 119856096297032) (lf 7674701306558673305632) (lf 9731940489)) (node (lf 16040452263) (lf 981877083783888936) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 102263037919290) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1130494776270176282) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677893641) (lf 774702705905336344) (lf 8560262136579375169606) (lf 1677893641)) (node (lf 1126004372998013082) (lf 918828889097732140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12765570287405265141786) (lf 117654455763016) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424565) (lf 16846028880) (lf 3424565) (lf 3424565))) (node (node (lf 35736342732825) (lf 981868290106933272) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035945575395639430) (lf 98963160629300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007331) (lf 1008923971389489238) (lf 15504007331) (lf 15504007331)) (node (lf 3506547) (lf 7969660047360073564168) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 756688309341978648) (lf 7969759126551875895304) (lf 1335429)) (node (lf 1008911880453062800) (lf 6862963500321660567580) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852041) (lf 8486466143189543338036) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777063) (lf 1035947768177016922) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 98965107015732) (lf 7674728321559367811092) (lf 1663115)) (node (lf 128104447402121) (lf 7527046293573482151976) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 1035927976699265078) (lf 14966972615) (lf 14966972615)) (node (lf 131957436235950) (lf 134700106694676) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29139004497941) (lf 117656804687958) (lf 8191237165519779430438) (lf 29139004497941)) (node (lf 99517816152213) (lf 963862685945610280) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 918839883811356736) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227907) (lf 1103509462792863776) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 819738702179123224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 1035922479141126188) (lf 4362592289) (lf 4362592289)) (node (lf 1826911) (lf 954875277900152908) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 1103500669115629636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 774704900767711239) (lf 7674755336560062316552) (lf 2483101701)) (node (lf 1351717) (lf 819740900799725596) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1035926877456089140) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 131948912394340) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 100064618643510) (lf 13153894422) (lf 112711552966797)) (node (lf 96218878664867) (lf 810740298614734888) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085556881) (lf 1008908577555415098) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 1103503964429336596) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 131950724382826) (lf 114362363281476) (lf 99516339626117)) (node (lf 135252682399910) (lf 810742497637990444) (lf 135252682399910) (lf 135252682399910)) (node (lf 53332287348761) (lf 8265123235300205346880) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 1130507971215212582) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 954846689523990552) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 819754094939258932) (lf 14161633475) (lf 14161633475)) (node (lf 123160269340878) (lf 8855473095452583051340) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490135) (lf 1130517869235929162) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 810740300963545128) (lf 936825693675896844) (lf 13221798021)) (node (lf 810742502000967812) (lf 85768618442780) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 8265006136212335362102) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638249640) (lf 16442785800) (lf 15638249640) (lf 15638249640))) (node (node (lf 1695883) (lf 954868683447631936) (lf 1071984262045827094) (lf 1695883)) (node (lf 11611177100) (lf 7527136365566029725736) (lf 11611177100) (lf 11611177100)) (node (lf 14295916691) (lf 963872583295090746) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 134703328296982) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 7822176175558769311768) (lf 8560181070686570725444) (lf 18143619768341)) (node (lf 11511056562061215858712) (lf 954857684640268332) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 123159866687700) (lf 1008918473160097864) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178785) (lf 1130517867088445482) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489035404) (lf 954846690597830680) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 864790091213045812) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890896033) (lf 116555346903124) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457381) (lf 630578716099051528) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605869320014209030) (lf 954857688062918700) (lf 720657306387398676) (lf 79791760605869320014209030)) (node (lf 6715398561535624495238) (lf 1008892085149630492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465223) (lf 918834386655871030) (lf 5436465223) (lf 5436465223)) (node (lf 827469) (lf 1130491476795719692) (lf 827469) (lf 827469))) (node (node (lf 14026940553) (lf 126452897726536) (lf 8560172043696106668064) (lf 14026940553)) (node (lf 3959857203) (lf 92366090862632) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 1080966172667363386) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 1130512368456482842) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972893705) (lf 7527082313574408159256) (lf 8191327260602071187536) (lf 5972893705)) (node (lf 69823350956091) (lf 954857685714108460) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029675210) (lf 119853881704520) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359035) (lf 16846143582) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293649) (lf 1035911484024848408) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 7896125296833490157620) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 117654858530902) (lf 6778560549) (lf 6778560549)) (node (lf 3424633) (lf 936823494652641288) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 8191047997842755108872) (lf 286725)) (node (lf 123705863938201) (lf 1080947480969691160) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453641) (lf 8855355988668131672116) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 1035945570495938646) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 684626317392527492) (lf 94567328989228) (lf 7674566191972782178324) (lf 684626317392527492)) (node (lf 1384489) (lf 1080949679992897564) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 954863183674900534) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 16442818572) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 1080976070084001868) (lf 8191327234213792120864) (lf 1812111379)) (node (lf 12148170915) (lf 8265060171711282511912) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 963875879145504832) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 1130493677161185312) (lf 2056379) (lf 2056379))) (node (node (lf 87971199090824) (lf 810731502521712664) (lf 87971199090824) (lf 87971199090824)) (node (lf 96114251527134608856825886) (lf 8265105209906579554348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305051) (lf 123153758814280) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 1103489673596534846) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 837753102634795032) (lf 127552476479496) (lf 1597575)) (node (lf 2886000675) (lf 774704904928591900) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485861384) (lf 981883681524891700) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 127008828350631) (lf 1080983765792981082) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 98963160465419) (lf 7674755343157132083220) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 774711501595705384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 1035927978309894198) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211025) (lf 1130494775867523092) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190675) (lf 119855828156506) (lf 8191291208715307974694) (lf 99516071190675)) (node (lf 1499191) (lf 981877086199955496) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 954868680830386240) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3350935) (lf 16845668388) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 864774696171208728) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581216) (lf 8855473077860397006892) (lf 1581216) (lf 1581216)) (node (lf 69825364418639) (lf 963882477154910284) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178833) (lf 1103512763743715396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 864776899690758172) (lf 8560262102494514708488) (lf 2483200005)) (node (lf 95119098552483) (lf 8043618171436002656284) (lf 95119098552483) (lf 95119098552483)) (node (lf 927853687049044106) (lf 1080962875072053300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7047274537) (lf 1080990362862747750) (lf 7047274537) (lf 7047274537))) (node (node (lf 253969) (lf 100064887128118) (lf 936853181466918934) (lf 253969)) (node (lf 783720904639398026) (lf 819747495990444072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080978823360118928) (lf 7896125300132025040954) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007267) (lf 1130534358286712852) (lf 2007267) (lf 2007267))) (node (node (lf 7822122132367603810436) (lf 7526974227183351070744) (lf 122059079008326) (lf 7822122132367603810436)) (node (lf 532535) (lf 8264961094718503436332) (lf 532535) (lf 532535)) (node (lf 6510288981) (lf 1008911876761583680) (lf 6510288981) (lf 6510288981)) (node (lf 3211543) (lf 1130517866820010022) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 83569997840408) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 837768491569725492) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 8265105231896812109908) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490139) (lf 1130522267685158992) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 918826692020633640) (lf 7231889365801174908940) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8486421093999130017820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 864791192469504054) (lf 121510062301381) (lf 121510062301381)) (node (lf 7181262891) (lf 1103500665089097736) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 105562445217856) (lf 8191246166121964421146) (lf 1187857)) (node (lf 4228243495) (lf 864783494143279144) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 981886981804605498) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 134704670638102) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 8855193843688383250456) (lf 8191327254005001420868) (lf 2214797335)) (node (lf 1414162721943142426) (lf 1035922479140896812) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123159866671256) (lf 963886874261880904) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227943) (lf 16443277380) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 8265105198911463276568) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 918833285130944564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976446263456) (lf 116556689129556) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3342701) (lf 7969624018563054534664) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 91268592222216) (lf 286739)) (node (lf 106113677861009) (lf 7084306414808068325404) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933703852101) (lf 954862083760619572) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214755541699262988326) (lf 1008926170010091610) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 106507) (lf 864790088797028363) (lf 108861583835156) (lf 106507)) (node (lf 7046766631) (lf 1035913684658733084) (lf 7046766631) (lf 7046766631)) (node (lf 14027448523) (lf 963870382929657910) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291535) (lf 1130512367516958732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 127554355527716) (lf 10403094675)) (node (lf 12282388627) (lf 7896161319033439420456) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 1035933474257174592) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438225983) (lf 16442982432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118757994471560) (lf 810731504266543128) (lf 118757994471560) (lf 118757994471560)) (node (lf 106115691372719) (lf 8265123224305089069100) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 8456536136) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 1130522266477199422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 954846693215076376) (lf 7674728314962298044424) (lf 1335443)) (node (lf 15235063971) (lf 810733699665920028) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1008905279289163828) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 123153758847072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112709673787525) (lf 864791193073483830) (lf 765696601867108374) (lf 112709673787525)) (node (lf 58827026571307) (lf 7084360464600666636328) (lf 58827026571307) (lf 58827026571307)) (node (lf 101553901283135817486237712) (lf 7527136375461634375738) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175186152) (lf 1103486372243030036) (lf 16175186152) (lf 16175186152))) (node (node (lf 117110136283283) (lf 126452897726564) (lf 118758665027626) (lf 117110136283283)) (node (lf 34638307581975) (lf 92366091092008) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8043744292016778559552) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 1103496268921569316) (lf 3260681) (lf 3260681))) (node (node (lf 981886983818403978) (lf 8265006119719660945432) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 13356277955) (lf 7084369478396991160372) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 1008918473428697164) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391829) (lf 1130517868967493702) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 7231790286609372577804) (lf 11074084997)) (node (lf 95119098552453) (lf 7896071240443822080028) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 837769592960401462) (lf 1679437) (lf 1679437)) (node (lf 7047258153) (lf 134699301388296) (lf 7047258153) (lf 7047258153))) (node (node (lf 647215) (lf 954865384644313146) (lf 1044942872669356054) (lf 647215)) (node (lf 1417261) (lf 819747497869492264) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 918836585679126586) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 134701180551190) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309060) (lf 702645113209454616) (lf 130855843250256) (lf 7822230220957885309060)) (node (lf 4362510361) (lf 8264979109117012951084) (lf 4362510361) (lf 4362510361)) (node (lf 53332287234073) (lf 105561572802624) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 1130534359494672422) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 8265060162915189489688) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 837768495193604148) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738332016672) (lf 963886876946251860) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375457) (lf 1130534362313244752) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 92368037249064) (lf 118756651761676) (lf 1122313)) (node (lf 100616656707747) (lf 954848891365916700) (lf 100616656707747) (lf 100616656707747)) (node (lf 990906280989769924) (lf 100062269603894) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 925803) (lf 1130531058946473992) (lf 925803) (lf 925803))) (node (node (lf 2214731785) (lf 105562176995392) (lf 108862389141536) (lf 2214731785)) (node (lf 12819226795) (lf 918826688061177896) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 1035930175722520634) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974903) (lf 138004682096662) (lf 974903) (lf 974903))) (node (node (lf 5972893719) (lf 7527046284777389129752) (lf 8560226107782356140102) (lf 5972893719)) (node (lf 102816351084699) (lf 7822338316140471222316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 1080980466318344264) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 16443326538) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 8265123213309972791320) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 1008905279020531764) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181475939) (lf 8855419057754612645974) (lf 7181475939) (lf 7181475939)) (node (lf 3359091) (lf 7231790284410349322248) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 116557292929035) (lf 7969741112153366380552) (lf 1106053)) (node (lf 864779649611399312) (lf 756690506016423964) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 48933166948361) (lf 8043744285419708792884) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608643239) (lf 119853881786458) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 954862086377865268) (lf 7231979442191768993812) (lf 1155211)) (node (lf 7046766601) (lf 6715389554328785485864) (lf 7046766601) (lf 7046766601)) (node (lf 13893198023) (lf 981884782781349942) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 1130525561656688652) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 127554489745446) (lf 14161240211)) (node (lf 3557187605) (lf 954855488435683368) (lf 3557187605) (lf 3557187605)) (node (lf 103367511405016791359471638) (lf 7822338327135587500096) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 1130514567882424352) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 7822239225953552613400) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 8855419034664868462636) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832803997) (lf 131948912394312) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 1130512371275055172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 1035911486239457304) (lf 7969885227341442498568) (lf 1089541)) (node (lf 12013887651) (lf 810733703289798684) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 98963160858676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076843046387410583718) (lf 1080987064327864416) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293049477) (lf 954863185621057590) (lf 972865486348091414) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 7896017203845363302440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178595533) (lf 918836583665827898) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 1103496267847827476) (lf 974947) (lf 974947))) (node (node (lf 99516071190661) (lf 131950724382820) (lf 118760007204926) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 92367433318440) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 963875880487796800) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 1130496976098770982) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 8855301930079440338968) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7896026217641687826484) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973774) (lf 112157300392012) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3539285) (lf 1103509465343000646) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 1035913685531148316) (lf 9395421196) (lf 13221601413)) (node (lf 810742502202319010) (lf 954848888547246108) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5167996941) (lf 7822284278442500816950) (lf 5167996941) (lf 5167996941)) (node (lf 132506789404841) (lf 1103472077786349576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1433745) (lf 102263642112058) (lf 1071971067906097174) (lf 1433745)) (node (lf 11611226276) (lf 837761894499958824) (lf 11611226276) (lf 11611226276)) (node (lf 14430150867) (lf 954865382698156090) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 2007062) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546408279848181766) (lf 7084306412609045069848) (lf 7969876249829001691198) (lf 84023517546408279848181766)) (node (lf 532521) (lf 864785693166534700) (lf 532521) (lf 532521)) (node (lf 119311441764505) (lf 105561572851776) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391773) (lf 1130511270018580522) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 918817895323631640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 116561454579844) (lf 7896071253637961613364) (lf 116561454579844) (lf 116561454579844)) (node (lf 123710025179297) (lf 1008922871877861460) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 1130531064315183192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 92368305733672) (lf 8191291194421656813580) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 963856090620674076) (lf 127005875314855) (lf 127005875314855)) (node (lf 990906280989720716) (lf 7822338321638029361206) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 925797) (lf 137998104707084) (lf 925797) (lf 925797))) (node (node (lf 10805715085) (lf 123154362794056) (lf 7674728328156437577760) (lf 10805715085)) (node (lf 16040583343) (lf 1008898681950765096) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237781) (lf 1035930175990972474) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 1130496975293464602) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 6715425574329711493144) (lf 8560289158177139441734) (lf 5972893717)) (node (lf 1126002723126591642) (lf 8855355984270085161004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 117654858416200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 16443441240) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777241) (lf 1008889886126374936) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035945575865442438) (lf 1080962874132201524) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047258211) (lf 8855446079352376918102) (lf 7047258211) (lf 7047258211)) (node (lf 3252619) (lf 720650709317632008) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 774702707851493400) (lf 107761266884616) (lf 1597573)) (node (lf 1008911880453030032) (lf 7527046286976412385308) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729796874249) (lf 963869283418030132) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805324288199) (lf 8855473103149164445786) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 98962757812235) (lf 8191237155624174780436) (lf 1155085)) (node (lf 128104447385737) (lf 7822194198753371848744) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714439) (lf 100062672486454) (lf 16040714439) (lf 16040714439)) (node (lf 131957436039342) (lf 137998641578004) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46731190542357) (lf 1035945571099918422) (lf 8560172046994641551398) (lf 46731190542357)) (node (lf 134152566751396) (lf 963862686348263464) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415303) (lf 918839884214009920) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 1130531060557086752) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 8855256894083166552088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567392) (lf 94565114347564) (lf 12953567392) (lf 12953567392)) (node (lf 53332690034775) (lf 8486457149184428113996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457353) (lf 1130522266879852612) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 774704900767711243) (lf 7969903241739952013320) (lf 4630585349)) (node (lf 29140078370853) (lf 819740901202378780) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221763) (lf 8855473082258443518004) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047274597) (lf 8456585316) (lf 7047274597) (lf 7047274597))) (node (node (lf 6346382602072256233604) (lf 100062269456395) (lf 13288128534) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 810740299017388072) (lf 102816082665643) (lf 102816082665643)) (node (lf 132505178579089) (lf 102261292859450) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 1130525562193559572) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 9060728938) (lf 118760409858116) (lf 117108525670533)) (node (lf 1107989974220161190) (lf 810742498040643628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 981890278594658368) (lf 5973401673) (lf 5973401673)) (node (lf 3260687) (lf 1103489671985922086) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635348) (lf 963853888912949272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 8486322028001467220020) (lf 15235375299) (lf 15235375299)) (node (lf 122610177982670) (lf 1035940072937799756) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359067) (lf 1130522267282505802) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 819747500218302504) (lf 7969687071156861091852) (lf 1105927)) (node (lf 810742502202318980) (lf 1035913683047874588) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121510062301387) (lf 864791190724673590) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957033582760) (lf 16845438984) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1433735) (lf 963875882433953856) (lf 7674566195271317061658) (lf 1433735)) (node (lf 1433647) (lf 7822284270745919422504) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 8265123232001670463546) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 134703462531094) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 7895963151853741735960) (lf 7969930296323065118788) (lf 13745439023113)) (node (lf 34638576050203) (lf 963864884029227052) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905638552) (lf 112156897542216) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244321) (lf 1130522265135022122) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 954846691000483864) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 8486367063997741006900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622460577) (lf 1080980466318475348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408231) (lf 6124949611188743929864) (lf 3408231) (lf 3408231)))) (node (node (node (lf 92918464454789) (lf 963864887317676076) (lf 747678904554274836) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 8486511165991677591580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 918834387998048310) (lf 6376005711) (lf 6376005711)) (node (lf 827437) (lf 1130493675819008012) (lf 827437) (lf 827437))) (node (node (lf 14027071633) (lf 9060565064) (lf 8560181050895361425440) (lf 14027071633)) (node (lf 3959873587) (lf 1080956277062434856) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 102263037968442) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805122822326) (lf 1130514567479771162) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 88520954912905) (lf 7822230218754297856024) (lf 8560262142076933308496) (lf 88520954912905)) (node (lf 69823350956087) (lf 954857686116761644) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675162) (lf 119855223881800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391803) (lf 16443572328) (lf 3391803) (lf 3391803))) (node (node (lf 87045020344130017658339344) (lf 83569998069784) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259987013) (lf 8043699249423435006004) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134550210374361710628) (lf 1080981565830103126) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3449251) (lf 972852292208476168) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 7969714090555602108424) (lf 548869)) (node (lf 106113677893777) (lf 83571340296216) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745223) (lf 918833288486420532) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808136231) (lf 1080981565830152278) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 756683911430455428) (lf 819754097288069172) (lf 7969714097152671875092) (lf 756683911430455428)) (node (lf 22542605918217) (lf 85770363502620) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 8265105215404137693238) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 16845471756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 963886877550231636) (lf 8560262115688654241824) (lf 1812127763)) (node (lf 12148170899) (lf 918826689671823400) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 981890277923422272) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056413) (lf 1103473178908606496) (lf 2056413) (lf 2056413))) (node (node (lf 972865490711117960) (lf 8486313005409049673752) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 96114251522628260181950494) (lf 963864884968865836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853205) (lf 126450683117640) (lf 14832853205) (lf 14832853205)) (node (lf 3211583) (lf 1130512370872401982) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204363) (lf 864774700399067160) (lf 130851011411976) (lf 1204363)) (node (lf 11208532131) (lf 8855211860285916020764) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 981883681927544884) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 1035951066443448416) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 98965375500340) (lf 7969930269934786052116) (lf 81000833945388945089052676)) (node (lf 127554691580040) (lf 774711501998358568) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843418185) (lf 1080963973644107830) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1130496974890811412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 123154362826848) (lf 8191327237512327004198) (lf 117108257235091)) (node (lf 4228309031) (lf 1008898682219397160) (lf 4228309031) (lf 4228309031)) (node (lf 1108004270019068102) (lf 954868681233039424) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3514795) (lf 1103489671851704356) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 7527136356769936703512) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1080958476085968940) (lf 1597507) (lf 1597507)) (node (lf 69825364418591) (lf 963882478899740748) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244369) (lf 1130534361507938372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 85770967253020) (lf 8781623031379431981064) (lf 4630683653)) (node (lf 99517145063587) (lf 837755299309240348) (lf 99517145063587) (lf 99517145063587)) (node (lf 981897982156300426) (lf 837769591081353270) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584161893) (lf 131949851967594) (lf 7584161893) (lf 7584161893))) (node (node (lf 385041) (lf 1080963975187660854) (lf 909834881834975254) (lf 385041)) (node (lf 837765199746654346) (lf 7527091329569755938856) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8855446076609906966672) (lf 8043699252721969889338) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007251) (lf 137999044263958) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309074) (lf 702645111464624152) (lf 130855172161606) (lf 7822230220957885309074)) (node (lf 450601) (lf 819749696892747820) (lf 450601) (lf 450601)) (node (lf 5973385289) (lf 1035933474257403968) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 1103500667102363686) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 1080947480969412632) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 8043618184630142189620) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 8486466160781729382484) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539291) (lf 1103503968455868496) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 954855489039663144) (lf 7674611223571009454092) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 954848889621086236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 954863182198407222) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 1130522262853320712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 1035933476472012864) (lf 8191327230915257237530) (lf 1140957193)) (node (lf 7449468967) (lf 864783494545932328) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1008908577824047162) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 138003205521430) (lf 1040503) (lf 1040503))) (node (node (lf 48930482233367) (lf 756688308737998872) (lf 8560262135479863541828) (lf 48930482233367)) (node (lf 105015911276715) (lf 94565114118188) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 1008922871206674504) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 16845930564) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 963853889852588056) (lf 6375596059) (lf 6375596059)) (node (lf 118211393151171) (lf 954862082686779444) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013430876934635680) (lf 981902373222563926) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3285391) (lf 666607513118081032) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 7231871349203642138632) (lf 548883)) (node (lf 123705863905425) (lf 756690504137375772) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874309) (lf 954862084163272756) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118569510) (lf 8855446081551400173658) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 221195) (lf 98965106786356) (lf 114359142055956) (lf 221195)) (node (lf 57727112241161) (lf 1080949679992946716) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448519) (lf 963870384271835190) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291503) (lf 1130514566540247052) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 1035944471856726100) (lf 93469628776486) (lf 12013707411)) (node (lf 12550824099) (lf 8265096200508301541416) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 105560230395968) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640414) (lf 16845635616) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 972865490711117960) (lf 7084369463003828371480) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911309487) (lf 981879283478380588) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 126450951569480) (lf 15101305037) (lf 15101305037)) (node (lf 3178821) (lf 1130525565012131902) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 963853892201398296) (lf 7969876220142187741192) (lf 1597587)) (node (lf 11476983971) (lf 810733701544968220) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1008905279691817012) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266394310) (lf 8855473106447699329120) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 936833390257324054) (lf 95118293082253)) (node (lf 58827831877675) (lf 810740296735686696) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298487312) (lf 8043645209526441345082) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175186128) (lf 1103489670777962516) (lf 16175186128) (lf 16175186128))) (node (node (lf 86321931657349) (lf 9060565092) (lf 127554758180906) (lf 86321931657349)) (node (lf 105015642841255) (lf 1080956277062664232) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 8265105220901695832128) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 1130525563267301412) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 864774698050256920) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624713411) (lf 819754093060210740) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 8855446073854818779212) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424597) (lf 1103500669249847366) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 963856091224653852) (lf 7453151215494289850380) (lf 13221568645)) (node (lf 99517145063557) (lf 864776897073512476) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921925) (lf 837769593363054646) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161865) (lf 137997836271624) (lf 7584161865) (lf 7584161865))) (node (node (lf 81605370723245044590002182) (lf 963872583899070522) (lf 999907975236206614) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 819747498272145448) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 918836587021303866) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 137999715434518) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 6346436649659320827928) (lf 122060286967896) (lf 84022336846697872777953286)) (node (lf 532533) (lf 837764095804915756) (lf 532533) (lf 532533)) (node (lf 6510288921) (lf 1035933474525855808) (lf 6510288921) (lf 6510288921)) (node (lf 3162395) (lf 16443064362) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682645) (lf 918817893578801176) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289221) (lf 864790089333997620) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401054597152) (lf 981901274113589332) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408225) (lf 1103503968992739416) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 1035920282332479528) (lf 127552744914956) (lf 40133852274697)) (node (lf 127004935774371) (lf 8265105201110486532124) (lf 127004935774371) (lf 127004935774371)) (node (lf 936861435992506508) (lf 1035927976699035702) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 876645) (lf 1103463281961631756) (lf 876645) (lf 876645))) (node (node (lf 5435957257) (lf 116557292929096) (lf 118757993938976) (lf 5435957257)) (node (lf 16040452267) (lf 954855485617012776) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 102261695742010) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800679) (lf 1130491477735243802) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619751945) (lf 7822194189957278826520) (lf 8781587036667273412678) (lf 18143619751945)) (node (lf 1126004372998078634) (lf 8043699245025388494892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558297154224209946) (lf 981902372551442504) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 16845979722) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 981868288362102808) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 98962757976116) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181492323) (lf 981902374967394390) (lf 7181492323) (lf 7181492323)) (node (lf 3391859) (lf 7305577260705321746440) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 702645113813434392) (lf 8191102041038283653128) (lf 1138821)) (node (lf 1008894837687255184) (lf 756690506419077148) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 57729259970569) (lf 8265105214304626065460) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726957799) (lf 1080983764853358682) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 963869285364187188) (lf 7305793440084505690132) (lf 1269899)) (node (lf 92919941079177) (lf 6862963506918730334248) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972619) (lf 1008906378800791606) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 1103509461450686476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 945853788618653843) (lf 1008923973335646294) (lf 130853024677926) (lf 945853788618653843)) (node (lf 3557072917) (lf 8043744278822639026216) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 7896125303430559924288) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 1130517866417356832) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 7896026202248525037592) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015844192430) (lf 1008900881242652716) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832738461) (lf 8456585288) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 1103496271069052996) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 83571944439832) (lf 8191246156226359771144) (lf 872488965)) (node (lf 15235113123) (lf 7527091322972686172188) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1080962874132430900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 1080990361923141732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 963870384875814966) (lf 999890383049900054) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 8043591156435308150824) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132506252353743) (lf 954865381221662778) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 1103500665894404116) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 126452897923174) (lf 130854635290686) (lf 117108257235077)) (node (lf 135252682399922) (lf 810742495758942252) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332287348809) (lf 8855401031261475225664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 16443031590) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 864774699795087384) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 8043600170231632674868) (lf 14161600707) (lf 14161600707)) (node (lf 123160269373654) (lf 1080976068271964236) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359063) (lf 1130531063107223622) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 85770967531548) (lf 882782497342144524) (lf 11074183301)) (node (lf 774711505958748292) (lf 981870486714122268) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388872717) (lf 7896071254737473241142) (lf 44535388872717) (lf 44535388872717)) (node (lf 16108036326) (lf 1103473177297993736) (lf 16108036326) (lf 16108036326))) (node (node (lf 1695889) (lf 105562176553024) (lf 999917870841004054) (lf 1695889)) (node (lf 11611226252) (lf 837761896781660200) (lf 11611226252) (lf 11611226252)) (node (lf 14698586323) (lf 8043744288718243676218) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 2056214) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279781031942) (lf 756688305114120216) (lf 7674737355146901635140) (lf 84023517546408279781031942)) (node (lf 532505) (lf 864785693569187884) (lf 532505) (lf 532505)) (node (lf 123709622509721) (lf 1080969472141819968) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440925) (lf 1130512369530224682) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084556) (lf 7896161310237346398232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 116561924366468) (lf 8043645206227906461748) (lf 116561924366468) (lf 116561924366468)) (node (lf 123710025113761) (lf 8855446078252865290324) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375461) (lf 1130534362850115672) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605864921497911300) (lf 92368037462056) (lf 8191327223218675843084) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 8486484144393913319452) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 8265060179407863906358) (lf 1695823) (lf 1695823)) (node (lf 925773) (lf 1130488178260787212) (lf 925773) (lf 925773))) (node (node (lf 14026940557) (lf 123154631229512) (lf 7969876233336327274528) (lf 14026940557)) (node (lf 1071961176664260774) (lf 92365688209448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 8855473085556978401338) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 16845586458) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797321) (lf 7084360455804573614104) (lf 8781695123058330501190) (lf 2214797321)) (node (lf 1564735) (lf 918828890439909420) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 117656200593480) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178809) (lf 16846094424) (lf 3178809) (lf 3178809))) (node (node (lf 53330676293661) (lf 1008889886529028120) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489704943750) (lf 98964502806580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778806341) (lf 1008923972731666518) (lf 6778806341) (lf 6778806341)) (node (lf 3375481) (lf 765686706262425608) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 810731504870522904) (lf 111059801817096) (lf 1138823)) (node (lf 1335331) (lf 7895981168451274506268) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 8855401024664405458996) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608413863) (lf 1035947769519194202) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 1035926879402246196) (lf 8560172037099036901396) (lf 24740957921293)) (node (lf 92919873962120) (lf 7895981175048344272936) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040845519) (lf 1080963973644058678) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 1130488178797658132) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801155093) (lf 1035945568885194763) (lf 7969885243834116915238) (lf 46732801155093)) (node (lf 134152566751380) (lf 963862687690440744) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653068487) (lf 8855355995265201438784) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 1130534359092019232) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 837753098406936600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581246) (lf 1080958476085919788) (lf 1581246) (lf 1581246)) (node (lf 69825498701915) (lf 8855392030659290234956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 1103503967650562116) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 810733703893778460) (lf 7969930263337716285448) (lf 1409392645)) (node (lf 55528357437477) (lf 7084387479601361141788) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439491) (lf 1035926878798266420) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584161895) (lf 131949851967588) (lf 7584161895) (lf 7584161895))) (node (node (lf 7526974222789667537028) (lf 100064887078966) (lf 13959299094) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 8855247895680004816936) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353681) (lf 102261695512634) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 1103509461987557396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136348821) (lf 6198808653873847435288) (lf 111063962566726) (lf 117110136348821)) (node (lf 4362526773) (lf 8855247897879028072492) (lf 4362526773) (lf 4362526773)) (node (lf 48934106505241) (lf 981890278997311552) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293455) (lf 1130511269750145062) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635340) (lf 1008889885857742872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8338874188302428700867) (lf 819754095341912116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1080976068272013388) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 1130525565817438282) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 819747494782369803) (lf 87970325725196) (lf 73735)) (node (lf 1368103) (lf 85769021095964) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 8486367065097252634678) (lf 114912724082829) (lf 114912724082829)) (node (lf 16108036264) (lf 1103489669972656136) (lf 16108036264) (lf 16108036264))) (node (node (lf 1695879) (lf 105559827677191) (lf 108861986488346) (lf 1695879)) (node (lf 3154468903) (lf 7896071247040891846696) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8486484160886587736122) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 138002265882646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 8264898033328603856920) (lf 8191291225207982391364) (lf 1677910037)) (node (lf 1414164371814629418) (lf 981879282807144492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008925627905638552) (lf 112157300195400) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277089) (lf 1130525563669954602) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 8855392002071987912728) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 864790091615698996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 116556689080404) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457383) (lf 7231754255613330292744) (lf 3457383) (lf 3457383)))) (node (node (node (lf 92919001325701) (lf 94567060504620) (lf 936830091722407956) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 1008892085552283676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449747535) (lf 7896161326730020814902) (lf 7449747535) (lf 7449747535)) (node (lf 630829) (lf 1103473177566429196) (lf 630829) (lf 630829))) (node (node (lf 936836693155217544) (lf 9060728904) (lf 8560199065293870940192) (lf 936836693155217544)) (node (lf 3959840787) (lf 92367433039912) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 1080966173606936634) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 860249) (lf 1130517866014703642) (lf 860249) (lf 860249))) (node (node (lf 119307817394325) (lf 7896017195049270280216) (lf 8781650092559614853200) (lf 119307817394325)) (node (lf 69823216705591) (lf 8855392013067104190508) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 123152013983816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440955) (lf 16846225512) (lf 3440955) (lf 3440955))) (node (node (lf 87046200935750735069642768) (lf 1080947480969642008) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 117656200708182) (lf 1892455) (lf 1892455)) (node (lf 3473785) (lf 999873890375352328) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p33939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c8d386af1ee603ac23f8aa31dee4aac08380cf0e761c743a38157029e14140b685b70baa3dda551c6d70d86490493c81c5003200b41018207063e3aac041825302be3974792829125691d1676b82e301221b5c3618f7b0916022c77b924124f2071400c802d0406081c18f8eab0106094c0af8e5d1e4a0a44551408b83d60184083808b0e8e1d1438e81b90e763aac06780e501ce39740be804b0105022e0f58061029e05640af81691d56397402580f901151d163a287470e321c743a8873b0336033c2b480e501d63dbc7b992bd81364aee24680e2a4930bc492452b9a566033a94dd29b019d4ade3fa8746a56b258c4b2868712cd4ace3a3929d8fea1cea94dc73d2373476c0a7460385e246e494e822700a6025494d80691f061c141c9839701c60e641d2832508ee4a449568603050a09f42ff92ab1dee3d4476b82e300c2041c959861f010e3dac72e8169029e1d1c3a4871d0e3e1cec3cb80cf01de01c47b983df091a0eac7b752b3850a3dfc14a80871cb9180e9558602a55f1d0c78081eb1d8d1d0e0f181e71dd1180e23b83250e063bdc7a88ed7020e180c8f4848f09363dbc3578f731ef6199c2b48e2116461a9c14c8f7e8c0701847b592af052e0a6472e8f7f02d2180c205814f0e861d2438a871f0e521e5c03c92b1800e0f7a957c061044e01a40438e5d02d2053c3a187150eee0d6c1898258a55b023c0488ef4a53b0bc404a929b0e0a0e4c1cb832523720e94948929d05aa0e9492b839925524aae77b81e31dad4aa677b8f251dae3aac08392a6a4af02540e69256a54f018418b815f254b0d6c0a78777253f200c3a1529da53e012494e52a380e6033c92cd2590e514a862878156a53f0a14178809525360b540348705072646e41d280bd0406020c94ecf25052239728dcc70523714a6e382822f05951d6e93f875aa5330bb494bc339072d49a69348760a52b1b5c365833924e94a4e0f1814ea523071c93c528f80ce0212946c8030ec149263829248a517019c04152898e0a0b5c943c2db250b0264176928384520b2a940c70501aa46e61c980f507493e9e226870323d2118422f8fb91f4e3f34032847b07520fe493e8fd9092e16e42de85bf0a0a46e293fc8030f2149f623d806503ce033c39b873b0e2a1c743d28795095616741ee524b8e0a492a93dc1fd019e49643ad52798e0a1c0c93bc097035949d638283a5072149ce36b86cb00d20ce4554527184ca49be3a487e70ecd49b60a7807324d71d0c934c8030e51499e1c982f1247a0e42932c80b0fd90976382809904b9498e22f8446a3a3026c8e852618e461da292fc39305e20ce292ec769019e1c8c39f425d85da0b1a12ac2550036097292dc22504c949664018736a4af014405e52558e06121c24192539f7247a47e04aa98e0a03741cb4aa38e061b543658aa91542253c2d1859f153e2a8c2ab8524a4a31c14927c0d5072d493603482f1044e09ea044c0670111492e06a9249874a0e4a923c6e70e22464e8c98700a48b1b4c36582750c61490e0798086a4831c14381923f812e06c291ec6d70d960ce291dc38d0d5a1acc249869ea3f3152c254864f23f108ce11882330dbd47f62cb91fc8e4f1c9c40052398dc21c2a91bc1ef0b9548d6040818ca46707d42e5523186020ce2917c6e90c861c02916c193037948ae3738712a45308040ed5203a4061dea3b8c8070ee1489e09892218dc64882912c1ef0749488e37a83db0a214886180831ea43f0e4c07085baa43348642e5521d8f5e13ba90dc05304ad1bce3798712a4331eb440387cea42f1b8426a85550b2a04cc27e52158dc20c0c09c831ea427134427752118b121c2a3f8c7f10d7d483e25e86aea41b1d5c3d7c7fd0f5d482e07e83a4a4131f143ea8782a40f1eac3dec80b0f7948163de920390161fda900c7ab0f6f202c3db47738ffa1dca8ffc597016208240eb51fd840e02c40eb42c385da0b0a8fdc2eb058947e638091f78b92132e3fd87fd0fa1130626080d7099547d629891f3899e13b28f8c22b04520dd28f7c37106ea47b604c822905da0b128f5c58f042d47a604d8495076a112a8f3c6e3063947968f2903f080640d28f2d1e12082101c81943758e0a0dd28f1c0d7042d478620c84012071477e03380f902fa02128eec79723b71f9c3a451d986060c728ebc0db01be00ca8eac22b045a1b7a8e9c06b092a0fba8e8c4970895471e03380fd238d473e24f80e2a39b163c23850a38d9a1b642925083a156420c28590a2a39711e425751c981f2019c8e3c183010947160bf8564a387163c23a51c181a6086a8dfc5d7092213228dec70519f946ee033829d010d46e61ee84ab236f1e4440187a48a53049412480328a4714a43678522a36b1c1c2f351b38bb61c2a2e8c5d10e1546c629285230dee46ba221c09b075e110a8d7c48f235b01ac1d683f0a357123c26451a981f6021a8d3c5d7092216e28d2c06701f60212221c45b091a110a8d1c48f07dd468636a86c7233f165c385519d8ff21f6640387d8a3371b5436391998b1e1c2a8cbc6dd0d9e465613a8338a3271fdc8c8c80b1011463e08a81aaa31b136426d8032a31708bc1758282a3131674269856aa30b14dc2529184990f321c29c853d1a11321e682854b1a5d31a68c48c690a96321a8c4c5390a7a31aa8c3c34506aa2b428c2c3db0841) (ReplayFast.packedGroup 6 0x3b3c1298e4f12c6080c573837b25123b62727ce9d02ea05cc77391c91c9d21c638282d115ae2cd4438837706f64bfa438c70505a22b5c43a87070d861c0c36b88711dde39dc92081ad1d963a8400c81db1d3e4c0418f880d157a4b3e40382fb0efa0d8274fc87312c64b3c0ae8e5290e30b4474f896310e21c1456b86c30dae4c0440688070efa499c08c831f25fa2af274fc87102e2499a728ce9f1ca2012c9258082a4cf3b1c73b8e9ca37b1eec3ea88128f5b201c3d64871a37a1c14438839924cd4a9636b86cb24bd21c60ef82d102ca258c980880d100e1df438282d115ae2cd443892df06c20bfc17d92a4a6031c0c5918b350e0e48ac2cd859f0b462ca458e85570bc146f616891bd25ff0e8457352fd85f60d828dec2d123794bb619b8acea37b1b5c3658337068a2b3a168c2d11ec646f497e86d70d960cda8dec6d70d960cdc778c3990e0a4bb477891bca5fb0e7c97bc70525ed4bee1388334a5f3154c27e52f7a5da32ca168c2d11dee4b843818705012e39dc92081ad072600b41d282cb2522080c16b89731dae057c75552f5a5c24b8a979c27506694bb6976837906fe3552976cca906f63182971c70507253bc61be8c4e85a30b4477891bd0dae1b2c382839f066e32cc627837d1ec54b7610583a2a47712e43574ef19dee4b8438288d30e0639dc0d683931dae3aac1d2815f0406268a168c2cd0dae1b2c38292e304ba4b8416892ed06720e4c13a839125ba3d4434d82cf24760a6479242d1859a4b8c12e8ef505a23bc2978c6f10b421c4a778d2e31de24b8436b86cb0e0a0e5c1c9833904ea0a6491d869b07214b8e9718f62a5df3e242428f90a5db1c149708396a5c70ddc971837f06f20e7c6aa52eb805a4902974c31f021a06c2972c377073d4b8e1bb92e306f64b92973c99b06a62efa972c6d70d960cdc1cf8c60a5c71b5c365833719514b8617a8390a5bb4b7474352df85fa0dfc1b0525781ea495a738c16302ba3a849488e70a5bb4a441d252db85ea124c354869c9013202c404922aa5b319bc55252d79dea199c77e524b81f2492a96ac703234e127c359869ca5a71b4c365869f0d3a195431a52d18926038a950c49f0b712a8e0308f5f1eae2a8c0f592a0a4cb012c0444e7b81e64a6273bc10d248106d673d92651ce206d473b5265837606dc74f4e7b9d423bbc0dc8e7aa373499476381dd1d951a368dc80630e7a1d9c067868d04d54b3e0798082a59b1c0c7ac91e91ead3a9e112860704d539667698ea71cb24b2e0ae814e8ebb1d74395c7f50e554b263338f42a58f018406792b302ad4b1638185050a1e16f47a5477b90161dea932c1df03c63bba5a4cf430c0e3ea2399c8050e651f5e35f92650fad0ad60488063044a2d2415a8763100a1db294ed29d0ec94b0e10583a4a583469c1d252bf8d0e387a95ac73710061cc294cc095009202f267ac70519f21a1c67a47998e0a1c0c70e8cf703262a2a3b0c7070092012c0ec471f891a1c7a392c48509123ea2391c79b019e1c943a047158ec21da438a87230e521e6494c471d8e3a4ac639d80cea553033c39b873b0e2a1c74394879525334ac403b5263819e0f7c39d923d8fea1e525a4c22504cd1c7e04a870324c50e465a480c507223e0c3018f3905ce018c1428ed725323d44112923d1cba03b4787929106563bdc13281070ece1c7c3a4925182d2053a91ec6031e723e0c1c892991ea2089476b8b4901ca03141738063050a019c024929506564a441328ef70ece041c38f8749029e05640424b49872202543018f391f0649445a4923ca52f1c1436b86cb252d4a6638286d70d964a62928c705011e024477b8f5124820bb4924c02d059548f676b8bab05ce018c14280cf0e761c743b2832b2377018c382826524b6087c7a882ed05952d2691e92ab15534a4478743919f062eac3018f3905ce018c382870325123a1c12e808d1ea246ec1c88aa91692033c1cb80e1247a3c3c76b92ab03d649e47bd820b0b7148f60ef8ed696930b9c03182850e761c743b292a924b52aa68dd8aa924a21c141c8928904ba3d4474386031e723e0c07480eb01ce3c3c7b98e5d072e038491e8b49053a01347bf91c70dfe3dda5a4ce871e4a0b3c9248f6b0c0e2d24954c32b1dad492674387070e0647a48d78f6f1ece11cc333845316e548f638387030da61b2c31886390caa47a48d584c5042211cc0278084a377180c91e4bab8e0612142448ba59ede1c668f48f6a8c073e0c38387050e060bc430191bb0e320e4c1d28e871dae4aac0f59279038a3dec101820b1d56469c2dc815f1ee6125c7b784710cce11444e847199f0646ec045860325120bc4382924907260e5c1cc832504ea0b8c04882850e063a1c76b80612552469c3578f7301d611fc06792b50e72397438c829705361db47928f7f059e088c35382b5174a1a2c5d552a99dae0b8c04882851ef6122c95a8e5d052e4aa4792924124f2071408092a71d554ad6030803701ce05a495152a9850a0a5c95491df8096477a7d9d1e91f6546ee301928904ba3d42045c603251209740458f509547040408392411de9000e0398003029d1d1602691ba81173e0c17180910c064a2417880690e0a1b5c3618e8724920e4c1cb83251dae2a8c7bd874509160b3c0458f251dee089c9209279038a006418f825295473b5c03082e30122)) (q (ReplayFast.packedGroup 6 0x1a747b78e8f8136112c012927c832f1c1404c82cb00463caa006c703032e0b84006809b23d21264061c447089611341d38e8f1ed500360cb82e10ad2079c00f808f00be4c447dd810701de11f406787370e721cec40188050fea1ca43d287510eda1e543b28199001a1a7434f86a10bfe333c7d4926d1e860cb4112826a801b3eec23e80ef01b6037c06b849d1f52101400680c30565065e2b481e7011e1c0c0cb8f1501361264012844aa4fb1c0c04d9327088d3cae3828099058e0b2c071822926493a3e98e8f72999f11f4077805f080a12c42ce83e2801b017c10f8011000a08941ef8077001a3d0a061c1b30e0e0b3466780bd018601542364ccf9f7611f4383870508e23a3c0518ccf0b3e12aa78ac56903ce023c0cb9323259a4c6c78a41978e0a3eec7ac847d01323a7c1659319043e08a4795401f9ef6007c0cb8e8b85ea3d8a0cbc19709261c0c34e93090136111c22584bd004a038a0cbc01f011e1c1c381930901361264223844b089a0e9c1d78475013a065c16e82f51d1649f49874197a612026c3818499088e1c1c22583af08ea0e9c012844d264647a42b48197032a1a7c07185ff01ea02c49838f6b26523dca983cf0b259a3d6c7698487080a4c1a984c5691edd007e2b487030e0a0d749908023003e009406e80df05964c22994c193080a4c741588a5ea64f12f407153218ad20654047870506ba4c8498680991d3e0bbc16382cb043e08a49918fa91e56123c071932581ee0b6a991c70501320bbc16580310e0612642254f2b80be3ea47dd8f431e561274077847d05ca0a1c34f85ff24b94c861ae856903260654047805f0e060f642438f152636128c07e8493263e3d64989809b088e039c01b80e3089a029c16e8f00a637121c2b4808f0e0e1c0c98c809b0932111c225844d00620e9c1d78475263603d498e80e305de3d6a98cc05f0e0a3d647dd80991d3e0bbc07793189e2b0f6478a8f51263f124c36986cb01323a7c177869d0d3e1aa431a4f15890e15a404787070e061c1478a809b0932111c225844d00620e9c1d78475013a4c6c98e931305de0b2a98ec08f24fb03bc202927ca6371c1416e82cb1ea13c5602f87051e2a3d647dd80ed01323a7c1779319859610147a1822905ca3cac98bc0cf050e00ec39d872b00ed4c569368f6aa6071b5436583d90a561c0c7a98ed31ebe3d84287870d1bdd4bfe38293029d173e3c7c58e8b0ad24bfa989cf5f1d063d6c2b4871f1eb110de98284368e831d0406744338cce4c1421953119dd215a476f52538e06494a987c7031f0e3e3c8f485691f114c3696685691ebd4c2e22684aaa5af05740a8403580be006c01a930a9e07020c96b8f02886f199c21b472f85c21cba006c28500194c2e03b828504f94c262258f58a60f017c0b1850f02a247741f14a41836e2902219c2b70cfe10ca982c2e106ba003c008819f085e0ae2981c50f0e1a336a954c05f25511c963928fb909023f02980c737019d4bfe38f8f88a5f33dfc7c8c6191ed53cee7c882e705d23cea7c8cf4d05ca3e427d9cfb31f7d4bb60478f3f1d0200f40db80a6a4bb497413352eb900e1fbe3f786bea5d308a416d4c958e061c1464a837906fa33926a0c7030e0a31646a0837f195d0e0e1ae8382a56b14142df85b6a54b0b847b1526d8c561a7a397c2e91ec100362ff827c8007017c00187cb0ed20994006800524d9000e02f872f0e96000a92ac48b24a94a7694e8268992b1c0c3828c9506f6312a941cf63065a3b5a933cef1196549663828f251ea20264941479b8f161e6a780d2b5019d3be67a8835d1ec53bce04c8e9e8ebb1d740fe4eef80be039c05280751d3b1cac39a429189a616742b642538b3a38b2041c7bf1dee020c74e86d70d964a4494483368107020c1488f2481073bdc04b8083050a1b0c38186d70e0a3bbc97592e904a53bbe04b87030e0a00640d842918522020a74fc7051d3d3a7674e8ef700da39dc0c24e71901a1df6403877c835b025c3818705035a1c1c920810d03b602747384e9d9dee025c38387030e0a39dc0d681db013a3bbc738ce711d3a05bc7654eef8dae3bdc04186c31cee0c7c1a889889dcf1b5c36583349d9f151c5f94ec78422179a74fc22f05d60b2a4eec9dd0236047c53449dd93ba04844a44e5183de0e82390c7cb0e41393e067925900e906be00c804903b606ba43ac377074121ce38386c30daa4be2393c7270f6521c626585ca8f7f1efc36186d710e22efc18f8e771ded21c61a880828f7f0d1c04141618ada2034045c8070f7d020e36187030dae1c14168887501062b9c77b81b1021a022c567833f063e2af2045c6d70d960cdc38292a50107393c16887051d3e020c77c816101162b3c1cb832b05e23bca0b0c0831d3e3be472782d110e6258c0b4815f1ca1022e74f80831df20b4443886cb0dae0ce4045838d0e062c8c59a887310ea08441068b2901c6167c24f8f0081073a7c727887103de1c0c1688b23166a21cc43a8705036206b400c810d0406082c10389631652020c2cf8ec70b9605ac0b08e4a9d8f167c3e787d3100e1f543df88130ada1adc3894e9f8e0a0b4456b8b350dae1b2c1bb8e9e8ff71ff43fd4e9f86fe4bb2727c2d11c9e2af436b86c3063e04649334e4f862621c438282d115ae2cd443a87031d8e4a440d881ad005a00640868e9d062e) (ReplayFast.packedGroup 6 0x1ca41ae800d0e061c149828f49080a030c73e83dd0bfe113421584510a0a00d446982b70b7a0b3406b849f01823a627aac05f0e06101473e83dd0856141415c85bd044a127c7a64f4980be1c0c74685bd0b7214141ee83e5081217fc34f8f3f9f9a174c7eb4e8d8922127c7e64e7d80be1c0c20283dd256a12aa667c1e5001a023c3818e7d23d2333c7a893231ed612247c14ccf8e06125c2de85050136112c1d783a723d20ddc02f8ccf1d3e4c8c79d80cf0e761fd43ca8f831ed6017c1ee83e507fe181c79f4ccf8e06125c2dc85bf0136112c1d783a7088e1134213805f259a3d5466783ff0f221e5440187f50f4a1cec25580cf1eb60b747d1872e9cfb3a3473e84851edd39f67db8e7c999f017c38185bd0b7214141ee8409080a333a73ece8d001a39f47ab800d03ca0ba4047805f019e1cec3fa87471eba3d0602f87031e82126c76885bd020e141428c815102d63d227aec2e900be033c39d87f50e8e0ddc3818f5d01c216f42828f6b1f17146402f92831eee3b5c0b581549ebb026438387030e0a0b1c165802304520b6c7b5849b0b7a16e407181970a3203d42f34f5785d207947a9cf6f011e3c5479c4f339e92174c7a24f158756017c067873b0fea1e54381860701860f9428285bd09223dca747c05f0c0e0a1c92e4e7d85d2023c0f2805f019e1cec3fa87950e063d6479a8e8f1eae126c73e8ed29d1f017c38183ab0c0e0f9406185051eb612442de4e8d801a336c7c14e7d8b7a041c1968505258d336e7db849f19f2336c67f8ceb1ea133fe67f8fa91eae11e498f8fac99ff0f64240847b1eb24c7c7dd4cf985ca3ce266dc1e5011e017c067873b0fea1e5466d8f6b0e06127c2de850503ca023c6758f35070a3b4a675c2ef0d3a1a7c30c81970d65336e381849f0b7a14142dc805f095e0eac1f283dd0bfe1024202869f05de333e7ad85d31eb912be1ec8f59263e4c621c2c10704d70cb4963400d9ef612bc006930904d60e143c4c6031ec51c7604d805f0e06101434986850e391a4e202809b00be1c0c349471d896212b42ce844d07ba0e9c22443878d0a365a1c2c1e7011e0d7467582e124aa017c0678f830e7a1c343f38789070e0d141c246939e560f8c1d3859d26161122135d30919d60034984826b1f06026c38180e108960ebc1d382dd23d2079c0478f6b0e3a110e3038f3884d74c2467584af001a33e47c182e30e064c248f4809b24aa079c047805f019e1cdc39d88030fea1cc43d287651ed6336c349826b0e3e110c24684470896113401283a701c63c5407e860725da3c22349d255011e079c7c182e300be033c39f87cb0fd21cec3fa87950e6e200c3d28f390c0e333c336869299b71d943ca809b0e06167c66d826b0886123473e8447089600941d380e31e2a12ec34586891c6109ae171805f0e0a3d147c582250c0e0e5c192826a99f3003498484af06ba3e0c386870519fa1b2c38191e90da618e467c868519fe1abc73ec48d1d1d336e02f840501361c0c2d1859f07ba12ac1d3844d089112be0068cdb095e2a4e77986031ea512be66d8f51095e0bb47b144af9ea200347c193091e6612bc3ccc2e71e7112be381809b0e0a0b2c0188449089a112c2468229058e0b3436591e90da618e492a81e7011e017c067873710061cc43d28e911cfa118405d86af1526167c7468799095e3d143038fac9d1b1a1c3448cf503262a2266dcfb72612026c3818e8d01c2112c01882dd0e0a3e9c1648cdb19d703bc987871f1ee5336e166800d0d961c0c98491e90da618e404d844b075e111c92a81e70e0a1b547c1870d15261c7c93e8cfd19f21a1467f84b919d616742958cdaa4fb023c02f80cf0e6e200c398809b0e06111c226819301563a1a549c7070e0a11d435780bb1526064c67e8cf90d0a33fa7d3d30901361c0c74680e108960e9c223844d05ba00349868f61263a3e9c07393129d1b4c247998e8d1f6f3bcc7a84f3381361c1407280e701de4c4c165802301c612347b94e8d801a0ddc79d86cb0e064c248f486d30c72026c92a81e7011e017c38280cf0e6e200c3988f330e1a3e9c16382cb006208a42258449091a3a340c98cfd19f21a143578cfe9d2300dc0544e8d889a0b3402f80cf0e6e200c39886cb0da618e40558e7d01761abc549ca9315221a145464e7d9d223a047468e7d080a181c14392a89f4f1c340069255011e079c1bb8f3b00be033c39f87cb0fd21b2c381930923d21b4c31c930d1e6a181c721866d0d213cce04d808f0e061c147b082c705960b34018822908923ccc2268fa7007602a474c4fa381361264381844b004a3cbe93e869c818711e402f83ab01853cae02f80c3880a0f7a006c00d1ef5007e02f87051d3e0b2c7a5822905ca4c5c797400d8186003416e80e101b215a40f3801f011e1c0c7b791e9088e1c7c22d844b074e4c3c98d86a909723cac7d18f95082e3eda7d1c40b07fe3e8a98dc6990bfe3dac38ec05f090e1c7478a530f81ce3a1a78ac05f0f2a0f7c1ff8f668187003416e80e101b215a43818f6f23d2030a006c569001a124c34e8f6f1d1f1c0c747400d803e1c1c3818f15001a026c8f48447089600941d780e308ea03d42f18f6b1e564c1e20283ff1f313cae3828cc10b3e32ea006cf150d3e1a7400685691f121acc30d92969e2b15a424c8f6e801b15a4381800d0926))) (q (q (ReplayFast.packedGroup 6 0x7c31c8799007607940f38f831ec63ce47bd84410c0e125c70d86671edd1c563818e251c421a2c70e444181c2017c79c92590882181c14387148077007c3cc80e1011e017c38280cf00761cec3fa87651e820e5c7c183251d4e3ce27a0c01f0f3200ec155800d07b21b2c36986390e061c1479c8ef91f06181c66f4e8f9ec63d047c147998f323e0a01dc0e1003e023c79c92591f060884747401f893e1d0c24f8f7b0076007c16f8f38803f007c047805f019e1cec3fa876501c21c141cb832501b63ce414591ba8077126420280e100be3ce47b79259075600ec14380770e52200c3c883dd1ea7143c76b444181c21c141cb832501b63ce492c82872375007e24f80e101b61014006808f0e061c147a98f8f003e11027a9c49901c23d8c0cac405001a023c02f870319f2033c39b816b032a200c2ff87a50d361a842588f498b4235f27a0c7030e0a0d743868ce4888311047af415787ba003c1d581571dbd3cfe381870519ca33742d08cd69e5707940f38f8e9db300343818705032a0d742d08ce482d71cec3fa87950e7220143a880c31e5605ac7c44e8ba53a033a520c2df24b51e263818d7c8e33199467045ab900a1e7a223c09b088d0ade02f8405056d11f6381847d08f23eca257c70d0b5511061ae8cb8856f0f641ee83e3074e0eac67b8b491f81065602f87390e7620143fa87510f2a0f740b5c1e5001a023c00783ab033e0d74257400d801a1c640068705148205ac22082f10c060e4c34f861b25aa0e920b5c7890e0600340b58f73234e4a520b5ce8b0d06065415b87031f0e05ac8f492ee9d171e2400684411ee6332e7c182f50e0a0e4c38192c08f13290415b8ccb0f12128c2424ccb8e06003452085bd0a0a332c7c1847f0f32023c0c88f3925563b5c083832b258d05ae79d8195001a1c0c52085bd0a0a0adc047805f1f0e146476c8f8d020e078c0b58e7d819e4acc0a84ccb9482128c0ca8441196b0bd434e869f15273e443594441856e3d8a0caca41056e065422087888887033c39b873b10061fd4394879500ea001c1ee444187b21c0c00685b90b7a1b2c36a82f30d3a1a7c30d8e7d0d6506560ca8a41001a023c02f84431f06122466687990f2a1fd439d8441019d110e5208195056e3a2c1ec86d30d961a7434f86350d523dca220c1dd05c10656381800d148216e42df85bd0a0a0adc02f8405032a1e241798cb4832b101423d8703001a29042dc85bf0b7a141415b808f00be3ccc7c18799088606540678a930881110e36583d90da618e42218cca9e67101402f8e8b196939f62e98526996b11ec34e869f0d4217fc65a4ccd89120f6438185bd0a0a16e402f8ccd074e0eac67b8b4911a60f8a67bc70319eb026c2254ccfa4e6038a666c4890e0616f428285b900be0f741f284090c0e3cca665c48919ea32d61f191b70961110624483d90e061cdc39d88030fea1e943ca84ab07ba0f8c22683a708822d22520c00d09363dac00684911ee60adc006849f0f12003424f84910d5e3e0c52082e3092e126c23b808f00be1b4c36587050c723dbc3338a93019e065465a8cfd0d1233ea549c73b0fea1e5422180c29483003424f82b71526003424f84910d5e3e0c24b849b08ee1b4c3658639148206542218cb58e0a33d467b4a418f323d4a15bc00d056e1c6607680ef05c31c0c78791a71ee50ade15b82e10e31268e251847f24a6121617984848e331c0c38c42e185c2003415b8ccf08f610ca242cf3f0d3910ce04d8703092e112c1d7835d1ee61c7c8d387070322075c3828f671d0e3c3c1ff8a4085c31c0c00682b7092e16e42de85050136112c1d783a7088e11348f48ccf05c20794047805f019e1cdc39d88030fea1e943ca8f6b00be39f41ee840907fe3e742e98f98856f0adc7b7442985e649b215bc00d199e0adc15c870308ee16e41ae8705090a11e4214842d199a268c7c182f30865268e38184770b7216f41bb87030dae1b2c3828f6b0a320cf47788cb3074608448d389a31dc605ac7e244338d3a1a7c25c8fad0c321aca15cc4811edd0ade66782e103ca0034047805f0e06033c39c873b100a1fd43a8876d0f3e1d1c15b82b908663ea424d8edf0b7a041c282851902a205ac7de42b9856e333c170808f03ca017c067873b0fea1d1c00687031e9216f42828cb519963d0415c83851dbd332e1799314996b1c0c7a485bd0a0a017c7dc8eed0a32041c0a8816b1fad0ae6381800d1e9216e42df85bd0a0a333c170808f03ca017c067873b0fea1d1c39c88050eda1cdc40187a506ba1c147a08225057210ac1c28eed1eaa1a6435091cb1dc61aa425c8ccb196a190c7bf4f5580be17fc92e828f25f10e160f2808f07093d2624d849f1f71234e20484051f7a174c7dd42b7999e0b8404781e500be033c39c88050ea21db43cf82b71ede10ce1ae82e103ca023c21942b791a60adc7b74f3f8d3e186c35942b7999e0b8404781e500be033c39d87f50f2a1ce4402876d0ea200343819305056e038417985bd0b7214141ee8409080a3cfa469cf6f199e0b8404781e500be033c39d87f50f2a1ce4402876d0ea21cdc40187a506ba0aac1bb800d0e064c147aa8e8d1e9216f42dc82f70a0a0f741f2840b081217fc34c8f730ba61aa47ea42b780d2333c170808f03ca017c067873b0fea1e5439c88050eda1d4439b88030f4a) (ReplayFast.packedGroup 6 0x112422682b7033e4c0c04880cf0e6e200c39887a5095a12ac2df85c51e7e0abc05584370d0a3c7c9488e98886f1c0c70f85a11bd10ade03783d90d961b4c31c872f00be3f647af8f4b1dd23af40488607044a09ae196815d0d1a32920cfc72f080a03bc006808300be067c10f8091019e1cdc39d88030fea1e943ca84ab0e3a1674776826b1e99087e7b086071e69067e1ec86cb0da618e439780ef00be087c048819e843f3d8479a8ed30e1a0cb4652419f819e1cdc39d88030fea1e943ca8692832f1b5c36583370505055e93f872880e3025c03840c3801a1c0c3828efd1eb201c692481b080df07a40f68ee8803f017c049872301850036381800d003e0394077806f261e3dcc04a871f1ede06547c1839102ae3dac247819f1ea2199c0388b22832b0bd42498cce80df007c07780ed001a065c03782e11d1e3dea038c0711af501be006801f01de065c7b980ed0e064c3c1708f631f063d4404a8f7b1d3e1c340ca89251ed6123c10f91af1ece0fd46be8e1900de10541e389f31eee15546e8421f8e06007c7b181971f0603bc07682e11ef61c340068f73261e02547a88e9f032a3dac10f8b25091e3c3c07286d30d9618c432a84c9098a35f42ee84671eee10547b3421f803e003438180711af9065e0068f63056e087c249801f01de065c7b1835d0e0a003438180e5261e025446880e305e63b9a10fc01f007703bc7b9401f80760ac410f803b0d060bd400f8fa3199610d67b784831ef5007e00f8f72843f00ec10f82b085733b9c15bc39f0865087e01d8477003e3dcc10f82f3262a3e8c15c421f9ec6007c7b9821f0076003438186d70d960adc01a84831ef6469c1d1833d086732546a042b78076007c24084871ede10cc7bd421f8076087c158cbab1f05087e01d8f5108ee4c8c6758cfe832f3dcc7a882ef032d042e9648f4c8077007c00687031ee600ec0858f830c060e4479c81571ed600d4247819f1ea2199c1458b22833f0bb40cb41578c063ce41c88f830e061b4c365870507b2181c31c8e1b19be2c8414381570556199c1578f6f17221c7c16b41579ea20bb492c410b8076007c7b9808f00be1c14341849325b60bd47bf8197072e1a7c7a883250bfe042c98a8f3919960a3c16f8f7b03ce3a2a085c2f51f463dbc249869f0bfe4b6c7bf805f08160eac1ef8ed70f22200c0b482950e5201ea01dc01f1ee60034047805f1ec607940858f8305d2033c39c873b0e7a1cfc40287f50fce1f2c3a8876d0f3e1d1c3e487e900763dac01a81571de610dc7a84157891e01ac7b18f8305d207940068f39056e3dec74784af0e1a3d4428285a9032e16fc06a91ab0d421a442ff83f480773d8c0f2808f00be042c7c182e9019e1cec3fa8795003e003401d8f831ee606542488ccc80773bcc01d410b803e3dcc249800d0e061c140858f6b006a33ac7a88ef90e31042e7b181e5003e3dcc1ec931f0077055c7a8401f801a1c0c36b86cb0e0a128c00f847708f611fc23c847d24a6268c65a810b23d23e247a1803b19b5042e23f847b08f2494c23b800d0e061c147c38fa90136112c9918f51075e0d747ca8411197100ee19e8edf06ba0cb462540358e062e9200fc01f006a00ec3018f831ed61e6425186af011e064402f8f3902164aac067410b80be1c1439c873b100a1fd43cf876502163d4404c82ed05960e5c92c821f064a0a1c132410b8e0647a47b7800d011e199c21a8e21094e35ea01dc4a3006a1abc00f800d011e017c3818f631ed63e0c01d81e505d2026474f80cf1e721cec3fa8747033e0adc7bd870d02160ac215bc7030b7a14147c542b183ca023c02f82e9019e1cfc3e587e90e7a1f9c3e4800d0e1a16a434884a90f11067e04c8e9f1e720aac17481e5001a023c02f87030e0a038424d82cb24b23dec10f82870e1a4974085ce230d0a389201ac01f094600d4084cf6b093a32d201ac01f09461a0c006808f00be1c0c3828f631ed607948f4849d19d63dbc2148f511df23ce467c822519c233947aa80cf0cd21a6466f87390d661bbc402863b0c121d443ee819f100e042c08487ee803f128c00687030da61b2c1ec80350d5e007c3018f830c721c5479c8607257e386a00fc4a3006a1abc006801f1de600ea00fc035003e0034047805f1e760ac406781e51ec50ac6381873b0fea1e5415b85050b7a06561ec86cb0da618e43818f631e723e0c7bd870d0c0e387a01ac01f080a0f64251800d0e06121401a82f525a62bcc1458f38806b128c00f84850e0600d40f28f2b0b7a16e428285bf1e6500d601a8157811e017c95280cf0e7220143a882ab001a3be40cf81071dad00d67b18f5126460bbc66d81951ef5007e251800d003e3bcc01a86030d5e00ee38187051df23e0c6708ce50d0e338a01ac49f0e86126424f801f1de6038420283d9001a017c38186cb0e0a1b5401a8397064a14ac01d815702d637ac1588cd682af1014047805f019e1cec3fa87950e8e055c0b5cf531ef500ee1ec8f5f1eb23b4c1d58aa30a1e1d343cd83dc806b126424f801f01ae038406f80db080a0034047805f00764a9406787370e7205ac40188050bfe1ca43d287510d3600d435084b1095a11342208fbf1f1e11441ae8e95033a06cc05f44418e761fd43ca8405001a017c3818ed91f120eac7a483dc80773edc00fc40507b2003438186d30d96)) (q (ReplayFast.packedGroup 6 0xd5492d4109893e1c0c2de850519f23dcc743847901d60e1476b40c99ef615a415c40c38ad23dea048c0ab00ce33e43838703012203cc02480c3093e16e42de85e70aae0212061c0f300c607940478f5106ba08940618739100a1d443b682b3059a4a640d9819d0332041c98840c39ee611e406780f11e1d024636b86cb067a0242055c0031cb90246383870508e2075c055835d0106030c1968f451e12024474040c38e0a3b2c77180911ce902ae7ad8f0b1e6a3a0c7698451036e0cb451b4091836e114452140838e061c146278c4b08563122037c49101c500d62878da0803f3c04054400d864e0ca47684003801a00d40378002801b00d40018603003e025c178806924f21c141c983a5040e038c24f800d1dae07ac7bd401f806a3bcc006870323724abc00f8436806b000c38187050156026c23e81b1005e112c0709296801b000c006803500df01bc3014035801a026c381870508fa06c4017844b01c200d2006c10b000602ac38282f107263bcc048847d012e49e473b81b30c060e949488207032a3b5c0648003001a020c7558f511d0e04247b9803902ba0ab42028eee8123000c055870505e20e4c034805f0e0611f404b9279036204041d2820701c611dc0b580cf0122024c061416b80061c141788397064a017c39d87f50e8e494476b410b890611f2055c00d0106000c01a82ed05ea00ea01ad2970007000c7b1401f893e469c24240038006007c779806f084e00d438191e901361b2c38286d508fa49e40d8802f021a112c224848d092e14ac0d9800d01063dec76b816b1d563d447c18f730e1a4bfc01c815d012210141578eef171602ec743406f80d212641798f2f0909007e0018427006a000c00f870323d2026c36b86cb0e0a1b5423e81b1067a00bc22580ab091a125c7718f451f9a3f24295832d0e1a143c647401f801a126467b802f24823bda001c003003e3bcc006803b0105007e216801f006a000c79d847d0562024c3818705012e06c408681010906017c067873b0fea1d1c02f8ed71d5609ac79c401f80060034041801f1de600ee7b78f510cce3e0a00fc3d9000611f400f806f096202ac15b401f80063cec23e87030e0a025c0d8810d020200b436b86cb067a120c1ec87250daa007c01d85bd0b72149c2ea85d30aae06b4220840511a63f347a280931e2900ee0018f3b08fa025c24187030e0a06c40168101021a007c1ec872500be042c067873b0fea1d1c0cb80031e7611f43818705012e06c4080848307b21c9401d410b8daa1b2c1ec852b0da618e40498fc11dbe3efc5a4850f123d00ee7b792831dae05ac04992c6803f1c1407082cb043d000e00687030e0a00ec00f800300d2121417984291df6025c93c81b101c604340854003800610b60f48ed6800700ec00f85a9012e49e424187030e0a06c4010810d0cd20bbc0808cf900be10d42de850500063cd47688ea51e8602440ae81510e921f9c39e842d019d000e01d8703003e16a404b870503620084017800307e23daa001c03b0e06007c2d4809709061c140d8810d19f2000a216c6d70d960cf400680830e0611e42168f730866469c1d14003a5063b5c75592f902ba0a3c00144359e7200ec00f85a9012e49e424187030e0a06c4010810d0cd20bbc080802f19f23dbc7b592831dae10d404992c70cca14141fb46698d3e1a740718a9302171c1c08546659ea210d41128f548b53003477e800d1df633ac77a86650105007e01d87070e061c1423e809724f206c4010810d003e121417980e3021703f407b81da803f00ec1ec847d0962120c36b86cb067a007c177810b1edd12c638186cb0daa07a40f0806f1d9616f42dc84af8baa149a241c0ed15524c3a085c3ab0902024c67c87030e0a025c0d8810d0202017c06787390e7620143fa87170e8e3d4408581979da23a9496292d682171c0c382809703620434080805f044a004c01c8eaa803f1c0c3828097036204340178019004249e41ec86d30d961b5434f869d01c617fc31a80e50d52007c2de85b90a4e21cc104855707aa06b49838440803f33e40378f6f0902007c7b9403b893a3dac38280e101b61c0c23e81b1005a0b2c0cf810d093e01bc24980df0076065c2ff810a833f4a947a8410b82163dca01dc4931ee63dbc1d5847719f2127c03784930076017c38280e101b61c0c23e81b1005a0b2c080810d033e0244067873b0fea1e54202816b07b911f60068ef688831c144c889c906fe267a21bc00d1e050ade07080db001a020c381870509223a3424b8eff1f7606c4333802d05963d6a10fc477001a020c02f819f0122033c39d87f50e8e087c3338f431dbe09ac759421f80be3bb4762826b1e99067e23b80e101b6017c03680c31e6a3b4c049832d019e4acc72c410b880a03bc23b80e101b6017c00f80c31dbe3acc048803902ba393a055c70501c2036c38181b1005a0b2c0868101001a020c36b86cb067a02ac24b810b03d23bb476f86671da5042e39780ef08ee0034041805f033e087c04880cf0e761fd43a3810b00be181c7768ec504d70cb4965419f87b21b2c369863901de11dc07080db00be007c7e08f4301863b7c7598225012209aa055c6d70d960cf41ec86d30c721c1407080db0e0606c401682cb0e5e0434080802f24f206cc20280ef094611dc006808300be1b5403784a10a56) (q (ReplayFast.packedGroup 6 0x1464132473780620f4a397c4f707a91c968ea825a8e471cac03b472187520f7a38fc767088a0d6a38ec2f5072910be195843324de10ba38dc2f501c51c6694f842e8e2f03cc0434715875a0f52383c17300e5042e026810a8d7f03f410b46938b1e086a1d9c3b307621b7a348c07324d610ba234c4690e151a3628085c88d0303f4261433b809a4a3a199c3330da20cea0cbc01d032d007e046801e8cd3012c9474529826a14a2332c63b23c9198e2cb91ea8b531c148f7419583be0652218c08d1d210ad616f82b487cb106c8f0407780be01da039c05f00e501e602f807880eb017c03a407b80be01ea054c08d0151066e047819a87c301941f043df80ca0f7a052c08d01490f7603283dc87c701941f2426780ca0f8a031c06304cd09a6031826882a301840a8415380c2054a0aac06102a9053e030814e8127024c21840a7811a029a2c1c7fd0fe116063fe87b88aff201c3aa40138fea004a2bec803260115ee3c687848a071e343ba45018faa1f4a27fc7d50f8913f63ea87ba89f71f543d944b18faa1d62241c7eb0fc511f63f587de88971fac3ce44498fd61f6a21ac80b086906663c58198888b1f9c3bc44418fce1d7a21bc7f30d7d10d63f686be83331f9434040138e36004a076c0ed00be0662219c063148110be0838061252510b60798049251510a604c91fa8587026416143f780d6468a1fac0fb23550fce07e91be8183025406043218dc60c8213dc06904f50fc604d844487df026c224428380d20a0a13fc06904fd09f6034827c8597026416542c581320b12164c09905910dc63828370870b1b8427e43838e0615f21b9c7030afd0dbe381858086bb1c0c2bd432380d60fc205fc095017d02f604a80bc863f1b84281431d8dc213fa170c6e109f50b463708500858f1b8c18f42b98dc60c8a15bc70506e50ace382836e8563025c8c741ab812e06aa0d4c09703510ab63818582850301ac1f9426b80d60fd2132c06b07dd089637191d8843f0ed48e941e581f61d120dac04f239106c6034918a8007000c73341af8006394a0d6c0031c95067e0018e6c833b0124079928e83331d7403941978062096a084c5dd099104062ea8216819f01ac1fb40c38b7216ec26e858081230a2c80f40838b422e0a020c78b0f4500ee39888030e9d00367b78f6300820e7c041929103221b5c36583370f7e00347798ed7015603e43818705012e06c4010870700760ca417980cf01c6124c238400d8082064436b86cb066e1efc1cf808301561c0c38280970362006493c92910e0e1b5400680cf08e211cc8d391c7032e14941028c691eed020e7b18199050a01040558083052e3b5c9208101021a07a47878f251d560ca4061408380821b5c3658337073e0664055809103221efc0418109012e1c1c36187030dae1c1493c81b1005a04340ed831f0176096a0ccc0ab0082042403380970e0e1c0c38292790362043492181da81230e8c36b86cb067a024c142819105a210cc217809119f23b5c04b87030e0a06c4080810d03323c247828ea1065a0884022826500261c843b441998e061c1404b81b1021a07a467c80911e723aac7929283044249c40cac10302b6053a0b5c02f00320f52067c0cf0865020e0418432810f019c04341098096025c38387030e0a06ba061c39b254d020e21580c30652020a067c42b0107020c62940c39da23b2c1cd832718a5024603080631da1010677b8f63008207bc0488ef30e0604241ae80c301560a6c14b839f1ede033c8d386b302d61c147bf803b1f060b843538cfa82d70bcc96a40cf8dae1b0c18e835d1ef615a406740c38082024477986d70d960e7c19b819505e601a436b86cb066e10cc140861b25aa030c7b741099f6e0242067c7030e0a32bc1a78bc680833d8c7b783a301223bcc36b86cb00820cdc0ca4085844e095a020c09101560794779819f255a01a4179819902d6124c34e81091ea20d740d691a9052e0b540ce81b5010a010478780e91d0d021607d80cf010906d62408f6a833b01947b540cf81f61c1c38186cb0daa025494c80c103aa12e40c0819c8083033c39b88030e623c3c7928e87036e010416780a4835b1c1c3818705009601243b0804f036a11cc5228a490856290a084c2f3092603ec779806902120254071416b81220bcc1d18ef300d2121406d849f02d604220cec5270b6d066624e842881233bdc0488f62832f013c8d240c985de1a7a048cf6f01223e0c1cf86d70d960cd406486631de1020e041837b18f90656382803b1df2499a064c66325ed02467b7809101320bbc38282c7059608a416d819501ea008c071849f019106567b7809101320bbc38282c7059608a416d80230006065424f80e301e639720cac3a302d7000c38387030e0a39747878f7b01e615a407184930bc63dcc2e28d3b19ba0dec708409181223dba085c0f9251d0246048810b0e06469c064410b812203241d184930e0616e40858f5106ba174c7878f7705720e6c2498705196610ac656846709723d9c34c8cab08260fec97c410b8e0e075c7a8835d0e0a3c3c74381b7073628fa084c70703ae3d441ae87030e0a3c3c7438f7b036e15a452240919e7202ac38180910192127c2dc81091ea2042c02480f900ce4a641028084821708941ae806319f2079404782cd05661dbc3b687f5100a0c9c3b287870706) (ReplayFast.packedGroup 6 0xeac049410783c6041a7a8c3170bf93d360f781849e9716243c44f4980d63d242028411212d3d2603580671fde0fe47f64f3980ce3ce27a2c5930f113cfe012801507a923d6035806711ea45d420e903691eb10142019048906306340c581312381153606f806b0b763cfc2dc453f906214fc48b854d11e114fe29d853f11e920c641888290a6e20ba7a1c06b09aa149a7a0c06b00ce410c7ff850b206d3cfe26e85269e7705b47fa4f399e723cec0b881651fcd3cee79c80671fea057c7f44f3982ee05cc0b4907a9e6b13d43854efb8e261a363468812902f3bec40b4f3386120cf2797c5870e153cae41a882907b620ba39ec5970289079e034923083731cb43cb840507ba001c03a41058db21b7411c403b81d6079c0dc85690e7a00ec0824f2585ce018a391c7230f4d3c7e8eb83229ccf187c7334f1581ae035434f419b83c20e6c93d4105820a06e40cd45758aea48fa787c23304f51d663ac80bc838f03d40e380bc9e17137c784c3bd0dbd3c162c4843b0f3d3c0e10984bb0bc53c06338866f1b6d3bfe0eb87b9021a48fa77eccff01c536ee6dd867b1c6d082625d82091dcd251e77e8eff128e047c5334eff823604844ed4efd930a28bc08e8c0c902f205c4158121103d3bee77d883f023e212a77dc11d0236224a77cc7050e153bd637487009de31354777c6fb0dbd3bb626c83d29dd31bec7714ee78b22178a771c4dd06ba2f1c2954edf8dce1c0276cc6fb0a4115ae2cf856a9daf02ec16b4ed38ab22e92768c2b91d9705f41d24ec58cce445a1d0c21107413af608e85349d67162444a4eab9d56416c22790569d57114422990c89083163c420489581360254015801711293a9e21b84fb09d910ae21591889d4b165c2384e958d061c4244ac3d508e520b604a8097105921362c68553147d210604d8095097211c2416c5910416075a410c09b012e161c74a48199032210441081211059210608e811b1129206640c8841023e2132750c6b709dd14d6267853509dd3a7e90084ee9d33140c3da4769812a009c00b80970ed2074a74ac4d706dd3a4601b80729277184436f4931812a026416b4881812a026416b8881110a19f449848818cde19cc4404935926a19d4337893a926b24c433689349d1f092c16c4e8d899211c2745c59f0ad93a1e04d809709ba0dba741c03700ea3a742184e8184060e8273ec72709dd39de5888b01078a2bba73ac4d505c21494293849b235908d611a82370dbd39b68c485390b3a022c3e785ca9ccf089c14c827c820f041c6bd4e5d826a0ae272cce590b82171c87c4e59a2ca171487b4e5386d606a2728c49d04d5393e0178d3b231a0512725d02505164452711c0f9009a4a2a70fc64b0c8e364270ec63f0c8618f46c5480990121fda405c4dd1015386e6d080e3012e0dd2708c451089e41326f5c5eb0bde32723d9c7b307b937a603585228f8b11ec20287c504cd374602b8148814b3a740524da181320bb40714d7b80c239f26a0c05b006534ee2f886f90dbd33fe05982d699f3126c1354bc7892a2f1a675c1df25720552672c38906120aca671c5970176076a670cce10ca2191c55d4ce1957e193461b4cdf86ee394266ec2110749336e267852f09dd332e2678cca99af133c29785a1243213ba667c52f0b424bc4666c5cb0a02204a665c52f25e213bc65ac7af101d32be09882c6995b19343804cab82720b1a652c58d0e1532562c682e0991f13741c1414d821a06a20a3c14d0032051a63ec37725e1313e2bf87ce9897162c3854c4989ae0b825e3c3b506450f5e02c83d287a30f4400e83d69757167c2e54ba58b0e135c1c24b9186060dd22b9c5a30ae52e0e3d684ec9693135c1684b2586f60d8a590c7030e152aa618183208fe302ec3f84aa386060b1a549c6830e1d292637d852a948b0c044d14a4189aa0c7251fc4d5070928de180832093471bec19b499f8b360e0a48fc7af0efd234e2c5880a91a31f3c2e448738df61554292480b834a0e0a2b7c59f0add201e2688805a43a1f02401c2ed07251ff612587648feb04f416847f38a8a13bc276811907821fc60ed847503de128c2e747ef89ae0d723f6c6c10e15082610480e28fd704fc19047e982660e123f3c12103811f961b2877b0ea51f8e17d8364837f07dc0df47df9ca2172a3eec491097e038a2b8c4d10ae11f6e176836b072d1f5604a80f501c51f4e2c4836e8f97015405f47c9888e33d41d791c28ebf03f43af47c582ae01da3dfc2e920d11eee07e806e832b00fc03080e90f76065494f87308f7706ec05247b98b22076a3d9c15700e91e963d29143082a44e23d2c3ff081244f23d1c049017d1e7e2d984dd06b91e7606b80d50d391e66089830303511e5626e85850b5a0d723c8c10d038a06a23c6c25504ae0c1416340a981d6010c22b80a88f1706a493b811506b91cbe02c872e8c4f1b2438546218c42189c36f47898dc61c2a3c3c59324711e162ca870a8ef30ee41db86de8eeb073c385476f8b1e11b2219c28b08651db624783228ed305242ca81d68ecf127419147658602479a3b0c5910e151d7e2eb821a8ebb0e4c1ca830906e91d668cf80c08eab05140a6810f23cd1d461d483dc8e9f0134043474987660f523a3c3ad04c91d0e17a91ce8e7f0e34071471f8e3e10ca1afc2fb06bd1cf622b80a68e77123c2614739875a))))) (q (q (q (ReplayFast.packedGroup 6 0x394c2bc8703073e086c1968545210e1c0c3858a2b04ca156c7cd8eb71d263ebc7a38fcf1dca3c6408f80650752121c0094a2b8a560b6c114825905963edc844432d85563fa483d821b210e064438585450d920cf419681f7146a28ac5178a2d17870dec1e38f84865b1b247898f111d923c1c1968bc30bf22eea844c2ef0d59421e11782eb0595421633a8d489cdf3d7433a8a82803f39bc74d8061003d420600c81a8a0f70354165802d035141a6086814aa0af0d145df504d86661bf2824cbe1068a2f0281dc1c10b1211d421e83d49cff277433789468ca306142af436d8cda352a021c1c10b1210ec21e870301360b340d3836d06d60afc3858043122200cc50880fd097a0b6c02b824d0cbe3df46708ea91cfe3a1478681bb0ca1284623a805b05b51946508865114d539fe0908e7f1ebb19b4744c66f150939fe541864b14bd010e360844d002a01a40a5833d1eba116c7b3877300d601a4033805d1cfe007c09083411085007e75d8ead1d5e3a8c7588e4903da010c172848701ce007a73fc0691d1239bc7398e7f02420cb44214f5d9eba11d281cc1210ee70d0445a41c18b1210ec21e809d08c2117c05c80b30ee6070280fc66d0cde38aa0e0c09b0e061c2c3f28911124e0704494cdd30cde37520e0c1910556070449481210cde29ea494c14d1d51070653f81c119d1249e616866f185d244615e80e28fcb249c33789288ee702743b989111f7a026c729819105560e7c3f28ff50d5e0bbc165802301c51f9666a8a691a4e0bec3f281be9ca70bb4729802101c53fd6336866f1bb93fce6f18fc98cea376a7decc0d0cde303a488c09b034e0afc0198839922219bc48545c5a10e429c2e290aa8fcf25dc1a289748ee702740c882ab1f7a20e40168021034e04341658da105de0bac1cf821b0b821dcc3f3866d0cde1abc54247e7950619d43578a8e8ee704843f387570ea61dcc3d7877b09de13c435e831906ca17ec1998fc9067e313241cc14b10713f266588a4f0383048417d87e5038120e6381870b1f9220e40d44fe38682318249cc34f1a9120e604d8838926724e4336866f126524e6497867512713f56177869c9f93394c1cf4839857e00cc10d88390b823efe7ea8fc29f7b1c0c7de802d034e0b2c1778fe28b8314b47df85c10b8e396427590889f7f3f248af85c321e92f0e59286e70dda1b9419e8bc29f7b3ef47df8fe2964b3fa438087f90efa3fbc3378bc9164a30e27f7cbcb164a310a7f4cbdf0cde2f6a7f3c88b068a221a7f1c6af1f813f6676f8fd7868a2f0a7eacf190b8a3f3a7dfce531f7e3f361cf821a9f7f0bbc04d870b1f7e3c4c2e28f9e9f7b026c7de81a9057a3efe7df80e29f9313ac85485c321093f067e08fc5986a19b461b4fc18cea19bc6204fbf91360f1c4474fbd9f2e1c2a7b3c89b0cde228a77fc5911dfd1d6638287588a2b1bac28a41b981de06e2759c8211d651f1607787c49ceb155473a466981f619a2383c0390e0d3d8e7b18f669de31b847784e1f8c7a387a2b9c4d30ae53ece2c58fb2814f213405341e38b2e078a405c58b101510c607384309f770374012870301be33d4034929700191c5e02487169f73016c1e94fb78caa0c8a7d9c1a506e51ece0d2874b87061b741ba4739893e0bbc071444389361ce213fc20b1dcd09a6016801904b10006221800100161eca0a7c22704fd031e36d8634818b0cac0b4828b020600e4063814f01960314134926900e5031e01c828b0e96476c930872d04d2031c3834fad8dba0ce2780c30306e10f861d483e09d3f015c0a54515899e14542998e9e9b7f3c046df86770cea36d26dfcf011c7619ec6df4f018cda3c0228ac533099e14526c9c58d0709363e0ba8fe6870f1e5c1c38d928f2f1a243438d8e8ccb1e5c3324f619ec22f3c7d4c35313493d861a7835712f10f963cb904107ca411252dcbef1ad2048452d47979ec21e5a7d3c355160d3e8e37d83389f3b193c3288af69f330f241e38aec8aeb38746c340a5806e029208ac1150ae91e8e07987a29f2b16147c8c4d7070528662f9803294171b9c8c9870e88530eb41fb424386ea0e5a120c6190ecd08fe1178428814b039c0528072847b090c11e8a190482288a11ec23d047e28ba121ca09142a090c505469b844e0a0a34cc69901c21a6a7c7c0550179245e7f981692101242648b89090a72241a48bc5450a66245a792c6071e493e362cb81da9f17164c1684f898d8e1b042954f8789a213b25c1c4d1170520e603586c70dc21b04295855a8e6b219c41c812110b509860f785ce814f01ac29180df174a16e201fc5590429004e01f808d0206077c05380e90e6a1cc495b80130afa09840a74f8383d6143c0a84f7f9df206a2349c0d30b2e1a4a7bdc58908e1029e0dd80e9014d011e2ca8a3e8077011c01d4f7780d601a437b86349ee7008400a814b0ab2050a393c7270e013dbe36e86d10a553dae203841320513d9e7b39159083e456a7b3c415082e45ca7b1c3ff081610248b34f6188121014205917c9ceb1bec73a4f5fa0720fec8184f5d804a00547adc6e107a93d6681d84531fc51e5e3cb841b083a45ca3cbd16b083e45b2004c797247a476c958800902a13d5e321864b12591d8e36c86cd0a4d18de371919e8b5716ac3b146338c6e1b343194f5580160f8a7a9c6e70e1d078e05d84748127) (ReplayFast.packedGroup 6 0x34fc4f887c3873e0e94106834b1b4115ee24c82ef23a90d963518001210e0aac2138fbd1fde19bc5e48c25145e30e40c985710f861f1c241857b0cd60d8c1b292df18660ddc17c8bbb0df20cd27f7cbcb184e28c48ec81930f8e15ec7f7836325ca3fa28eccbcb184e28c40c98570a3ab0b2c0188cf4a3a71b9c2cf91f91ad5473e1a78d3ea39715142a38d80a37718fc77a4d838a8a151c6c151a38c9e1c02853c63b1dbd3ebe344863f248d3a261be8bbe9cdf1af427747bd81fa1322388c34517711a8e48882bd000247a421387ab1d12163c382919b0e161b2436086c51f821a8c3368ff505563d74090866f0e2238fc70b84d109de1ec427d8483100219ac76f8e370c7618ba3d5c4990d391c4629685330a42394a351cff323363ebc737919b024246e40e086e709a219d485384ef0f5613ec8c887bd100215c476f81910d460dc41bb8710a14f14b429985211bf53ebe71091a309a23ebc27787ab0f7a15c40c8834f06820dc46a98389194d3ebe29685330a42381a744cfc11f5e3fd480f866d1d12048433785451c7e46ec70b4faf9fe63ebc8e591cf14f22a448538a82a39f048433a8e15100a38f28e5ce471c42468c402c56b09a2151440250a78dce151432390a6a37f150c8ddc8070ad546e633a8e14a36f1bbc344870ea35719bc61251a98cde30e28d2c3c717e50d366aa834d140d468e54781211bc53646343868b1b212536090811f129930f6343868b187924461a58910a32714e42a58d64a14f1c0426890a68ad713442b5518f89a215ac2a2918ba40a3b7a8c4c4ed0a220fe42e4466589c21b7a1f2c66507c9445e26891170ae145d68c892f0a2bf309c6178c4309a215142b59117a40e13b287cc4e1149143de3459246964b016c1ea4911857e000467a801d004a026c592891104b142a62ad818a9223244425e86af0d6619540644b25800233d401282bd01362c9416d50a7a40a15aa84bc34f1a4d42161a38ae6a10319bc6924fe38cde350a7eac4b90f913ab63378c2c877b0af4382809b069633d401283bb077a0ebc7568f470e12117435786b3073e0d9c36f861701913d1e99384749d5b0d2c04d8b258166038a1a5c4b5057712643574001813610f42c4800101762c947f18f470576068c1a58fd484130bb41048da086973a6c04d80bb05b608a4756824d2102421433a834b165942066a9834b166541ee67d867519dd40ee2a284f0857707641c184e505753f565928fc09e8f3f8c05d9287073d2f0e01180dd05950aee7a382bb17863ab27a3d2e905952f0e02b82da964b02ec21e809b1fc62f0c0d18b2525d20b2c75682ed05b609341cf8a2b9e8e3ef43378a2b1e0d3d1e6078d2706962c4a5e1c5891fa92c9604d843d1fc602ec2c48703055606440d192e905963ab417682db00ae093402d81e309720e7c3858bc320762c925e1cf471fd2310c5e58bf3178630d281dc66f20761f8c3c1850120f6425281dc34f19613d1e0f184a319c607bc81d80430fc63d1c83dc5450fe140ee67e8cef19d22b5c2a286e7195a132c2e74b258cde30e4616854515762fbc373865316493f8e2c481a51fab46841c147e18fc219aa7e4c3db0c1119ae2f7868b0cd5171633785c49f0b16842e546618cc21c3a78ccedf0e021bac6104ea3878e47d2000c0011d453b0e27d88011dbd1e5e3cb8d949d77099431c4eb189461aba756c2cb01ba00ca751c58907062c863638b209d370d3c1b64e538cde19b46fe4e49869e3492508c34f1fc524ce1a78d3090730d3c6a647ed869e34d2172c339072907b60a5803300ce3ce478c4013868a2eea000c0131f0a000484090690e061624843843b2076026c83d8e531faa1c2c36486c1067a07b43378f5d0b8a0b940908ff48b8b19b471f41ed91c207040f682e502423f22172cebb1d5a1c3476141ed99f6329c6f1837f02423ab20e0ce3d0cea391a000c43b087a026c0008933057e069c2c48a108003425c38185890e160afc0d38f85087610f404d84b90bbe178c00080d301660704019400183de14b41b581910136244410a805d00ce01a40358f73107205642e287ed02423aec7568e9b1d463ac47248eb503da0b94243850f01de0ffc00050978e06162438586c10af210ec04d8f03122201ac295909712651f862c187e0a12f12e42ef85e3042215827c2cf851f8240ee25c81a9005a0b2c17786ae9f0b162421d843d0136069c15f8f671423244401984bb016628420e0c4bd1421010e1a78d448027004c0e08043013610ec83d8e530b1210f47c2845b124e4204834839f207619bc84ac34f1a8540ee6ea8a7f1c6638a46748d811a8a04841e3837b21293e168408f849f5f38a433a8e309f370d0464b4f8587aa11d2675c06119d518163028a0a9e8f1dec3e64f19830a207a789c35116213c461a88ae686db19bc1b64a2b86962c42474c34712e923865418675151d215e1a0835306a2254a3f6c12109e248340de45c590a219bc42b41e580ce061c40b85c4803f238433788e8802707042bc8589087610f4381809b089a010c840903b08b6004c3f6907b1ca64204834839f04363ef426490870e060b343858a2b04ca156c16d822905960bbc35681e5003e061c73f4f079a4a19bc69340138086420481d845b087607042c4843d0e0611343f68012865b0d0462e4013a0f6132484090690136)) (q (ReplayFast.packedGroup 6 0x30d43d9c67b18051d5e1da849507e11d2e337867114c51946338866f180115e63638ef888c7162400087b303c90b9652783c71495079600081e504571c1416b834b08c61c2c67a86c9005e07b60d5837483cb00042c4843b0136335417281ed176e026c000843b0b121d2c66a82e50af208ac00a806b01ba41a416b845f0fca19441598395149215140f246518b121c1431341e5a382019c32881e48457026c000843b0b121d2c0d3843d04550b9625c8ef90d921b04159875700d20374172475788c23bf20f6c589000233543a5843d0136339c0f685c18cde3032115cefd19d20b5416b822b08be0acc230c2f50d5d07b604d8001087a16243a58cd519ce3ab42c4800119aa1d2c0d3843d013611840118015238207b2230c001013610f421d85890e96069c66a8cfd0566339c0c88efd05aa0b5c06a82f5071e3a7c04e846108be086c35885c10c763fa43ab81bf0cde28ba3abc7570ff63f6267ec30f06123f9c674c03301720b5a673cc2f1886303c61a8a3117be1b9c2a288a30322069c16a82d7013a02e40df80330eae09143fd8cad157933562c4843b0e0a026c3858cff0d920b5416b82b308be02e41c586af0d66038c34f80230caa0962595c6530c862caa669c6f70c7131660fb91049793164c3708ef89513026c8c682e1070a0ebc0958032948f0d041a88ad0940f0d4456749dd8c8e192c5fa494999ea123423a47f58a96153c4e047e383ee2522265c5cb09961c023e1c5a11bcd1a8e2c983cf0fe917161a08c9e8ae3152c29e8df28963342c1a28c6c86cb415c5ef41c1868222b2038cf67069e007a000c00123d20d942cb80bb038201c42b8923f03b2075c0f786a3040a05fc29184b11fea109c6ea8dcf1cda3722258d1e90176165c2b8923f03b2075c351817f0a4608141018fc1096202ec2cb8571247e076408c85c50cda19bc1b6901f1ca633c41bd8cca8d47374416d4571805a00bc16580e119e912c605d84b10ae23bfc1028a888ae3109c3e191ce896302ec258820b1dfd12c605d84270962277435180bb0a8a1f8c2b883530406281a4eece470fc638c2468c08b11a11a8e33a8e288adf0d644c64071800207041b28a4700e2120e5db8fbc80e300041b280bb03821a8c52380710ade120a491c34f06a22baa2b7c0bb084e248c4ee856e8f8f1a2c709448381761a8c0388427090646a43f18eac8d47165c7ea84b90bc6038410282cb003600b491f814903b101c60388a470176109c35187c3869e35543f18d448d471fcc3e34071948e02ec2cb842717be1a8c7ea87c301c201c2523c0bb0b2e0d2c16d8cf5250e00bc1d182031ba2244691f81d883830d940008911038115ee1a78353135115ce1a7834118a907062bd81c11d3615ca196c34f065924f61a08c588af7070415e8ff50fe6291c05d84270af619bc3368e2b0fc638fa2b8c4d10176165c67181d70232064427792070ae107062b9893d0382425a544c35319a507062b9893d057a02ec3f9809b084e2f240e0804306a6334c1028a891dcd334e1a789b283831f8c0e04cbf9a920d1464e4bc98ae6473c49ec2bd0fe6291c49e8de31b9e37948e98dd4927b02ec3f98a47084e12c45e4893d06a632fa3f9c0250fe532fe05d8597084e38a471889f70c8e080c0eb81910ae21f043fd91cb1dbd24f649e8a471c652f2626885450fc61f847238e3d2376191c72187010dca1bb41a88ca9166a0c241c492f29787137c019466b857a19aa4eec7e30cde0d4c1a785971a8626bc25c82050bc5248e33788388adf19bc491856e8cd72774335834b004a33d25dbc34f1e0d2a2624684bb01c5299e1a28bdc8f871f0c0eb4a478b2e026c1058f0325763b9a50acbd3068a2eca009c01317b51c463888bd893e30d145db49dd8136126467a8025075e4c9c0f148e18402052235ac6b50e011fce06f8cf48d47309c3518c0e8fc3165c3fc88010f5a14043f94573857a02ec7de8f67090615cc3378fc118721b9c3f0866a8fe30d5c4c247e389a2165c2b587c101161ebc3e787f28fc3109c34184991faa30b42b5859f09fe204c38745739ece0af461a85730cd63f023e1c2050f070d5c4c446a39886165c617915f0a8a15ac40283c1011604643e787f08cd702ec2cb809b0d5e0d2c22d8f468ae702ec21384990d3a3f548d2915e890746ac613436580021a8c155842706ca120c2b9866b0af51e0637b85208cd719bc3368ddd150a2f24678457b8cde19b470b457380021a8c1b284830ae6238424182ab084e41ec0c987e30f0613fc2b88ff28ae700043518365090612c68dc8e20890715ec84391e90556109c258866f0ae61f0c6698ddf14ce064c3f18781090619ac6ec86330caa3c4a3e1c4b1084e0aac33785730af6421c8f484d10f862a1c52382fb0fc22a04319865506a228523f0c5ef0dde1f823e1c427055619bc0908bc90af6109c67988052476339a2b9cbc30adf0d3c1a98d3d0f8627ba258c2ab084e27c45448cd51bca29a40c987e30f0612c427f85730ade37246ea858f0972178c2ef81ef0aae27740de4a8993e215ec84391e90556109c65f8a83152233a431d863d0c662a22674c6af097229fc8e5918b0ad532fe2138121179233f467786af069612e422d8cf519d232fc017801d0b3e0f1c0a5909c8faf1f5c2fe4bc9832615c490487e293e32f0c3e3c34f06a6) (q (ReplayFast.packedGroup 6 0x14e44bf51eba3d62f8a343c68714150ade1b882b701324a62954c09701320ada953c54f0a72152c4de476981a208743b452a583422e6294ed29d0a8215446b8529d937e14f44f25299861e0c440195295812e02540ec4949929211ca949c34111914a461a08353133527561a989d48d1b1a34387528b894a152c2e452878df24bca799c3891e6549f624984c8a4e70e2474052618b463d4a62dc341069e316a92cc6350c62127413252338b4214e4505518f8612463a8e9c38919ca1bec8e94ba78b4248ca5cecba70cf219d45ce52558dce1bb46544ba79c7619f45d351f7838a06aa8e7c353136531f68c88c7ca37f152c5f94d758a72152c6ba47c38b3e1f0a781c6e11e0546e60998562a31f474c1594fd78df217cc36f4f038b2a3be23f8c7f117b5261e1ab89869c930d5455a41ed861207b4086837497330dd41b882ed05892df67eb8be294f30d145d745c18b8229e40004b7386a6266253ccbc924a928961a083511599263e1a7834106a6263a231c34f08c524e625285c88fe71064209840722ad19ae2d18df08b83000437085871df10d362c384d7069913fe1a08c7689331b9c3748dbc88c70d4c4d743d78dee1b7a1a6c2e1174a0ebc1eb42e586922eb201fc5e3007e177a115c58709ae016c02b82d0800300041158ddb24e619f45be422b869a49641728463045600042e0849919ea00c401784ff07160bbc15982b70d921d2c0d544ff858a339427f45c188c61fcc04d86af091a12f41dec0e307160e7a115c66b077a08aa27fc3410cde320a1a6c66f0699109e8fb8ede869b000472482e58002170215dc349130908261a08ca0838f289433e8a82800346fc000842708c619441a682bb0ca213fc268865112720d4c0e3820916e5071e328893916e6163c2f185df038e14b424c86ab0c763b7c3fc87ad09da0d3c172820513650aee213846324c2194415d8446927328c4773827f0ad708143c18bde89ff309c53c827f239d0d366218a911dce09fc102834c884f00042319273084e2ea449c84ff1c5219f45cc44ff8dce15ac2cf8545231e13fc045863b10261f3c38791b90b9124e65c9867d1c29238649c8c348a87150c1e384ec8eb319bc470474b8e0a467a21bc67b180d0826328827f1e05000623184370ca200041044651891a49f2104cff50b1e178c66a81c78fe6026c67a87c9003a03d43ac81c7017a1b241ba820906e107965f183571319000621b91bf08c607940008447091a19c4337874b1dce0d4c10289ce83cb10dc3288001897200040f281e301760ebc59282d8968b1a2c377870e886f118c939925d212e109c3378436900b0d045a24437a50e10dc330c673172d10de26886e70ad6167c40284ff062a204c3308436a50f19cc5c75283871236d613a8db4a4f72aec1a38bba96ab19bc5aa419b81e2066a939c46319aa4984223466b8cd63b5a930c1e500023b5a8f5c355158146fe93091eb08c649cc0d991e102422ea45b98f03237e19f4213927aa37f38a470a8427237e362293ec4b9088d49ce8f5926124e6478293dcb93173246fc5b35273927249c61a7867d16ad2ea671e867d175149b633e8b3ca4c3118c0d981e524a9492633d8c349b8319ec6e051eba49206cc231925903ca47ac781926124b93c0e1a58f02a4d3151464b526786822d02930c1210cde109c3398b8f172e46fc5b1525d8cde19cc5d0525b81ea02f28f5d24924b206cc0f2866f23d507b618481eca4b3118c92accd5088d494e1a78ae49fab04744c64f0399ea00742c78fd51e0602f2928c6c10d8a18ba8eac58f23a949260d9865103ca425a3c0c52d0f01490e2d0870e8c131ffc23e8608a43b17bc3458fc8a4334864339867d1bb548665bd92098cde2df28c4c54b17cd13f628084fd09f61bc48c452058a8a29628c4c4cf0b4246228f7c30923771be419c507b89ba3b62470c673144502c605881d711c20762231d07b08c647948f792052376457e33e915ea37748142c4834f0cfa46ec5ab4e6f9cde0c62903c6fb0a49481677f8589069e46ec6a452018972178a8f7c46323ca47bc337867323f70d045a351ef8cde118c83d91e50b1246ec8f5c34f16ab19cc5aa51e5a12e478659e91d98cfa30d28eac4b90bbd474e11f8f32a37733941c48ef9047e1b0479950978cde425a8dcc4a30d061aaa8d5c34517b546a634186aea34b08442f0518b869e293a8afc34116953c261dd8f08a13b0f0c5f950978ce62cea74ac63b1d2a1aaa83dc46320d33fd45b9501f86120e241b84db58df23cca5b9cdb50cfa19ec5b94db5973a19fc6da4ff58ce219bc3398b709fe7014c05f4a15869e2fe22b9c57314293fbe31e8ef49fb30d445714e339c6635227dec0f7017d379e3378de69ecf192c5e74a118dd634e21b2ca1106c93d1e1a38aac9e230d3c7884f1385523c1e3d182da9dfb0d4456d4df386aa2ac266ac48d0575118e77e84631be63354337867b1d5a0d0463d4efd9be6335477e8ead1dff0d0464e4efd9be6335423186711d5a0d0463c4ead87120e7a74dcc010ce230d2744c34f1a3939b61a78d469c870d3c68d4df399aa118c7218df29ca714cc2a38d749c8719bc1a78e338cf634726f9ccd508c624e41a78de78ce2346a6f1cc350c962fca6e7c6f70c5d33f638283091a7533562318cd499d33a246214ce78cde2f7a66ac651176f) (ReplayFast.packedGroup 6 0x1514635532d8d664cb435653418df24cac36f533f869e2aba953c3ad26694a76953929ca67b0d4456f4cb78a9632da99dc0d507254ce637d8664a66f04a40194b5b96c215145ad5335860a0c1c019532b86164caa999c06901ba4ad2998cf150d5d4cbe37d9300a54b13749625223a54a488a996c49309854cae1868032a3d712442614fd98d3e1ac24dfc9bf1376153c6b349bf8a9215144df4e49869e3922738c4a50b9d0d8e1bd87131ce20d8a5eccfd917b124ae49589250b3a2482297c9130a5e2482491c92323d54ca626985a324454c9e2ca918d006604ac1c2531581763a92989c13105712f8e36e833483cb07944db835317c507961a781e4a31329242ad49ed98160d3c4f2d1890a8e151468449e393c627b42d189e493e727cc2ce89ea9c970d5c1aa8950851b392c14a828d2019043e08781110dbd4bce10080e283b3075c0bf81d8a5df165c23952c58b160d724aac35312a93f661a78fd897b32ae41aa8bd8a56b0e4c19952ad89ca0e0a702c6e91c092eb69628d2a95872b0c5d6521ba52622a28ffc38b01c5474698a91e6a39b15044ef47c9a39a1f2421c91d0a3f74c4c689496f92fa15445f3496b92de151c2a4896a92df2d6c2a8896ea3a7151c2a889d69ca719bc7298d6b0a7a37228afcd030a7a3482508c6f70c61263e76f8701069e28423f3c6e70dd6382a172c98f0fce0d5c1725097834a0dba80fc3ad05013f2625b84bf1c353ece153833b05413e36325864d0c8e2bf274ac3411671339637387f9101a3a543804c45869e31123a5d31723cd1a163428fc88b5f1a54357453581ae16f225dd2b5016206945cc91ff0046038c21d85af1f6512ce25d84b301c508de4fa85411be102c629a86611e0614d411b8ddb1c7a33943a58c9d0df602c470a87af186a0d3c8c783891a9102c618492f301611d2e29a82371c7a376c84b8535046e4bcc3a54ce58a6a08dc71e8ddb19ca38543d78c3506a60d3c7c689fc99cb339418482370a6a0694977901f11c1339629a82371c7a376c64e8ce5212f38543d7874a9f1b4b346a44ce5846e14d464e93070dba4bbc3a5c341186908de11b86c90e9508de781823696e714e4956432d8452486a11bc32d19ca474c29a8237212d0aee15d8b7317750aee1a082ba846f0cb4672823722bd33961968ce50a6a3e3484bc67323f6425a936c34118493e367c6915f8a6a32bc993926d22be0d243d789daa4db0d24500432d8a6a0cb4936853516aa19cc1ab8971069e489c84b52ad8a9e279a936c53500264ab429a80130a6a4bbc9368345264f320c64887af194149b66928d4d0f5e34f2196c3090606004e1968012a2bf32441a489ee8a6b14d4184866f22be14d4337830324d94c960f78870a4e70d041a9899497271bdc36f8a198be2286229ac535172619bc9928353068227dc9398c98a64b14d45c9866f008514d65c9866f185e14d46728caf19320d244fb4535972619bc6178d4506ae14d2991cc170a7a2fb2990c3cd05a14c7e02d83d3263b00c412b531ba37a144a5aec54b0a722d72938c6bd0ad92e4e5c9866f24e219f41a992cd12e52b0690b8c0e82b71fe43fb88010f5a1edc280815a8adf15bc56053198692262a5c9cb930cde49b27c6c58b0af24c1a058cf8d034a1374405858b06e22e641b785b3071e006c011803107e202c470d4237a56a06942d48b9906ea08fc11b4b93a55a2ea45c99208a62f091c127803297274bbc3d78b9295c32b841a28acaa62b16a40e282c6975319bc5d45313869e2fda5becb7d06820d3c63252c5869e304a8fec6830c6508de0d28375046e00c42c5880b09ba16cc1b792c523fa0fc2959c4df1a753396672823f2565425684a8c2ca6230d3c60649f18dda221a49ec93d069e27c249ec93d17ad4c3e1278320a61b19bc64c4b938cfa19bc5c94b578cfa2d545ab52098cfa4822952c7b70fed35861e483c71ac13fd61e48ff48cc319847144ff5878e356a0b0c6f109a6168c0b087129f1b00b495240b7816e3e323a5c74b1fe94c2e59d867318694c262cd8ccd999a1c4a5cecb9d0cda19cc3378b9e9bdb167c2d08dec8107167c04149e38b3e16844f153078b16069446992c7a58e0dba982c74b20d14bbe0d292eea6070ecc1e953018a4a149c24d85b8a5ff0bcc78752f981ae16ea979c1a525e54bde1ac89a6a5db0d545634535995e27da0adc5350a26056c2e547c189be1b7a3d7c59f09a20c0c2a287af0f82203c745922b03220ddc78047af8f5e4bb427752f386064bbe2d48224a5db046416352e580aa076296dc49707e147d6375872723e94b5e1e191f4a5ab137492c52d38ffe11f430552cd84060e92745c4d11d154b2e03483389e8f15142a38549137d2eb65d683451e8d2eb65558355175946269658d229817302c2a2918898172fb42a38c0aa597152c6814c819902151c6354ac3869e0d441a08ac292ab0d3c1a889548fcf263c3f352c98a9626ea963c4970b753a3604a809b01a2036c74652b980ce06328c9d2b90a8a464a962c02304720b0407152c18682208a95fd2a725734ae46e2853d1acd4ae629985471ae14ade033818aa56b025c0148b98a5670e2419952b180ce01a415352af8a722fa2468c2910b3a23428dcc2e123720b42956c13f058d305660a8c2b0b3a308260ac5a10b3e3052955d2ab1306150460b52ab8a9e)))) (q (q (ReplayFast.packedGroup 6 0x20bc300c5832749056e9d58fff02b618043b98353106d1dce2c192928c03146c7ff86010dfa0d441a0875b90ba01a403382a70caa22ec33a88c68c03056c9d58191206e3ffc37280690b060ccc1bb83890e260d4c40692cf1049160e0338021272e0e240d481fd840604cc0c2415ba756064406f851b0b7640dc7ff87e50dca019c010858302b61be40fe939706ee0e2438981a9101a080c3be818525fa04644678ccb119907f6035806900ce008400a81490abe449c86b904322e242ac0ae86051069056e3b993a50dfa17fc1cc86e502b61c041a083530c76208c8908cb52099056e26787f90fee20040ad87ad23221edc28084fd19b647cc9158f530a2217242e581210752078424481fc8b0724844898583272e4a4a0fec0f103fa1d6c1ef4583899e1b941bb92930df20e2449b88d505f64bf43bf87fb0b02160c38086010a214eae06f851b0b761b3c0128383055a16241f847df8c761f7c380539780d20cca148c19305211f7e40085010fbd480e1a083531045433e8679396a06f146c81b851b1256166c7ff86cf0fca01a429c85a106820d4c464939f0df20ccc49b8377071223549d482fb2406156a960c7e500ce157c4898cdb023204840c2820310b1480e2cd858707064b040c8922f24060d829d4c067004200549d450379256166c7ff86cf0fca01a40338021002a0d0445b835306664e7c1c490372753062c0c682030f22052c9d3c587070540de36086cf00d640dc8c453a5868222da890c06719b6046409081850406210a867d22f068222c281bc587216d3ffe3f2851b112e14e406f85bb115216847ff806900d644840339037219e0cac145888710b64e8e1998377271a20227ffc7e50a36225c45485a101be16ec29c806900ce3ffc80b93a510120c9e1bb83270666221a7ffc6e500ce181444f86f9110e4c6c2868fff27464e96205888ea747221c19388088c0b181c302531b864e48ac195931aa7431684454504d8dca01ac03487130e1e0ddc3418633209924ae3f2892b0b42167c48a539f906e168441752c191e2168447f50b79f761c2a194c8b70b422322193c06906520c9c85b451b8a361bdc37d92c1273b1f94033834106a623044118555031a37a40f7859b273622c2960c7e500ce227c96085551bd2166c0c681ef111e4e6e2a58871245d4b064438349103d146e3f280670042005428d92c1112615149cd881f0292245a9cdc0672733008400a9398a583146c1a992c0a72f0d0446052c18df6019c9cb818d25814e5e37d8067004200549cb92c09eff052c0c54c8f8406063244cc17f0749224609084f08a37146c37b86fb0d824e6c44387e5113e22a42968067004200541a4881f111e48bc4008501273a052c0c281ef0b9639c42cf8891113216247bf8c8ea73b0d24966881ea7371f9429686f70df60d041a988c1104622c491787f910021eb428092cd116a019c01080150296210c0c2812103de40ec2e783c11e914e660c693978316080c0a553958b3620229c9c06b0db61d8c0bf82c6a72301a49c7c6db0d9a0ce29c6c63b054d4e2e0c281390ab54e260e787889cfb39f43805387817e0b6a9c2c6f903cd4e0e2828908a6b7488412c41b988f606e2977c0bb25dd425e2c59096a55b16149ad529b8b164ab2624c5871891393e0188e4e820f018494d400980c2002203ac411007a01d2047c08f020d4e0612582a8a6ff1b8c3b0537d8496479a2b6c4d3032615b29bdcc7b26f319ec64e52d181fa4b429bbcc6106ae266a6c9c5591b2548361258224a397134408e84ef241a48b28d2c559234935ae0fb85ca9567472c6b5854b1ba920264048ede92b7256c1a983591565256e4be835112b51bce2cf86f283a7015402c81d2a6eb025404d8472a6e7025c04d836e8edb3d8c817876d20894dc6293936fa692149299cd32b26714a6690386dd1345045e94c80330246068408b52598df209d492c536d81e6030262dc34f14f11c4662d87108f3f162c3cf536b9a1a1a2c68749d793ae15446b252db8b164b6a314c6290dbd4da60c082a68f3f1e7c07153678df218d2095d29902554d969969363840e0e923b4c595252a04cc3b4412ba31a04ac0194dd183b6075c0868dd0a5b73a1c96d8032a6c3034c06f84c29c97137c1df4e0586123e8a3e0c6fb0f8125de3758e0492ab25dc4aa8e4aa67f4d841aa933ea6c32f3c1a88ad89dfb3bf45e8535f844e3e8a9aec3011a75457e8af85330a8e34129adc5ad191d48a625184248d731ae438946658dee19928aac09701320dd2386c70d22a9259e04d8966a25b04c4914510ba25a41b4167910aa6b30dec1b05169892216ea386d1650e1a45a296ac6cf25a94ab60d192ac9ddf1374777535781860dca668cc510692269248bc91702e6057c7fe4967875e00ca2b7c9670add32de65b8cbb0a8e334265bc545196d05460818150a6ab0bd41cb535387ce0efa9a8c49d0a55259e1a8835312cd4d3e17682ca99ef33dc0064c818dba0b1a633cc810a96319a9a6cfa313462ab6178827c92ef25544bb835915594d2e17a869ea693126c191534786023bba9a2c0030c6d4d0e1aa835712cd2b4e1aa834515a51db61fe90348ecf1db43b386b0a5b7162c96d411789c2045a96dc4e503464d0c96d836ea687162c962838307e2068c8eb412b8256068408b4c6b95de332c57a4c6798ce) (ReplayFast.packedGroup 6 0x3cba627c59f1ea50126024936c97c733dc1d7800c90e713544394a7b909a16342a9805905c129662ca82d08edf12e43b74a578d9e2f8a495c2f104f524960f080f10e810bbe17782ca9243123c135417984ea0a820bbc2f50d3905960b2817702f23ff248ac02b07a524262c6923891eb08d416148ed8cf219d45b148e78ab2063a46cc01911b1237617e836091b300bc1e948d78bfe088403142eb94c229642cf8a56845f08bc175827a892b012c0a443b59c4e15146ec40cf892a0ed406748d584aa0214468c30100ae0b1a245c48b08fe1722467c63d0c1923360ce829e915b22b4629834f176122b61a2834117a1227e09c82b891330d4c59c44ad904e4cac7d1447988f212b2445c6950c6120d699a8033024a0b1a413c5f107d618d2412c4cf0a663b0c277481186024d7c9a647e9827e48823ddc6dd0da214923dac6e326b91d6e1c6839e8e1f09d419946918ffe3fba302ca7b0cde29fa300c20d0749160e34192468a5f11f4408452185e60a820d8c1b1054114363818f4a8a07016c4b344f58f76123c2904433812e03f495d433f865610ca037c0fb00ce01ba194c09905d6038a193c48107560f720fec5871f21071603381fc83830374034833e81db0704076852d01be16ec0ad87e501ba01a40e28327069e0d0427a835306a21bac3f2852d1f7601a4033832906660ce43648503106e21dc0c281ef054e18ec38087f910021eb4280870b2582172c2c3892a8a070ddc3f2852d0b424bc440985010ac6019c91b818486530d04035806900ce0ca490188c9030a07bc2e587d10f9a1fec8c88701219e1c3c31d91fc864f01a403388a90b420c9c404863b0a1a4e444438347054e216a0e2c1c101da037c2dd815b0fca01a40e288a90b420c9c297888b0a060d1419c88868a5f22a4296850d2722221c1a48899103d0c9e03483268a1b1684035806925e22024407863b0ff618d444f922f111d140e06e806911160d1444383092569071606e8069069e0d040e284f5915a0cfe0b192b4838b0d4c1a0835102321bac3f2852d01be16ec035806900ce071441b88c910ee3ccc19c88d50dba0be419f92c1026613d42c188ff10b20e0c495892503264394802840511a10cfe03480670f6a13ec281880106321c0411d863b054907161a98351038a226490141c58b4214b4035806906664e441bb92f11012203c31d87fb0c6a07149178824838b01a441a936910dd0706076815b112e248429680df0b7601a4033855b0ac60d3c1a8834111ba21a445b83330672160c1bb86dd054e18ec40493a71255058e184833881db037c2dd87e501da019c0c58163105e153c48b416380ce062c03580690a72245c41b939f1e8245c489390d72106181406240ed81da24843f2853902c603b449088a901be16ec0ad87e500d207047a0912721ae1434195834f106e2324476813306723ccc2c188590dba4ea446a90e7032624920e0c7e5038224ac2c380df0b76135c1c187e501a601a40338021026606340d4821b1e660d04194416381da2484454811901be16ec0ad87e500d2019c01080150a5e244c0a5814919b61eb43e7818d03de080c0e281cf11da172c4958383067e1b7419c832881db037c2dd87e500420054076814b0292058c2d08f412706435c034912702b2019c0c6828b065607140e690e720ee146e07380370d21058e010801501da05240a5889700ce0d3c64788dc81db056c076892b02c6225c48a811900d2019c1a7834106a6237445b882f06663ccc099818d06ee233c42781ef245648b42bf880c82c703b449580df0b76058a286c53b02d2435a0b1c7e50a72453a076c7e501be16ec03580690042005426b858707061d6c28d86f11e8203b429c9171224e435c286931b110e058c0a1883f0b06470462c888a82c7435c3b981c502c6207a076c0ed0fc9058e0b1910481db3d0437884d70b0e0e0c0c8811900d601a40338021002a14e48b8912721ae143498d80ed0366050c0c681ef037a313c2e540ed80d2449c03591710c0a135c2c38383004203b43b981a910a647bc42140eda1ae008400a8143038a072c882907702c6077c01b834f06a203b228dc4d7112e180442787730a35180626b88970b0e0e0c01080150c011d6e26b80df0b76161c1c187e5004200542d088970eb618060d98143069e180446e475b89ae1684427877303830d4c9cf415b8382056c3f285390a8a1d6c44588dd11b21bec37b939c8eb71f940e085390eb60d3c44b475b82b61d6c8e087e50382153c2a2852d0042005495c8143014e20aa3adc7e50382153c2a2815b0d9e1dfc3ad88d9242e209a3bfc7e50a9e14e429689090ee620ba3adc7e50382153c2a286fb068a22d490b88228383056c3bf888b0eb61f940e088dd0b4223b20e0c6fb03811dfe1a7875b0fca056c7f386fb2742225a3adc15b00d21d6c1a78345110e1be4199889f11520ddc4048643111d1d6e034888b068222b437c833311ce23b41bb88090c86235a28dc353105d056e3bf815b0a3640dc7ff87e9119a0d441a0875a919b249447f929309a61be449b9223245d1d6e06f85bb0fca23343ad86fc919b1b949cb8377101218ec41288f51df520960348067054e218a3f4c06900ce24841a8834110d24e8c45b477f8fca146c29c854b11e11dce2ca87e882b73ffc3f2851b2756056c29c854f1212)) (q (ReplayFast.packedGroup 6 0x1acc14a89c7068228a214ac6c50d823ddc51c80e307da0a547c44a398d8a1b0417882f50c6128a670e8e1f193527e632f89eb84ea195a4bfce3f0cde391a121c23d073e0ddc0ba86c90dc6491c90d897f012e026406c824292ff0e7c106897f01c60bd47c0497f9f021dfe06f86c10d8e1d0c9a846ff8c72195a11ec39f06ee05d45098fc3047a18ec37f86af0d06491c3bf82030dc21b8c6108dcd024229d23bfc6e318420d4c4f546ff94261b04364865f0cae1dfc8ca81750dc63b940af86ff12fd1dfe37086e30422080c4fc8a290efe307c2548be894531b043649194847b284c0ba86b3047a3f4a509c6e10ac208442ad423d8d821b243708a1306a608f46e282030efe4654526863f0c7a296a509c6e31832191c60f42958e8618ba0dcce551e5a3b3414a80ef02a71c1c081c10324d6054a03acfcb1e623bac735810302a603bc8ed872d037201d47a08fb4938f1b8c4e389c997de18f45f849c78dc6192c3218c32932f047451444eb9832192c5f4423d89d608f444b812106a225741018a12912f0d3c99e477f86820d3c63f8c570242080c51c46ff8682265a11ec4eb0dc6047c1ac8ab483831b8c4c2867b12f505d60e08175047a1bfc3bf8897023214b44e389c9041a275c37086e313e73d2c60549d78d821b1c292852709361c2436489a3071a038c9b993009393086c07c818a938f1c2436086c90dc61b1c94a820304022b0c4d18339240e149c178849b01c5225e37f823d02ea070437184eb112e080c2a28bd8912f070427586ff138d1dfe37f852d0d8e371c3bf8896938f15144fc49c381de3dc23ebc54b161d1bfe11e8175041e08440e0852d0d921b8c37f8ac31c36268a37fc23d02ea081410881c10dc639244f9423d82ea046411e44eb8dc21b8c5868351181108f62968188837706ec11e42558dc6013412c822904aa13a638b82d682eb05d437086e309d225f42a3897889d3070437086e312b6151c0e0835112ad0fd61a8895e862b0d444b041c187ea1bfc0e089d71392151c08f84e909d61b8418a89c10cea1f5c4df89c70caa1acc7d084b907a11f5e2a389c2862b270437385eb062e0c543eb49c987ea07044eb811f0a8e27224ebc6e30ae7151c2a4897887eb070437086e307ea05d40e085730dc24b222b9c52d13ae0704370857302ea27624ebc6e11b8e241a2b9c1c10ae61b844eb4573838214b43708d0302ea15cc4ed4d0383821b84939490f85ea4b4239fc20b0bc115ce45086e1069e26a42b9867513bd15ce48783a5073e084c39f43f582ea25f20e0c3f503821bfc36486e10dc6340c77d808119ba302c8c985730cae187c3a28fa318ce0c5c790832b1d9915ce77d8cdd0ae61b2437086e31816464c7d18f4b8682319a7a0cfa100b63782681c3f5074a14b436086e10d8e29e61088527232515ce37086e3052e3cc41d283170422302a1facefb00fe0fd46f0852d0d821b1c2938f4087eb29e477d808100ce070437f87090d821b2437086e31a063e8427583fb081a15cc7da8fcb06720fd424784c504e24dd42594d0394f23bec14d8f410d923e8c37086e30a8e15ca53ccefb01021bfc36486e31a063e843a2829b1e4e0c5c7a08bcf1f4629e2681c6e10dc613ac5f3834f1a053cce20a841b1f2d0b9e1738f809e1f02cc16d4a718c3e0a7a0abc15700f11e3e93f878e94bf119c3e54a5b8dc629c460c41c19e6633747998f0f0a5a3d046e38881121e0704071490f8e1216c425b85de83833ccc0e0852d02323d2c48786e10dc6297c2b986e10dc6151c0908a5b0cde2fca52fc6e10dc63f9c2a38a5b0cde297a7f3c6e10dc615ca7a0c6e122be1b8c7a0834f0a8e30227a5c6c10d924bea0e0cf4b0d821b240e0925f0a5a3ccc78787090d9245541c78fc901c6177c7c8c49f0d5d386e36086c90d8e371c90383390b620bc470d83929e973ccc37086e30ae613ac2a391fb072a0bd435686af0caa12e41e88fa518b64daa7a0c6e10dc6457c1a78be89e671bfc787852d02321b0437086c72326371c7be8655110214942939349178e126c017818901c6126c38486c301863ccc101839f071606a2799c6e10dc627b2797cdc70d821b1c27a80e29e1f020477dc52d0232062a6e9c5471ba53a1e6bf85451ad1252638486e1002e00ac04a80d101b63a1c1ea89490985374e2a58dd29d87013c38a4de18dc21c52487c2050311228608c87090dc21b8c94a8818831f080c0c7485582321c2494a86e10dc6243c42a8121114118fe3708de10c7e191c6ec4de18dc2377431e8de09b8f1b04363806b0a4d29c60908a709b8b279c32389e894e71a5c9684a6f8d2e1ab2526c6e10dc629cc60d81211b8d27e637086e314de305c0908dc4912f1b843718907109e048444b49f38dc21b8c6908bd5024229324f1c9e313e627e267bc3ed0a4532d632f8a108f0b1b843c24a8d8c722a2c19786de84630bc4926827b0462479a545c2f11e1d29f608780328e6f006c39b4a77882244f2342d33900651906320868494cb409488a82872219297653e8a650a962972532ca7d14ca2a34373838d06ee215442983a503de08340718ccd0c7629f42d0859f14e629dc782932d14ba193c5454a65951a0ddc76f88091002167c65a850114ee16241d28a6503de39c452e4cb58b3616842cf8a731dd229da647c4d50df6149a62cc6e10e06) (q (ReplayFast.packedGroup 6 0x19ec4b64379994235341bc8cf286fb0df462e837f19610df61be837b1899145e28e85170dbd27864f0900702d242d24f0c17b1e75233e2f588ce93af21144f049a792f60d3c4d347239c22426a229c723214a114c828472388ae113c827447981de1c8c23c49c78dc6089c12c49a983be142c0aa4997a4a62aea4c6c0e71d052606028814a92eb01640a54479889e11e24a6caef0a8a2bd24a0c6c10d920ce246dc49701c5228602a8de0912f0ebc1ea48559af6002400783dc8bb7176c3404845929a3f5451a47c595261ab2144c5b9051e038a089c1130351090e53282890486402a149c67d16a10a265328293051240323bfc67b16b11b0e6b1867b1b191a46207916a8c7f00c41ea44ef83ee48b2250c13f0b2a4a520e1c121038510c6267853309dd0b66268811d09dd0ade04a809905b10a561cb839e851f1c0c06d809b012e4d5a13fc6d10db618ba12ac275054d090e14782932211031e36880c6847b0c248aa41ff89aa154c29341b7836e07fa100c2750c6a1b6c19a41e58132025c5c841c189ba0ab20ddc2750caa0a820dcc24b262506d601784e303521f4a0d1c67514a505c6101813319c5040e05d81a300664ba476b40758066069c15b404584960b52014c029023201d41a78045062e0d041d2817102063c8a0b8cc5d0cde31820a9c6e11eca1c547b441038d821b2419c8185052e0952061c7090aae179a03ac02902ea01d437086e318322fa432583a517aa054c3848f750ab6178c2cd8809184101d601483a5008a0464371807517b60d541a28f7115762eec0618bef03121acc2ab8c37095230b203ac029008a1b8c03a863b0c96191c3598bf480eb0e9408c87090dc601d40c282550e2e070479881db05b63a5c0dd8f1a80eb3df406183a50dc601d467340c38d821b2419c829b030901d61a286e3020501160148045005205d41d280c300ea0d3c0b88675136a1acc31d859b0dc61abc3418a0b03c905c637087090bc626b42b28fbe82a70e6c786407580520e940da404582be05c476440399d3a10c2014c1b9005200e43718fe8807306e43718345008a1a8401c823d0cea2eea01cc045068a0d540dc80390d821b2437181531c9201d45da415382ea1b8c0a98201175e193c7e98fcb0aae12a45dc42018d821b2403ac0750671054e35086e319c22abc7e98fcb0952155c55c407582b205d413a89c700e901161a28355037200e40ac81750dc601143598c37157e277403acfd3030601d411d82a8808b0d140dc86e3008a2eec081c66f177d0116014803903820d141aa81590d821b2419c82990536054c0228e5b1daa270c081807282a739544e18e5502a63b320e0c6c10d921b8c561865b0cbe0ce430d86ae837309fc1a78029037218ec3598d4b0c9634420dcc27f06a20d3c1a083170072056401486c10d921b840dc8d2115ba315446d8d290672268c35982f105320a6c1218e551d9a03940a941b9852a09fc1a78317005205d40e08201112e34dc35986af0caa1a0c6998d390bd606e20e0c34f06821b8c5618c5118c60f1c35986550382317a1f7d19d0bf9080608c8029069e04841f7829504fe0d441a0831700721b04364833913460bc4100824287df1c2494a88448403056406b820101f2292c5298a0d00ea0f1c32a82991e4e395479691ad080a3ca214ac34f068200e401486c10d921b846988c5d11ca349419c89a302420bc41218201149d09fe1a78341007200a436086c90dc219d46988c5d11ca349419c89a30242342c1788a4f0c9e0804121423d8d821b244fc8338807300a40ba86e3018600e41a9835719cd06e637486c10d923b7c92387ff06ee11f419a825f0c1500e63718f61007206d637181b5018500e601c80c30dc625543708317069e26a41e381b9136a1acc32a89b1038317ac2fe84490d2106e633a80c38dc6030c4d7834f1309030e371835306ae2f6a01cc6e10dc618ec325864f0d6637744ff811f186d00a60ba802900721b8c15d80c306920d040dac66f1311030e0da820b018506d637086e3036a0d4c4cb8bb2836b1b843718975132a04844a040c38dc2030a01cc02902ea1b8401c820b018500e60ba8029073e08f401c81b9071a0e24450837703de1c2437086e30d8e205c10b80e30b62177c0e0815f02e60d4c72681b5033a4a3c23a8019003a06a41c1827f248e1a0c35783ef09420fb432b8eea84ff1b843718c2b182628d48e58bcc83831b8c370894704fe25e44be898d03820f1c76f8f050ff22e0c4c0427f8dc61b8473f41b98dc2084c061c5651ee900e637086e30c761acc061803901f2081c153894704ea387a01cc63b0d660e7c1c6803881871b8c6708f8d06a60c5201cc8a10d821b24363833900d2038c01c85250936149a01cc6e10dc61b1c2b285d504fe29244a383ed1c3d00a611e839f0d821b240ac8211041a080c01c8339071a01a44eb8183018618ec3598e1d00520a544e3863f02422972014c63b0d66387419286e30052026400b809510aa0b5c13a825b19c20c5c0dc40c38d821b2419c87090d861b843638243012e00a400b80270056026c06d80c323123c7c30f8f7c84871b04364833900d2038c3bf86af13f23df201cc175007203160c18f7480730e7c11e820d110228a412186830d5e3df432f86570bfe0a147b88e5b1daa00e406287c51e6e187c7b44a298c76) (ReplayFast.packedGroup 6 0x144c08382e3226d1f3600085b70b164b1a028c001185e35ac518858b1146229c18487cd260e02c40d281ef09c613940288375057e00ca55ccbdf18860ddc1cd837b19d22f2c3e687d10ff601cc6da8c3b245e2fca3e6c0010b9630ba39fc0010f0630bc39f87c58a6e2fca3c1c001185e46fc60e873f17be310c1a28bbf0f06378c404478386ee0dec4d1830917951cfe3c1873f000230bc3ca8c428d1b1ab4359868309461a323cad2250b961f348c887c48f071cfc5f9863b000230bc621854b0ee7282c3418eb1084d1cfe61a8675188115ae2ac877288ab127c34e41618b221cfa000cfc1176e2ae476491d50a5a3b342b58ecd17be2ae40b08c0323aa000460e85570f0505865188c431e223b345ef8ab91dee2f2c1bd8455181e1e54613819302c230742a984d519cb177c8d882e08f2b3e540a68ed30f0511566728ef7146211345f98ab90786115461392d709e2307408e879513121d5c2ab852299cb310c27d88011dd63b7a22acbf307863b345ef8c4317960dec518844d0ace0d5c0c98f8724ee26240b091170f5a307422a8ce50aae3a7425f87cb21c53c462c78bb69d9b3bac6218ab91d9a49248ea8c029d9b14b455c8edf0ff215fc3d68ecd1462492460180011d9230740f782110aa62624607811d242606f4613819125593b3655c820b1d993bee2c691a49def1c1477b8909181d3bde55c85c118862ae47758edf0ff21eb477b8c030b1e12e4236919b07820d747c38c269def42748f98f87183a1e546134eeb9146229c31d86b30d5a2fcc25f84b70c86038c34b8c3a8003310c55c858f09723bac6078ef7000211b41e091f309f6200485386b29def28c46218eeb181e2ae476484b917961acc357863b0d062094923811d06f626241088bde9dd73b3c37091989d9f28c4382870324f23bdc5e58193184d3b365db8ec98b1e480255ccab909722eda74ecc2714622f2c93b819320b92ae6357859b0d062ae42968c4314162f8e31d86b295731a0c2cd86b30c762ae460e8be31886303c7678a0a95731acc31d86830b362ae45058c4297c716342f386b30dc216c426a82e10d5e2f8c37b8619095d2f8e9a58be30e152ae629e8bf284c72ae48b540739e222af41aa8bde806f41241a0834f18c5003e073803700e61ca494f927f011a017c0f584871f06143c951800f02aa098c1f14e83906a04d49104d658bde1a2c30541a38346293a4dec493073e0e9407e871a937726ec29e91d2937726ec2a085491ac926ee4dd8533137939fe2c982e09cfb0bec18c400b866e0ce4178800a9cef0a7c72ac2f105052d9e3378b669c93064c46e4e2586ee166c94c4d9f87120c244d14d6185fa4baa416c8110ec91d769108765026a021238ec37b25e112561ac864d068e26620d0cd611ada0f146cf40c3874a030a07fc4cf0dd639f2061c2f5105a075c24f871d07260c240d285bd0df64b2c17a882d03ae0e4c0d292a10e0a1d7424f85bd03b6068404b81770ec21f7437186e10186125407f482d8b161644950475d85ea127c3a18da1012e1d740eb882d0b164a8270fd22b1c3b20343be808b24e20d8270dc06b254d384681684512055382e75590c69b1f363c7058b0684cb1de41324e0f803600b40a24e0b9cee363c1e18af69b9b04ec0948a189b8b01643a44d8f9f3239da028c1d700a207526bdc0d104352f0e0888bc29ac7083491a4d4184e20e3419946098a7a0f6c304922e9a6f163409c83850dba136426d931706413486064934b0565340e33d86711c7933d608681aa99cf03d402880be99c32bfc3268d8c97731bdc13a83390dba1b5c36486db0a4e0fac9a0807f17720a7a2bac5750c9e192c3218e368d971b04365870a994300b400c825698ff013404447c79c321f1c70a4c55849a0b6a615c4d509b24962610c3cf1f1523464688764983f0c0409a832097a3155c535827504ee1d945e884df07d6149a5e8cbb9175d2f362f883eb0c5d2ee602b804d03152ebe019812526b529ae1808fa2946700bc00e8142823f29ac08e811f146529ae535811b1821236e04d88da859f0b3c8374b91972241fc0b98ffa9723057c0b48ff0970716747054b779c1e37b47124b5186a2262a56ec6cf0dba0cda55cc9d9082240d24f0c49b0b7505960b289e0947f155451f4ab58b2a46e2549c25102820c8253ac033231a0f3452c491781ee02f242ac10d23ed05ee36d86cd066905b648b816d02f6363a01ac56900690b3e89782cf221915d670f85748ed7097c19944798a7215146904077807a104403b4233893a08ca13ec03d082211e2119c06b01c600ac191400b846609f2004c47b03be059c200850b0012002c42a400982ce10040ef850b00111c8623d83f90e4118b61d68240892f125c2bb8cf487e333d41f88589070518a6312862d0dbd01e63118628800f1dac946879b0e520f7c003807887bb0454546400980120f72532c235059529763a6879b04cd296e8ee815485bf143c133422385ea090424e802b01c5018e11182df050e018a529c3b31a8103be113829704f901de077807688bb11743854a4d852e0212257c4af0a5524ee30b893a93b32764817840522b927661fc83ff207d26fe4df8f470aa2152c4ec4a4ba3ce488451cc0570289269e4d3835306ae2f4251ac971145319fc4e749f98cfa27e241cc839187127e633d8b768a3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a607480eb01e2414a074c4ab0f4e1ea491e844107be03a2656c7030dbe139627284e30065329e6538acd06aa3172653c347068a2b92647c04d04b11ed61dd87b498cb3bcc16b4c639d56382c82c845721a131160ca908c81d3450c87690df20d6171c0744c438a66151458c4c418df2089c31782590be23a0a61dc009228d30d61a38c6294bb122452e4be182ce142c52e47f18fe226d41a98be08fe30d3c3f84c31897e1aba617c34f17e9309e7158dfd0b4238fa60ec353186d305e6228d569827092c15c4a118a66473239cd0a314210da604c873882270da40894c0f873e0e94106871a980730c42d18c168cd719ac7164bf38b3e16746bb4bdf8a8e15145b0427b810e035413d4a7d80ce012c53e498b89ba14924a5c34112f91e6608f894b0242262a3a8c3ff0ea1022655182b9058e092c128871701121d3c3cc923f0b1644b25e6c30124421b7c2798748845f016c113825900d2026411783012442294c09687488ea31d4401e815697971b4436d8630977f11c47c7846c976f19543564b3d8d061fba377c6ef0b3e1c4a4fbc9f70ff12cae62e867b18a52a3e26a8a3f0aaa1ec409383ad05c12a262a2921294db1abc32b49d781f21d3a48ac017122921167ae8a8e8ef7167c544475388c20e4a08dc84513ae29b408d8c128d730dec0c9922d0ea646443bd86b88d4b423c35290929617005401080671efd2b7632686531a152b06572864b15b12af6683864b1a792ae6632834715d52a260c98e1e94ff016c38a4a7b848a09340194a5f81b20e4a526c0e71d2128168d38a049463135464a4a0589aa46c464a49f78f5a484a35cc6b926b1276633a8c0493a72c1c33a8b0a938b390c60049bd938219bc4e249a99dfa0d3c6f9498d985a28bc0fb8bda931312e43594977869e347a470c6750cda2382473cc9f0cde329a469cd4b0cde354a453c8a713fe19bc50248cf86ae351a453c6750cda27f2452c9cf0cea274a0f9c15b1e85040e0818d4514fe07cc4fb48a39d320c623f8c3571315118e6a5834f186d0df623187f086f30df41bc48719a160d3c5f7454d82b61532413c34f0001203e36886c90dae1b7453245c58b8a30da11ac6db0da21b5c36e8235210e0bbc3184451a2f245ec83b904308a22632406c1a906dd202e36b8786824f049c09b803281d3077407445318dde359227ec53109f90b7e24382de801303c4004416782ce26a23f7c6f1248506d621e81b48fc71ba446747df8422239a3b4c4a10ed11a3636c868c8127120404947cd8b1e1b2a3e5c6f717990cb6169832c8f8b013452647b38b264c823d8c555191d1e5637b8826865301a419447838b0e1fba39fc1cd19cd1c3626a8a7a8d7b03dc52f46b58056393a346c4e325a9160618191d08a27165454444778dc64d1a22cc7031ddd1126373897686c70c2c7eb43618c962caa131c3ad076e0b42120cd6f1afa16846bc41f9843e10a423841b781ea1f2a074c0e9036d07c62c785e683831b3c7d6411d823a06fe4ec840908020fec816411d823a06fc20a840d206506fe8ab841b2051047613191588207040c0fa81f914a1040e3f189b280a304e451f40019bc600046178051183a14e462185a106c10146621824103e231040008c2f02062f7c02883631dbe0d843fc88010b3e15fc2808c2709ba04741bd8bcb0b82234c1ae81c1146216240c885cf180611640df411d800230bc0818bdf06c6090402883610b3e309c1a28bbf1dbe200428081f11882491c34180730b9e128c358811d0caa3ba21b1c05102062f7c0008c2f0a8a153c607898910e6415a1b0c241000230bc4388ede84832fcc0008c2f06c2303c61a824102062f7c0fb8a3123c21ecc1e3864b03de338c05d811920760b6c3d884fb0476112440086b50bf90d860008c2f02062f7c0fc898903ee28c490b8c1d17e600046178c430b4230d4120810317be192c1cd88088483040c5ef8001185e07dc51881f9131214e42a28ac1183907c63508fc082073f040818c34823b16245db410783263a2a081c107000230bc0818c1d188616840f84103800230bc0818ecf18860144373811d157a32b440085010cf6300c0f8859f184e13742c4835d0e1610f4360852b244a173c25186b304821aba08ed2251146229c17f811d18861b9c0008c2f1146229c31d86550e022fcc61d867b10024e6c60185010b3e0e7c1d285cf184e08342518f050e361aba08ecc43000230bc0818ecf146226240fa83610caa2fcc61d867b2736300c2cf8c2718b2162460781470aca1c2c08e8eb686c3228c45382ff8d5a26f43594103800230bc17f8103183a1684621410385fe166c0008c2f1146229c0838c430b3e309c26e92a50b160e0c4058c3523b22cf462c8c0f0cf6300c05d8ed7087a040c16d801b00ae016c5f982ef0596338c1e382ed0406159438642ff83e2041e0838bf283e3310c0008c2f0dce07c434683770fbd07ee992870083e300046178c43101218ec3ca41078002152c61740518b36310c3738001185e1e0c3e2873f17be415c0008c2f18861cfc55c8713102614042e58001185e1cfc5ef8783188614142db8ab90e26204c2808051243e2b746b58a310f9a0004617873f17be07c40fd81f90f0614142db8c4315721c4c409850100a22f2c90f8325101e1604406877d114a06441b183610b761af417f8477093e) (ReplayFast.packedGroup 6 0x4e34437439580d6009400a88471096214c427854707b60f5442883c722b1037600f8067043a03740c6421d868a0d5c41140dd83de0874038801f01ba019c010818b040a046409c83dd1bd2166c2d681ab072a3c041a288431172232435c88aa87bb01c400f83dd068a0d5442e937d1176121e33e887887bb0464038801f063601a4033834506aa0f7445888b7116a217429e82a50862121631d8726843b01c403384851062007c0698067043a05941a28822890b1f947dd80df01a601ac034806703824e441808477270a110429f85bb043a0594795939f22e111fe45d866f1185042606f80d3021111ee2f592d28883034c0338caf04364e2c0c643f980b24b921f0c29700ce4adc3ef855501d90a5e65582b91102304c1838297262e0f8443f8673125d0f86337867d11050f7637586ed116d0b465cf867f1b6d0a5e6098cab0dba1ecc834426384c632ac36e813905720f7414b82d087bb098c2c99068852f016c3c6427b8b42132a131c88119560c1c36e827b02720ae490a825100661ecc14b82630b2a0e7c15c83a5041a3fcc16f82d6852f1b8465586dd0dae1b4436d888102720ae4609829707ba0c1c13d82510d5a1b7401987b31b7d0f7630081390572304c3708cab0dba1b5c36886db11020a5c183827b04a200cc3d9874f073e061448786b31b7d0eee36d86d10dae1b7431a92ff04fd0a5e32f865b074a0e7c106829715190ec632f8634874f2e1429e8b60865f0a6437f42e39b1219cc5b142df85da203a158cad5068e311a14bc6950e3509ee1828caa84cf165418f422f86a22a920f4c351165907865578355179d07760c185e2832b1a9c8a94167a10e0b52077c0ef13ba192c323834118e503be07785c482ab0d0461b40ef8c9e2fbc075c34118d903a604b80e281cb30546018c22819b03e41d240cb83060e92054cf8d1f3a362c3298b2e811f360c6eb40878c060032004c04d044e0a5c4e3808704f631fc06a80ef00121be40688067191e0c042e38e8324961de2004c04d052e021c07d80d7090a0022046c3fd0d2101964eb83a480c3459c8b983f922f900d6448812111450026113804d052e09ec04380d501de1be42ff8c7f02b203ec07280d701a2275c38b89c700ce310430a803501d60334296876300c2019400490bb01d24152004c47b08020c94004850b05be099c91e87a7011a14b42df80a920c603a472c408d895643ac22b905e80cb1be42ff8159064a03940aa90b321ea41848818f170a160ea41fd808d09120b7c032808f220207a486e8a8d019604520aac0d10a5a1d8c37c85ff02b20c9407280d7032a055405491b50196077428581670e9a1e6c0f084891eaa33aa0f0d16307f60f820eec5ff21aa416c864808d07f61f040f081dd218a0f7485741558a5a17940aa8507090e35c448c83fb19d643220cac3250b7e170c0548155a1a645fc83a850b0912023467540a98a5a16d4624919280c30a5c026808701f6450414b871720d642f414b89d721da033414b803513ae2b2414b804d010e039401a81df00c2023423f857d0e62013414b8717044e09ec63f808701aa03bc37c806701a2310430a80eb0f8a0b340549138819b0a5c63f80cd02aa06048a14155809a0a5c113935b04f5033614b804d010e0354077806718fe0344113827b18821c5c07d86f90c2a03ac066935b0302452a075c9c7044e021412c8c65179903362208035009a0a5c04380d501de31fc113827b0bfe03944eb8717019903a639087930e66021416680a8819b01349ad818122a643bc836913d03be02341fc87c0806b0a5c0268c7f044e09ec19289d70e2e00d43e282cd019a42f48a190ed20d6060462240cd806a0a5c026808701aa03bc0338c7f01a2089c13d80fb01ae275c11389c70a5a1d8c1718ef31882185437c8259045e0c0491380f1195a1b7c15885bd0a5a17948a090df227e44e48a2840d0ad20902065c52d01a20c2465686df0d0a46348c985350bc900d63e280cd009a0a5c04380d501de31fc113827b0bfe0c9407d89d70e2e0b340748035229a43c452d840117c100d6074804d052e021c06a80ef18fe089c13d84e91de6032c37c85ff02b20c9407d89c7006a142c0aa840107f608bc89d403581d2019c0268297010e03540778c7f01a2089c13d8c4109d23bcc16686150df20c9407d80d713ae1c5c4e38195065e2a346568685074e2b7c53e83bb076203ac237836b0b7a00d21d3c297009a089c63f83a704f5065617487bf21d244d40ca8181211503a60748441852e013463f822704f643041d3c18126b503a686182e900ce013414b808701aa03bc63f80d1044e09ec62084e91de6033430a86f90bfe056407d89d70e2e271c29690b9217e11041978a8d0802062453e83bb074e0ec40758c6306d603a2274c29709d1296e8a9907121e206040ca909285c7451c171912a82ab29740aa42df83d6143c52d82de83d3077c0f490f28777026c36f83bb14f9341e04b8cad19e933a63d182d699cf07941c94035a28644f48a7914922964384227803487c345bc1f091628ec71bec29387630daa1b743424c3ba31a0b423e0c3a900c91a163e0868495bf41b4877819521212b2661d90f08f531ea41a2834715bd1ea6564835518ad0196032848924c5171e37c8301066d110685f90b10b8e4302078c09b0f6a3a0a075d08705ad)) (q (ReplayFast.packedGroup 6 0x7c053801503de084408487e501da07142e787cf0fa21eb43fd80210e6a219c7508700804318ec32a81fc802b019c0108015030a3dcc0a580dd838a03b2053c01f040602861d2801e80d701ac06f8025003e3eec96180ed26c2371c8cf406b81be008400a80a101ba050c053806b01d903760508025088207ca050c0df004a0054010814b1f762c2c40b80a11b8e37a42e8854c8143007c7dd80ed01423adc06e40df804a056c01280df03e73eec3c3936081bf07cc01292b10fca18ec00f84a301be034c26483a50caa07bc1f081fd0b9d0f862a5854511dd07f63e887fb0f9e1eb477a870111f624b448686b70a8507ce00f80250946008c7dd81f30fca218c9b0854b0f0e14341d2886710d607bc26885cf0f9e1eb42a1886c83e700940adc01f0dc63eec06ed1b3074901762c78788804b0174012806b8b1a1b8485b402580ba008c03580dd03e6071426a80a70a5a00940ad852b0b360f8479c81fd08ed0f867dd80d30f0a085a04fc85b06a6206a012c09f004a00541f083d2813f007c0698071013d0f867dd8f4483e7037402e802300d6019c012801503ce158c076816d058e20a436e811d070a164c1e941e79f76079c436867b0f0e21920f3c3e1003d03763f2805d004601ac034806703ce071426a80dd0a9607cc0ad852b0b3607f423b835310b6221c15383330c760ddc40488a888ef01a4033881b10460a9c199863b06ee202441b41fd86920d0440f41f3838a007c069813f013d03760e287e500d2019c4318829054e153c31d80dd069222c20f3c05d003e034c076813f0272027e10b83a480bb008c035806700ba04640f981e70fca156c29a809f00d2019c43188ef11e20a9c375848519b5079e00f8021002a4b0c0f341f380ba007c010801503fa4b0c0f9814483fb07f447c866f11f907f603580670a6a007c0b0805d804601a403384770fca13a40c581850a5a156c0f7805d10c60a9c31d80dd11621bb4265859b0a160b1c1a0888e81bb01a419980dd06ee4e5447f405d89d2019c0c281ef08ee062c2ad852d0fca008c034805d03fa0ccc06e887706ee166c3738ccc83fb019c0c281ef031614b442e834110b60b1c9c9850b0b3611fc9cd863b03f90176274801f00ce061410181ef08ee062c2ad852d0fca01a4153863b1e7e01742b49221058e142c23fc59b09961bb423f456980d2019c153863b0fca056c2b4859b0afa0ccc1bb88091152244c09088588afb15f481c89f1099515f64218341107d15a60348067054e18ec03580dd0a5613342b483412072210a2b4c893110e1bb438087f90f5a150c44d44e988ee01ac033856502da14d4414447780ce121c27488291e7205b42ea84770ac20374901888e89d301ac03384e90a6b3cfc08e44e9890e007c9618477102e3cfc02e4487803e019c108818488ef007c03582c7074a1b743688211095e15820f3ccdd028905868e283a480bb01ac0338f492142426c1ff8ff080470d6400f806900420054011805d03ce20a4415865309d20d442a383332722207c41b8377244211dc40481450ac2166c0b041f38aae11020f3c01f19ba0176011806900ba156c04f85350516444a02ec023068e11fc1a8806b00d24e5c53581c114920ddc454888f1816166c32988088047008c02e81e7105e13a41a8939108ee207a0f3c1c501da0d1c09c9221116d07162aa81f3014d0176243802300d620bc02e84e880470a140e2858d090e13a41a8881f00461d920e2c5690fca14e43758505003e019c01080ed068e071490a81390352061491081ef1162194c265859b0b3a079a2b4c7e50a721bac03488290ca613a438083330fee31f441b453f827e1fac36e838480473eec3c480228a6b019c811450b80d63dba23bcfbb00d2070423b44e9868e13a2011c01500460962283c069128113a61ac88228957073c1d244878ab2110600f806704220632050c0a1105e14cc41543dd8b0e2d221cac13f04cd087605d82da83fb3ddc43741f3827207ca0f3c1fd11710376035806903822922050c5490a82241a038c13f1902296202ec6fb03fd007e02e801f068a028445888bb07820f1c0f388b480bb007c0508345116201c402e852d043a0d5442e88bb00ce03740f388b5072a19ec45983dd023213c427d867d0cea200443c88c7245e4e0432a88c087bb034c0338015030a304c10d8693017a177423a43958372121a0f3c01f0142087402e807101a6019c2ac8555027211040c286dd156a086a06ec01f068a0284038805d06aa217445d80250e5e304c24340a180ba01c400f9333154604641128069270a07047dd939108ee14b41ab835503ce485406e88ff014223c206ec0dd126e24744868f571049037691787f90fb21eb406e88690862219a06ec64304761ff406e891b0862242a06ec5eb0bfa19f41e3887a80bb01c400f80dd266601741ab835503cf206c3fe881d0cfa20ca02ecaa300ce05640c69227242a4e1403481c11f764e4423b8355072a017404fc09f0a8e14f4483409f91e214cc477405d82324e1403481c11f764e4423b809f00ba23fc050c8fb11de209431e88f8813f21a43fe887d0cfa246a02ec11903ce1b94034833306ee4e14035806700ba0f744898867121a20543fe864307b621ec92b8809248e40d483980a1013e169c2d2868f25450f760348067086213ec400922f0e02) (q (ReplayFast.packedGroup 6 0xeb49b3417782ee192c2854829899e168429c86f91052144637386f926ce18c41ec86830a2246f47a9484f841e1a3a425ce0f0ec5211e096803290870c3419c483f983a27fa41bc35715c920d618081e68e4b279c1a98c1884571b84381822b0e4920ce4998c189063462c517482f8612079e37c919482ef05dc32781e690571ae497a93670ef249620bbc0a90aea09d437c863b04aa05dc4ff8353246230da0bbc0a90aea09d437c88810c7601fc256817710531b6c19c4177815215d413a86f90c7618c49b3925907d205dc3874827919e27ea411c5a1199920761278c1e8ff70c04910852923cd1ad66a3834f18650f5e1eb8c51068e2b621ebc34506aa2b12149caa30606479c123824f241a1b8c38286e505261adc35a812d024a1332149c6e507ad07f614981fc8fbf137c35b46f383ca0ef4302c2130749133618191e7049e16a4551810d028912c62a680a685d7158428b8dce8527027c1498c7306820d1c5fa920d15f90a4e33a829285631f7c637429398da027c1a0834717de2bdc181937d03f907161bf86f30b3e064c70e409f838a027c258888105260d0441382b117ee2f145f78bed145a0dfc3bd8beb18b2302c33d8be505fe162431d84cc8563209c149834706821bb4258809f038a208c41482b105d618144a6839f072e0bb4022867d16b51816302837f0ff62bd43bd8af30cf6143457647fb873e0e5c17a82ed008a1ab431d8edf0fee464433e881d16c21bcc5af460595fe0e7c1cb82ed008a19f45b542eb8dda29843fd8605141e0dfc1cf83a503de33341cb82eb05da20aa158ccc1056232dc65d839f074a0ddc0f78ccd072e167c1768cb91057011440e482989620a4c1a38af7073e0e5c176804505c5209e25882930692209c1a08349105233744bc4829873e20a466e87d490531b8c1cb82ed25c201148cc8484904f33744e0482384c60e7c1d2877fa49e085a258c4b10efe0d14274477f8efe12c2397c5590e5d207e38185850f11207633e84850a1a2cda40bc4d50b1a205a40dc5531461205e2a98ce483e713440f948158b5a262a3fdd20514a9110625c81f0813f027c9668293069226f2149cc710cde31b204fc4b1013e1a8c2208345068e2b640dc82928883027c3518c5106aa2b140dc84408fd709042cf85a31ae117b636a8788889f233416d43f987f202ec22744cd86fe1b9c76f88090ff2166c3be92df03220e0c2668d610bda0d0400047e587a20efa3efc34117e10bde13882f68fbb016c2a641ab835616a2322c66f104d0a5e3228d8684c704e414b82628fab1f541a4834712ad1f564c8835915891f4626a86b68f9f1fd46bf47c58272488204fc09f19a11f0661080328f7f227c163825104921b743d9860289b7035410d444f8b2a2e941c284db122101a6631816900d23d6422784571fc10fe62ca8ba5070a0c7c26d84d9247e0fe23d3d04502d243623c5c78b13811e7e2ce84ca87f30fe41e946a398b631441a08bce8d0b1a8c3424783869a1e0a3cdc6d918551e4e4f582a8822b16542b581330ab208142f0811503a90c8670783208f1b193431e8af8835706ac67a8ca115511e2e1a98bee8eff19bc6384015802a30ea1b4c01506d103a600a80e88ec700543b1474f802a341a3a6c0151959139600a84e481e30054078474b802a303a131c01504c51d0e00a8a8e8e6b005453d4127802a049a399c015121d1cc600a8e8285ff005417f472f802a34da390c01517a11c6e00a8bae8e2f005446d46e5802a2f0a35cc01514311ade00a8b928d6b00546e646a7802a2ee2256c0150959088e00a82228d27005495e4691802a294a281c0150a051a3e00a871a8d0b005453a4647802a4d0203ac01500e90a2600a82888c8300545394433802a10ca27ac01509e90ef600a83bc8c07005441a45f9802a4b6a08bc015022d17de00a92f28beb00543cf412b802a04aa2f2c01512cd176600a91fe8bab005499345d1802a4cd2259c0150965171e00a8fc88b87005499545bf802a4c5a289c0150a2516d600a86b48b4f00546d045a5802a1f522bec0150fb915a600a87428a53005429440e3802a038a019c0150065153600a918c8a6b19ec4dc450b8cde19d46ca4507985e3442274c66f1a1d121e4138d0e890b19f43bf43738f160dca17ec6eb099e0bf424285f50bf23a9a242c6eb099e1c043fc87ad1ac217dc8f941c583ce07143378d9481db03b4680447f8262338a23bc6e306020992220c67d16810f8617183cb8cfa2d9a16cc19305b2247c46e41fd83fa0ea633a867d16d107f64768d8a83e735842fb8f8683cf19d40e2cd8b0cda36220adc34f17d504ee1a78bf0821304246ae866f1abd042633d86711b1103b61a78be481bf092c15c82a901bb477c1d240d3802a1d2a053c3cd1cfd028600a813b266d027e1a28357132101ae1a98aba80d338447ef4067a7120e92012c5d90e15008e2f7864080430d4c000401f87520f2a00ac023004a037c0108069256201ac053801f0fca14b442d84a31f76019c00a818503de173c3e787ad03ce219c39a83411512217443593610a0e484200ac17f0029007e00f848725863dca035c441003e019c06e939880d3008406f806900ce0a9c011809e8043009400f806b0042028496181f30ac90286012806b0042028406985dd042d0086012806b0a5a18ec06f84a30046) (ReplayFast.packedGroup 6 0x190c31182e3897e0d84685834f17de1ff417145b5948a29ac1dac27107250dee1da862300f20dec67684bf104e485435a43b58c4601e41bd8ced06121c1471c86e71c4e12fc6a38361110237641da8e6d18660894551824f048e04643d78e1309ca209c913868d150216d46fc468d8df61b8c9138731148a2a043bc837703ee4c24524437b8c4601e425f8d4706ae27ec1bd87c50d690dee3118079097e351c71c8e2706ae27ec1bd86e706c237641da8e6d18661ff49138b9b150207dc3bd8ccd199e384c2cd8df91dd21624335c67f1b6519361a789868c670d3c60d462f8736172a315c34f187d188e325863d00f212fc6868361069e2fc4180937d0cfa2d922dac1f719ad14461ac883689d300c400e825689c730fc1a98a0289a7039485544bf82ee08be440863b05fd07a60f48673045d11663358e0c86c301e414bc3610f1a0d8414b8af688a335d46c043fd89ae161c1b7c80d021a0dba03cc17700f20ff4440863b0d5a19041d243fd97c605da196c8810c7629bc07140e593c60d4c072431581ee4cb2035c31506b201ac4b04315862a2612175c975030907861ae87090dbd056e5868539161d04de1c780e281e300742da407983c20c0403c8cab09a501e622c82eb02ee18bc34a85bb026e0bac22c862b03c20c0431786e302ee1a5c37c869508ee134c25f80790c4609dc913855b02b613ac44080f106aa1cc427483b309c614448b8916507fa2b5457a8a0f15e60dec3bd40f184ee489c0ac81370c561be423b855b02b60c0437188810c762a8c112873101e2038c09a8dc50e9e002404284e30eda0dd41668511065a114407e818c897f220431d93670be612fa317c13705d6116431581e10c5e134a315c7030b6e18aa317c3010dc61be431d863304ee19342f887790c5d193644087308c670c0437186f9110218ec31986310ef217cc398462b8ab6056c38185111fa1142e0a08846897f17c4398445982ee220431d84bf08b21a5434b80e288b305dc17586f90c76116413c850a85c3164c2c2838505c20f3409345858b2613642a68127079e0c7a2bec5f30db217c409383848a2313a43f586530c961f0c593415b82b614443268d730a6635a2288caf10a662bba285c8810c7612fc35584b701c5116631986310be20fdc35542eb85d6078428584d30f6218ac53542eb85d614440f086e30602142c7d192a10c461162269c13709a5144609b888103c2142c53582770c56292426f85108a1718ec3e581e1026e220428582770a231cc4269c4d309d5142e53581e089d3338432984e883c304dc2758355069e07843258aba89d3192c59844d386aa0d5c4b0864b12ad0bae175850b02ed0bae0bb863b09a60bac2e986aa85d715f418086e30c76134c2ab86f909d209e419b851125c60baa274c63b09d115f62698557026e2552288c6d90c4a14aa274c6f917960ce2269c1770c76134c27482790a21080638682008a232f2c7d1450b8d2e1a54440863b01c612fe25f86b289d72b7456044e9910218ec2be86aa89a718ec44087390d5633dc13c84bf01c5056e329864b0a8e2c4209bc1770c7609d409b815b09a60a84342825489a705dc09b815b10b209d4535420187a628c20adc2750c763e8c199851123de2f2c34b8392826f05dc3cd813710b209d437c863b105d04de2c281770f3613a428584eb02b614b4299813710c5056e0bb879b09d2142c31d868d04021614275885d04ea134c0ad8bd68d1b204c25b86aa82b718ec0bb85850f36142c42e84eb04ea134c274820102b6192c612458582ee1e6c274834f10b616142a0853d0a5a457c09b89a48b0b05dc3cd831310b205dc3cd834f10b620ac18984e904ea18ec2698abd0b0a1a3410086331026087c24d835c84031a5c100863b04ea22042c2868d10a2214c2b4485186ba17041c9413784ea1be442188810c7604da409c2750df249145e586310c661b14132479b8c7605e412a85110d0b042c1d245118c7609540bc804d04ea1be444088430402020435c838d1116038a274c2750df218ec274882f10b113a6274851104ea05dc31d82010a160ddc42e88630f3613ac40986851ece2142409cbed0c9630b2342c63b0df2000442185a10a724bc426988130a0235ac3428a2d0c9628ba342c8810cde1b845f78c2512721c0c60083630d09218e5f3864b181921765fb864b187113a618984e910b1216e698864b1a0921667b0864b06f913a61a7882b10a2192c2744851990e05dc100837704ea1be442185110c7622046858d431a62349426985a125e21b843cd8d3d10261c0c28083631272346c342882905421cd467e81b48d0b04cc342482b9a26192c6a6422b89ae08aa414cb551a9114460bb88810c760bfc4158851105209d431d85110c963ea2428c34f105720a413a86f90c7620ac417c301105e0cd499d8fb2905718ec42c864b105520a613a86f902ee220431d8843040220a41c68255010201fc07186b9111520a628582750c7621443258859069e342468288291a2521665f68bf710522fa2100c2750df2220431d833504022f2c24e869701c6214e040825490a3142c13a863b10a1142e13a86f91086220431d850a90a314441a7882b987230b44148c188a23350c69888291a99142e3718301103a20ac19a44d389a61be419c85a30db6144209bc79b1b26325409b86b924b2)))) (q (q (ReplayFast.packedGroup 6 0x4c4c0ed81d510561b5c183818501e6022431b80c084cf19bc43c40b5840a16440ed80b519c615ac2ac8eed04cd10ae3768495008a10ac23c83470e221c043fc87ad1146231a388c4950e222b8c0988c130641231e33788c716a9228e08c813106822f4c66d8bd48857321c7f180450dda1c043fc87ff0896022c24a813308561c6c33788e510f21c8639082c688570d0424a8133114623241e083dd00e22f5c456842b17a92326022866f1a6221e46538d1b017246146a348c790f2304c65348a38cde342a435c97d0a8a260a407cb2d0cea2cca306c5650a4d17961ed860c83c7078c2f293148f33035440782d4892b12549bb84950cde21aa24ac4951145047e3cc811f13bd12563378494915712a46d644cf899e17bc97582f926fa1b623d9c99b0ce625a227ac0e109e91c8636e88aa846b1b2411a453f8972470a1b3c5950a7d0b7e1b382de8e3713643d946438dee1c8212cc71b04b112b637d84ac8c13190c304487b8602292a27ac0db09e921be0f283bc80eb4aa403a425d84ba23d237ac0fd1e5d008e37a80229017239c33a866d19390a8e5ad8bdf0a962de20becc13028248344374047827e011a084cd451a4e336c69a40b9821202e43fe817d0546202c33a866d197d05f69be8c13241a092c16a908705be0a7c0be839c9017234c1a288e68547195443d40b98212092c11281090546202c1258c13043a1d5405c82da90df092c16a908710dd202e08482a310164df2151c2a30caa36fa437d37d04960a7c0ce928f1d1e035440748678e7e0e92151c10904960a8c0ce82da90b71b8c549930290531b5c9be4109906a2e7432a8109105222041cf885b0caa219a084cb9d0caa20a41d2886f0b020424461c655042e03f4359486f873e195443748c1878e31d245dc6e31b8a4c3c3a448b98be6217245bc1e506062a8c09684ea916b0364673429383ca0a4a459c4c908dd22c609c8c811b2522ae182850b18421742454d1330e3e44a2451c345069226ca069c5d101a5226e1a3889a84df388c1d24195832a452a11cc26f0471227e69884311a4908de5b982369137291c5e040d38c0600b4069489391360d24449489b95a20d644ce4893868e2592447d187186a2ba2445c24f1cb908e615f8238910f28446e5854913d1220e090843090fb320c2998c888f87484c2188dee88b31f0c22c4877816a3152151c167054521b600d8245270d0eee36483ba8147285c55380a31611194e374865290d321a41a08a6690d3317c1a78bbc838b071436c41ab844a0c0c0d5482986420d1436c469b85520a9c34d82f1073d1f46089814d058d1d662e880a1058d1d3e1a78c568de72b4c55c46d98db22d1c3378b4a8db319cc327c67d19390c865ab88288563479c16381c7994228e20d8c759038d037e1828320808b037c2ba864f01be0ac41f080790c760a5c022824b0361194e37586ed1915193e321864b01be01e4440863b19360d1417f86d88b5b16b440b463d8e9e0b52158c64f01be272432780df00f20ac431e80ea8c9f037c321864b00f2326c1a08c3287fb0ff45d243d7909a28cc100410986060e7c379886d0b8e1a5435840df87ae037c03c809f17920422320c64106824c62320cbc106a626721ebc64b07ae193c03c8c9f10ee0f5c327864b00f2327c06f886904c61712275c6e10fa10f5e1eb8641045e18ec43d864b09d6194a320c22f0c8103de07b8ff290cb155426a8593014e049c51f46a38d460d041a4895090c7174442ec50b058d1a8e555835312a5190603c864b00250f5e1eb80790c96218c42e43d7910218ec1d286ad0c821aca0e2c34123c9055659a8b2915ae285c0e28b2281bf01e431d83d703fa02a4325864f193e1a8c43b8c9f01be0552351c3d7173912561a28349135d0f5e24a83d7045e01e431d86a310fa21e2351c0790c76194c62e834f10f62eea1ebc495045e0f5c3514495910e12544328863868a20a224ac86300f218ec4418495073e0e9443683970b021332441c88300f218ec433c867073d218e44388632615221e32583ca9107220431d885b073d1a8e32580790d4513ae1a284ea90ff0674154487d994e21ee371824b241a011411a91e687af01e432581fd013e08bc90683d690f30d048d5465380f22b343298c6c90ef0d146a5486f872e21b606a82731f6521ae62e8357133121a61a489fe90cf29bc1cb486580f22172431c079068221765a386731939216e30085d910b31a5435648518aa2151c4ed46318d7218c23eac6010bb1125603c84950faa2144325885386922582428c079158a192c5664847824234a241bc081055120be08781449057014c02b81da904f13843cd415b9886056a047c54b011d131e90584c68f3b1e7493e457b8af6209a28dc1271b2500fe2c6849f007d05960b289e30a35209e4be835717a5146e83b904321ae146c873481386aa24fa3e5c123030d11e623c8d2f0a66348a3d7c67100011e6e37d93708f1b07dc738474f9fe60b5a39cc359141919ae35686b30c471ccc1cf44bf8b4235aa1bdc4bd096a038a1b0c0d704350b8e4d8835317b904562c686e11df2045209dc13b1a1905de382805c80f3188c03c864305c501e603c84bf0c461b640bb837b06c218ec1a78c330ffa2e6c4c4866a8e632d8c33f8d5c8db3351c3218d0a8d5719f43378ba28d1b4be45df437b86f6) (ReplayFast.packedGroup 6 0x33742ad818b19ba156c8c980030f320e7c1bb83a5041a05641cc86e30626046402b8515113e14a492b91ed118a10bc3e8886f07161e5c051811d037e087c2378d8f205e0a2c88c40a38d5210cc24784b50f4a13bc0518fe4885f015c3cc8cdd0ab6464c00186e3073e0e9410685150a5223148f69257113e0c6c222889f02b20e64366811d043e11bc6c790e32262432c21791188d9b227c00186e30626187449087a907ed18763f287a51ffa0cac38c45298636049402b83a5041a0e7c66e86e31262092446785290cb6038434a8cd50be2187435786cd0c711456113924d05e22ab41c482cb0c36233412b444595f619cc54c428b88de0a2c1ad832b18c62c0428a8b0286b70a2c38f835b088a1cb452690650822419a469c47f04d505560aa8ace81230a2c048489fa2260a2c81147e5913e4052007d0232182450c8a7906d0516003a367d015223e101489146cd8d9a1b3c1bd873b0fc9233e49885a70d1e233616b863d08d21aba464c0650f7120a6414839c918f27f433d89d080d3266c0348c7a918b4c741ea48bf833e017245cd24d073d1e663cc89bb0ac2011443c91509153459c822876d082224848be48a3805e00740a2489fa2320ffc88f487d81aa085a414c47f249e13223ccc799008a20a23ccc7991da21e6440ac29d00c91dde108817f10f91c661ad871f0eee3fdc38c90028f33011443c88150f3121f68c991508f3306342ad804510f2067c3cc48798cae02e432f482ba1b244a419588a890530e9440ac2110fd7464c2ad91508f930fdc31c47bf860246ea3dcc0dd0571187630e82658ef2475c132447786021b8c23b877923ad043e371810e8f5318743bc42418fd609045f98d848f3301746df46678cf627fa21ac66d0869024604890270cce4062235c3d10f1211ac16b479795fe31ac5784721a21e3b1488844efa036411c333903c870f0e1c2774713854e39541cf47079cee0e7a376c05900b60ae2329cfdb02be412a327ca4d0e0e412a2f7cf631ebd167619d928f02820ae22a1c4f7079a1c82267d26518fe0ae20cac19522a1125624a84ce8a671b6c2f888b8821f488443d86f9021d13be6c88d9889a31ef41d244cf9bea38d42d18b76892b37b45c18b7688ff03841cb44358cde2cba215c62506710dfe0be865e85fb478c3de427b8f2e365a047cd83011d099e37d85571029023e0478d6c83ef33142ce8cc883b734942998d30816b04cc05a41b989721f248ea40f399e632f466c921d19d9030669d86b90c8d022637486eb1a65014637581da80930304044827b00a23184024849506aa2b3c21586d880a3022436c80890182326424a8c61009228f40fb81b904f601446428545118a01141aa8acf182602e4906937d026a328c17c85d10dd23bd46f581b50fee10d42688c9280a33264022805109de323437580f3099506e6060808926f50126044804904ce125413d847f0db101260608089092a0bf41338c6104f606e402442fd8182022463d8267195212540228c8d022a32142998edf0ff21eb496b8c70837306e41aa8ace84cf02240608c9904ce0bf463d8c710182022424a9217190a15140228c9d078e32a476f87f90fb21eb433e854316961aec1b2c21d047617f217ec08901824de213dc0c106c9099e0608089191a1bac0228c990a721c044008c7104ce321427e8ca884cf03040448c8d18e2326424a813304ce31ec13d864f169509ee29c86eb008a338c65481ef04f5099e37580450a721c044008501127203ce2d08ca881830dfc1338089092a03cc06086d908fe1e6440540f386fe03cc044804505fa19bc6448ca7190621f405c87011936133c3fc44ef80a231a2133c0890db20224133866f192d099e24a808901820dfc079866f18ba22fc6538267182606e4906937d0ff2046409a8a3b189a15fc27785d1036a3242079c37f0112125407986d886ff19bc00942fd8dd61ea405c865284cf02240228ca704ce02e477a8c9a84cf49a464140c1811203020f9c67b17610306337867118f102261a28321068a022406081f304ce1ee424a41f3868a022406085ef0dda12540228d491a8a20a465987bf1a4e151417e87011a6a1fe43fb877d232207cc69f858909ba35541bf92df0322267c38941f38f5a07ca3dfc8eb02721efa414c0890182483484245ef868a17ba3dcc34708562b9a388c6751aa517be0448e3284cf0d14133436d8a8a173a133c089092a03040dc908481830d94044c3450642125404485ef04ce0304388836d0f33155c2208841097210ac8ea820f0b621acc071923b0d2e196a388c495011217bc13380c100a21bb424a804521022794380866f0ff2239465387ad1826483408c81352426034c0da8d3c80a3164c02840c1837203020c3c55509aa39fa024c557040a04c43dc8049030d18261a38ada8bdf0d146f3456b9a2a3e1c68c4089868a022223fc20508fd10ae414856a86f30de42a3853d18110de65f4853317cd076e2f78608811319bc133842b1a4a34c40ed808906f115ae3718c13241a092c9be9199026a0b6c3cc80be86f314cc37680450e021fe43be8a4f103e34f46f3817706f23924658442b84ce076c458849483b71bb413381db008a03041908c870e021fe43d68c13023219bc44f41db84ce125419080f38272304c060c66f194d022624a842b040a16441338131058e)) (q (ReplayFast.packedGroup 6 0x1c6007813100e2003c16483d1122a1cdc09f83670fba0e12098c13125864a749a241318262063a038c071001e0e540e489bb268905f624784d080e31b8c0078395039226ec001870b001e0e540e489bb00e21644260817d03aa08d62198235081e10448224235a07e105c8be41d580e221e20bec00f0b22162c0fe80790eca05f411a407180e2003c0e4828b001e15842b181d50942150a0eac13f0b2a082c0ea86e311b249043b0428b80e2003c1bf828b027e0d9c15783848517003c0e4828a86ff01c400782c98b2a165c1e840cd8c460e92038c071019a003c0e4800f0ac204fc2f68a58851726ec1454071819a003c0e4807125864afc145c0030f11033600781c90b2a16442ae80cc8393080c0988184819b003c2c8859726ca0b2400785950b224b3495f83990626033414283a5073e195414c824b048e073c0e492211546027c161816d11a61872066c2c9001e165c1bf922115460b1c45c86d10db6196c04f828b0d52033431c83a507d2176a1bfc4ab001d0c7616582d68593003c25582b8855f1b5426c805b052f1e1c1e940cd8d521f22060ccf51731003e0078263018203342ce40a381460e9213fc43f01c509ee3718a8b073d064e1a487210656318c4b6894513962684157819321590306060800f01562422120c4c3224901a61a3806882fb197c32b82990f7d03060be91e70dae003c3c380c120d106ae3718f3482fb003c0d5817d074a098c1cf8563253a000c3c391e30d02230c9a586ae8357003c1318563253a000c3c380c1263e09ec0be800f04c6158c94e80c118920c741208141010a13a43df86b307ee1db40d5809e84f7003c1318563253a000c3c380c109d23ee432d80c1001e098c2b18c49063a050418d80850f7e0e941cf887d10aa16a41cb417d973a03060e3800f04c605f4060827b074a196c051427b801e09ec060826302fa1b8c32c829704fd09ee060800f04c609ec1d2821701fa4cc213dc0c104a20924007826302fa196428a8241052e407c13d83e50592130213dd29d0d32460c1c3827a8483098c14b82408593164c1e68e8d10c509066248235253a22a211ad29d048216dc8c040c1801e030404d8235059231641d2839f19aa1944109868f0d5d0b26371826302fa0dfc054827f833e329211ac0c1001e0924128809b10c60ebc2a682630a2a312473f844723c60e92060c2510492003c13186e3018224c41d2839f0a9a028c11a858d12123be410986d7269e18f4163827f0edd08d643e91e3042e169407e82d725121abc16f893a81830304124800f0dc608d465283a5073e1b5c94482c7012a06dc13fc3cd0a1508d61288249001e098c0be85150cbe02a413f82c924422a8c163823507760b5c04a8e1a8593067c128824906360b2442d83d30df20eb41f281fc859313e41e68e8d0a1509fe260842908ca1e7413f40c18492003c37180c10b1a32941d2839f1df21b549449281269e325431e85dd08d903061288249001e0b2428a831d018202542a68e7f10cd0306131817d0cbe02a40cf831d063604b412882490dc60b5c04c850b0a66153406083bf0c424a740ca88928a2b003c277c2630ac50b260078263059109fe1e68e8d04fe217218ecc810639130e80b841122350bf632b82a882e705a40b9907c85930bf41d2410f918231e2007c10f0f72003a06fd1df0571003e007810f01be1d943cc82c9055211a632a87068867459c8ae841d205d0b260878225001e043c21989bb08d2037c16483a50eca0ae492b910b073e24ac44f8a950692253a23bc05907a911ae96c815488d3043c0e3c2d5073e0b7c8f3410f801e1a140e3810f0d661e620e3c3a5001e10cc4dd80030dc61112087c433001e1e6408789bb000618ec1d286e3088a071c32a824f0f320e7c00784cd1376000c357878905ea39442349221072d11a63418377028a00bc1ea811d1e2a198c92386c2838f1b8c3cc800f074a10cc08789bb00060e7c22286af05ea071c91081bf95460e5a087c433074a003c3cc86e30496092412889bb0cb6000c3c484690d5e185c308810f105e0e7c55181be88d346cc07e91e30cc6130a222d1b30d7d10ce0078560885f14d44e0433194ee452a0dfc6e3013e4d3c23582d7037e0a2e08e86190d5d06fe2348fbc801f1e6400781bf04cb3b2c1d2839f24422a8c440826526aa1ac2132c7330d5906fe00781bf074a0aa410691e7060a099409a87651102180c36886d70dba1b8c3bb829707760fa41cf8a8b0d1e2f2a0dfc799001e09940928057063606fc9be8cdd073e0e94123817f054e02ac8c9828b0e260cc423b88bb0eda0f82145c39f054e0bc4300888110b2038a132c185042242a20dfc39f0f32003c1d2817f0422015c0ac8313014647b48c98399010a0a34022882a814724c4335400f801e2054768400f8f32028c66e86550ab6062c007876501ff479c1828706801f028c12583e10f32028c18d812511160e7c1238cdd0ab6464c00186550dc6003c3e883890dfa22ec13287a52045003e3cc80a30636222c300824b017a0e7c8f6829919ba156c8c9865502b216a407f86af1ca21b3c08e83d507a206d4950800e81ff000c0ac83990dc61c2c366846507a1028e31d86e301461d948f382b90dba1b5c3688119026a33741d2839f2326156c1068a8b05be227c16a80bd22162a7c07f8a9c8147) (q (ReplayFast.packedGroup 6 0xe7c371800f01fe092c22281010bb216c440b84cc82030d9c1cf403b820200ec3d98193118d00ee5c881311ff200ec329832b02be043c7f6413184820d6c0b940d3810a003c09880d300ba092c45c865f015233741d2828d03fa053c1e88d8f223a4334818832b02d2254a0a7c5530b5a281409a83e481a704c4042800f11020e7c1d280d315460b1c36e86d10db60c1c18284af029e11fc45c84e90646084c23f868f1969053e00785bf07d60eba069c08519ba0e944408131001e0c6c02b80d30dc6197c12b82b1045a13542a988170b5a28140fe86df0a3e0f92069c057074a003c12386e5075e1bdc0694131810a0ae4098805d074a1cfc16d41358aa6206c1d68200826304c48f383050da21b7415c8225010a003c4408cdd073e0e9413d83770fa20b0c92b92ad095e0b6440d865f0152090c167896b031d04c6042800f01ff22048f386d10dba0ae41d280ff01a70efc257408581560212063c02b07aa04c2042c1ab001e031c3b2922111a202143fe8249026a24c4051878701a6196a09ac0c70eca021412481ab0ffa003c37d830111a2488437184170e9204c4372800b01a70c0437192b30df609642078386810b003c06386fb06022344910876503561b8c0698085173a0e941cf87870a1a47141bb8389071a1d2419883390056104c14c8767051504c604a809b01a2036c4594085810a29aa06fc65504a9034e063830111a21d9441a80852375031e0d586e3018e04c406f83a5073e220409a8bc702fa0bfc11186af096a233c098888105fe04d432d8131074a06ac3c480c701be04d45e3817d0cc62204007839f03de0f6420b869b02aa222c069863b15460f9c0a7417d897a03d4237414f813e0ddc9a586af0946053a0b0c2a30ce62aca0aac417026204d434d80ff049618ec0638bc703560e7c1d2888106ee07bc06f83d924ae11bc25184bd096a176404f814f829e151c90c414f82aa4974923866f0ce61a2c5cd4135801e06ac098839f0a1a0e9444081ef018e0f6420b83ed07d609cc118814f05722a8c163809f072e174406a869705da094419686af23d2128c09a8c67068e0ec209ac1350122055692a870124321ffc400844b0a0210842e783c71c51053e00781ab02620e9420b91c5029e0c6c02b850d10aa0e7c13982310dc60e5485181d5049247c409a889f068e319a048c0910e41053e1d2850d23ce0e543dd413582aa19cc2354131818e105c0d58881046a2f1c0be813105722a8c16382d908de014c2e881b507d219740a7828d052904c6149865d026a015c38a813103f904d6149865d1102003c11291e70dba1b4418282d907ee04d4301809f07ce1344098c161026108d60d58881018e003c1f683eb046a0ae455182c70dba0c1c16c85d10b7e014c32f809f07a60fac1f6846f026214640d483f0846b003c06383ed082e0efc11a80570e2a134418d8057077e1b8c32f841904920ee409881fc8833197c12b822d03fa145c0984235801e0fac1f68225046a0f4e3de8828877f1b8c1c280570636091c0ea86130c4a0a9a1c2ca71055108d611291e705b2174409a865f0469031e20b81ab001e031c28683a5070a0e5695091a70d5d0a5621a8154818f0e5444080c7052a053c32e828d077710d440743b18a8e1f5a1cac417001e0ae48f386dd0da20f4a14ac881018e0a4e14983bb23cd0a4e18283ae818f003c20b81ab018e14341398293058e479c02b88b9086600b4707837f0d2a1d2a149c00f0dee1b7436d83a5077e0e1415c88b9254218e2139c39f0526195415382f1072d031e00786f7082e031c20c8273058e015c219822d044e0ec2139c395018f003c20b82930856091c1278433058e1b6c21f80c704e60a5221fc00f05261bdc1979355073d10ce37b86e306361b9435b81250c1910ae00782930dee0ae48f386dd077e0a7c1ce8273072d10661ca91e6882f3d140d544139196212447b88f30ef62402207c3010dc610ac41741ab835636fa087c457021d0ee637185650a2e0ee430143f78aca1d5400e936e846b08d404f43e987760ae21e9c3a5077f471429343bb848e0ebe32b8712872b197c1dd43878dc615944254385870a3dbc1634385a38a148a1bfc6f70d7218e216cc6ed1c3506ae00786e3074a0e7c0d5820d05b21d9491088d1060229ac1c6817f066224c446a829926590b660d582d9074a0e7c23f868106cf11841cb42d9874a08341cf800f03ca1f54551813502fe0b641b383ed093a0f9c35880d30cb50d9e7c8852285b31cec8f5852283570d9c2b282d9035648821adc313065605a41ad4241848242fc13e90ba8483434420890c6807709048098feb200240447ee803b201d0d9e1d2821701a221f400786e305b21d9491088d106020cc637d8339044e1d8c3728e670ef218a43b342d9873e0e9443e8397074a478c34082af241a41a2164c2c905b2105420d913a85b34084206901c85930cc481142af844a2a8c02b800f0dc61acc357865b0c221bdc45b882e808f011c4df8002846b1594098c131046a107c209841920590a2e3b68f631ed617ba0eac6650fbe00ca0e4c4530e4642620c7c94f15422a745048a9505b22a5a098c235026210542069040826340c420d916081bf1e2423286b30c5a1aba038c10b01bd003e0988071001e0ae41d28203021504c606e807180e2003c96184ef0ab5) (ReplayFast.packedGroup 6 0x5f659d867f180105060be8140866317042bc835c81f328d407c851c865b151c8fa43258e06208426b8646863700041a791cf0001008e0118000862709c419941d3802e17dc0e942e38c9a0b8a123cc87069e091a183ce8900010c162b884508607163473a828c85ff1fb400042d99baa12fc53440898dd61ba4319808885a318ac6a842c98aae062a0adc47906aa056a163ce050aae0a6c0c542c3a5560d4408641738bbe05cc357427b84f614e42a58d7684f709ec6c241d583aa00cc36e83eb0a550ac673a82af8b0e0a4a14ac5bb22d23e42149c4d50aaa4cba0afc87d23c61a040af428d909a13542a98a330f350a2e1c4934e84ff421c9a7833484f714f46fb42739dbe3bd4271426592b615242a283f510d5098e5a88964836f0b6c0db83a484a7226c129425d97f23e1c5fe4259868e2ec212bc8050a96499a129cad106822afa128c54b18e1093e4ea8c068497124c24f85de848f4c8c2a592ae807300e45264243a2be0d3c1bc424186b20d544d9866d136908d6033934315d6019c9a18359136d08c62a38f86827f002c09f42258cf619f45a1417d8cf619f454d413f80ce04fc653835502f904fe0338ca7027e05f210ac53b174d0506552867f160d04a60a08b86814304a418086e30492028434887b525dd083e4b08355135d082e033882c83ff3d7454141f7885a0b5a0dfc555148105560df8155159906fe1a381be812b025433b8dac814b4114052907883cb0d1456341cb86aa0d1c59541bf90a62b320c9cb2d0cf62c220b2c165165e19dc5834177993e19dc63c41698cea223a0b2c67b13a505561ac8998828319f433f8da4827f0d1408ec67b158d0436086854f0a722572086cb190a82257a069c14109d5034633a89b48183139421e87d3258a072c8b48ea4817b0dec35740b9894e22aa033c06700161ff402440b183ee331a04ace2b0cf636ba033c0b9173a1b8c069830100ce1c140f28225154616a4123824f021a00cc04a86fb1e16463c348838f01620304834858906f611b2058c6fb231e0e3c18082250b0202c42e38ee70b620ce414c8fd8812b034c1808067044a091c55185a9021a079412780330dc641a40bb93050182162421e84e5027e0d72033c067037e034a033cb9d20d2034c00580670fd2025429681ff108211043978193042902565ce906901a6019c3f485930016025425c88410e5e064c0a780bd02820554105853e817b034c3f48b9d0972064c4c4800b146e0a64357803f26960cca04ad06901a6019c3f4832500160a1405e82190ac6047404b8017012a0344410928f02c904762c987e92442050408e80f304da091c14f40f3828212c428540bd81a61f14033cb9d20d2034c033852d2326163c22089bb040a083c40e80bd02d1019e5ce906901a60c0400580f309721acc3a9806723cd082e0c980bc81e7034c03c800b07c20c8490c820b0ff21ffc3fb87ad08fa46441168449046219cc0798b9717421c745c342319c7a37ec714871d19dd08b6337867d1d462e22105c7011dea1bac700866f1bf1080697a800c83ff1f1494e41d187b61f8a046c08d021d05962db8164831f27e40c741cf8cea221a0e3c5eb0c1506fe00585b483570d341fe41939e2a30c20c7cdb90cfe2e82048c7cf0aa202420bec67b0cfa2d4a0aac4f702a905ce24f85bc82d312e48e18897177d058633f8a6282bf1a7c3574155914611da0a7c2150bcd04fe8b4868c826319d433e8a26823b39ec334928f023a11c406b92f9079a13cc0a683f0823b39ec334847480c3047414e80608227374c74341018102083c0c6408d8a8e03fa030c0610fe604048b0840122b50186046806081ff03fc33d867d16d9043e2428730811b02348ae840322b1040620683fb22d903fe5bd867f1b3503e633e8a2881bb229433b866681a7002c02440918fea27d2042c1b50b120a3c019407184a63862033c2990665019634c839080974b1c1c1404784fe17d2007c00f0cf219dc33a8b70801f0b4433d867d16e9002e007800b0c0a337419d928f00960ae2007c00f074a002c8ef80f900e20ae43a28264801f002c00788c900160374609400f8016011c032800b008e00240268881001e0e641898285053a091c0338aa3058e17443ca8575010a0564131839f05860e948e481611055021600580710749019e06e800a808f1ee4005c00b2586003c033800b0fd2489c023800b00ce1b8c91087750749019e005806704164b7493a800b26fe019e007800b00ce1b5c65782c7027e011e2b2804680cf002c0338789074a0e7c0e781d105ae0bb40df406780160e94101800f0dc6019c16386dd0da202142b28c4b260102163c3906880cf019c00540698952173201dcff51acd00961e283c716d9002e0558085001e00ec91088d119ba0e9401286fb06021b8c02e87fd00d221ec27084af081e002a034c85b1035009601d8765001e1bec18080850672089c91083a519ba234437188d504ea01a443d802f09c200943cd40698dc6206c09681ff07663c7a01dc0850dc6034c66e839f074a084c07f803b119e46cc157847e807702141d282130dc6034c8cc81011fe60e7c07f823119ba003c3508399263e206c15886dd0da20c0c18d8113095e09741cb809f255a1d5c17a8445059200ec0488068820302143719199038e41a207fc08519ba0e9410980d31102))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc4f9806703e6027c1a08cdd06f1027e0e1816903e6202c2c78067069214b425c8841037211048ea81731d8e03d42d882b9077a151c04f41f383e6095c033817d04c33b7c4008501073e0e941bb81ef248e1a0c35784a30b9e4c3212bc067047e33741c7423f8386019c25c86af0d06491c337837700020e84948423190ea491a0b4c04902d2070c286822502fb0d040be42258cde0716503800082d305a40e181c503e7202c1a083b8838b019c2c4839f1df20e2c364888106f61abc35986551a42127c1984169844a07140f9806702d1089600581f3844a07140f94225838a019c11283411f81089640581c58092070c2c487030a1a22041128395038a0e7c1d2870b08fe083436385a70d1e0b5416b86af04d2117c40642258386162438181c5073e028c1d281410e160ddc23f934b0d8e1abc907923b0b4e1dfc16a82d7053a117c1ae836f0b36062c2968808838b070c28681c483fb4a4400041f58cea19f459f41e599be132a0e5cc29039630420e1c1c300ce19ec00581e5068a18220f2d2ed18a5072e1e38230826b340409a8d15078e15aa0e1c17d068219ec3378c7a82831954051408d801e02340a08d1b0386019c7d341c3801e02340a089c4836f209458841418282023400781b6828305041a787ae837f09b47d141b780ce1d946534141801e02343388d48811b02340a0416582ca4bdc56d416586ae0d544ac41418c8a003c33d866f1a3904fe09f834f1a2a345c1968d00827f2fe45f2832d17f504d668a85471a010476090810f93ee3b7a07cc539135503be0778357102503be39c8942811b1d9404640bf826a1ec2046c00f0396003c046867b03ca2b6a058c0b106821d3a058cbd5068a2ed2046c00f00ce19ec456400f827e02fc3b2808d001e0d4460080b1077d003e00780bf027e02c40a040bf801e0234005825881630b5416d83a5073e0cec10680be811b02343b2800f0cde19ec5848351000102765ff835116090236007800b011a0d441a0811c811b19ec0b2400f801e01e403380ef001e01e409f809d00ce0f5c15d400f813a003c6818db8801f023404e813f001e36b46df8c59016236a42cf87728163152c6ae400f9b7e003c07c813f0caa0b6c18a86b2801f003c07c813f013a019c32a81bb01620aa415087a3047e0b3c12b8b3a81f304fc07c81b7011a316409f809d04c20e7c08783770aaa116440440f9827e0274046806701f202c20b0cb3b06a625c207cc09101f2152c29c8bef1ae60d041588c6c81f302446168d7f068214f464b82b11be102c609f809d011a3b7c33f816110022e5c2808b631ce224e40fa859b0b3e16844b88b8f170e15543c1409d827e03e4058852d011a02742a7854b0a7206fc33d89b903fa356494182aa813b027409f80b10a5a02340e1867b1ab614f46d1822509fd070e04e813f0cf6070a0dfc1bf01f2195c789409d81f20272155c1ab052508964818d4110e61ec424d8d6301c506fe00780f9816214b409f810f01f106de296810f85b61e8c16a83a5044a0cea07cc0b101f2152c08740f98cf603e4058808d027e070c1a08d5b18ee14f40dd82b11b4503e603383988163011407c80b1055619ec4ea834d027e36c404682db18b20e9405181b71b5607bc39f8655037e12643cf8da68557063c058cdbf1dbe1fe43be80f9011a04fc33d906905aa0b6c62c82ab0f4609841cf83a50c0206dc051829f06ee1cfc43681bf0caa20241af8e551d5a02c2130c2db05aa04fc19d41c386a6273207cc08d00ce04fc21b80671dbe200433d850117fe31645fe9225175502360468dbe813b019c1cb408d81f2023475681c320d1023609f80f9011a0f5c13083d3068231e433f8b46811b03e404e852d011a0b6c1d287a3044b1cfc0c541c385aa0e7c300886d269d02761128ead037604fc07c83d704c219ec24c87010ff215fc3be87ad07ca0b5416d839f074a0aac04e837703de0d7c52181c319850f9633e867b021e03fc50e80251121089607c8067044a0f4e16d80a30c020f4a1ebc63b106e4cb2130c13f00ce302c1dc8c2d187230045f78edf094a2004280826107490f4e43687a308d10ee6033817d8cde000206ec35301b903e60be813f06a60ee407c417d80ce04fc1e983b902f90f4e09f806707320ee616d833b05a90e5e1ad8396827f337409f432d878e0cb21bcc57312dd04fe09f83b90eca0de41d8c3b102f90efe33f8b3a87730b5416d83a5073e084c05fc389017e006c9a743b39e0e1e4c14f416182c2288a1d8c35301f10ebe2a983d6873319f433d8b3884b3289493d41f38cea094a0b2c259156104fe005813f03e60e641a88164873304fc0f982530cea49ea1c7c6750c8107ce66e8067057607cc33d838e872f30dc33b8c00871f25ec1a0899286930d241a9854917650ae64a5899483e70d241a981f2827f04fc16d80a3074a33743d1873f04260ae405f8395003611a209fc13f071e05041a88347176219ec5dd439590ae1a8c1ac88e8871f33741c742258cfa19ec74a8224871f019c15d806706f1011e0158046870f019c26742398be608e2197c02f104d0c3e0338810814f136405340d7865e197a01fc0d7007d08e6187823883c31c0c0f0437981f219ec33e889886cf19ec602435b8cf627621a6c67b0cea370a19dc3a5073e478c07a85a6842b273c53182151b49) (ReplayFast.packedGroup 6 0x6141f5820d0e2e392a042cd410aaa1ec443982931ac60fb42c38288807f019c11c8067010a27b401f803b00f202bc32a893102e604d414c829b04e23c3c10e818703460c244d1837b06ee06e68d4924683470c6c09a418793da01e45d683c705a23bd43fc87ad09e2046410d4135807600fc0428e05026a0aac16a41359f461b2436b8e05233e04d20b9c03b007e02bc32a8067010a27b403c91fb1dbe1ffc23e813b02e6381412f8531090d05ce0c38299026a05cc76b418785aa421c0b9c33305be3e8a09ac6fb00ce0a6414e833310863a7c1308184815f019c04289ed007e01e432b827523761b5c17c86c9233e1c2c2c480af026a19d42fd818709f620040b9418783960d3c18b84f11a5104d633a81350ff205ce76f8c16826b1dc43d681cb069e0c6442381a2815f19d42834085807e00ec0428067047102162c981870f6239d41e683cf0c3e3e8c32a8e8d0b8500fe033808513da00fc01d807903e2195409387010ff21eb40b982db05aa02bc33d80890b163ba42d985a706520cca044c0ed011204d41a7825c82e7019c4f680790e021fe43d687d9047605c633d80ed02db02242fe86bb0bd613b46ce41278dce1ba40b9408984d60f1c50a4085807e00ec033921703f900fe01d86fb00ce02341228299053a07f47028843007e3a7c0c2836109b6169418e403f8aaa38143d88873031a062c0d592a10ebe35ec09383eb14d900ee01f803b2586019c0428238807700fc01d80bb01120b6c76b824502933ab40dc4133a5064d3c3874089810a4a7401f803b0266158c001806700f23d843c2857b078e052432a808905c6087438085eb04760fba0a4c067047d00ee01f803b258605c201dc085007e019c0b881cd044a0e9443b9363052a07bc947865500ce0f442b1929d00f209cc33788010a020524017929b05020394821917122ca172c1ff803a829305240b688c6839b05c40428563007e3ab41d2839f07f21e140e6928882e3021404bc06703f9021601f80850b2e02ec099809725863a04101817105b624c42ad838919c602dc0eb82450f9604ae91f80c10065025e042803f0256025c0338243069208146718123023202dc03c813f0ff21dc410e80670476091433781e31dae0004259834f1cfa0af46594349825604cc05d844d02b20a14166855b0006467c74980391cc904ce14e821c825702d409987690e3621dc10e8ed7048a0a6409582ab90060cca042c03f259a0212135c3c7078a3452063c6d70d921d82042c0c7007e0454042829904e209b416a8f0305950216033866f00c301e4123813f05561fda01fc067007e0214030826b0282229c1a98fc0862b09d4227829d0dc20b3c0558ca4859f164c13a844f0282158c74680a704ea09342e191ba84d7019c03c865712620e7c1bb838d06f61abc341826b028e26ec2b0924702363adc75c91990e160a542c484d284d71e1c944819d01550186042803f00ce01840a0822480c302341228085007e01e432b8ead074a0e7c1bb838d059e018430282cb0c7901861e885611376023403391e304d61a0435780610d0610bc9238353086d0b3e1cf808d048a019c62c83150c0a0b3a18ad29d0ac60a54072914e810b00fc66e831506921be40a082752506210c1a6808504ea0b5419982df237502168c9806700f20914126829d1d3e02140c2866f0cea07bc3f38495099638c21a6c03f062a0d2437c8275108633740a085931d1a4a0c15c833306ee19bc33a884519f638844bf877b1c610c1633783048693337403380790cae1124756839f12620ddc1c6837b0d5e1a0c18d83312326491c38087f90f5a19bc0008e091bca0cd64418a9086634a5c3c3431b8532059a18ac03f011a091417acead073e1804167d34f0c7900fe033803f047319bc18d413f931e3c62063c067027d00fe01f865504ad005e00b80c682c71f340b1858f09721d4c19a86d70c4d00fe033803f00f208e4337848685570aac00042398112090c38087f90f5a19bc00082ff069e3a8c693413f80f219ec09f403f80ce00fc32a825281c31564053859304ea1be442186e10afa1cd416780e107261c1418482390b0a1b7a070c0e105ea3aea183c07f0b850b3e13a928714ae0c2c28d42b98e061b8426b81b506c6049c3e0425780ce094e129834f1f81094e337871083e3019c06c403f8cae094c12b8841097248ec2ac81f1007e213c189869e84af095c1dc421b8436061212bc067011201e412387010ffe11f41a782b904be19bc12b8d0e8573019c123808900f21c043fb866f055746441a78d5500860bfc134d2f106ee0cca130c4db0725095e17f8d4f0bd61792129c0670cde19ec183425180ce089211fc6750fe108b62d092f119be172a112c0dd06b507f633d89a683e70c2c136833883a717f42f586751b75036633a867b12ee0d6a04bc597012e00ac06c80db26ea074c1ea41c58302060c67141c3801604ba0dcd34f073d04be1d2809f040619bc0fe40b7825e02da0bec22d241105ce33d8dbc813f011404f804882d31bcc0338b7c813f002c0be809f0cde32a204fc0490016027c33780010682202c64c825104c1027e005817d013e14b40e181690422110440541698cde4b9a04fc00b02fa002c04f81c302d207141ca82111df61564220859b0d0e094a0b4c23f1015027e04f800b02f9027e005822500ce)) (q (ReplayFast.packedGroup 6 0x4cfc1e38364808f00d403080d91262011c044ced7011209c417683328113087412288770112045c1bd802f03c502261c9810d1345011e0308035242e21dc4f6803b00f2049c38087f90f5a03b409d823b106e19ec150808904da059402385f882771c043fc87ad0fb219ec0b640ed8cf603b206cc28500c200d490b86fb02b200ec166807901b2113405d89ed021a0cdc97a919f1fa63a5c0e280391cd5043636b86c9233d021e7d18307054900d6039893100c21bec01d8079021a053c12980350612381419b825f04e20dec1bb86b10d0604ec9238086806b00ec01a81670541021e16886e908f648ba01ac061010e053c11d866f00020d3c6598a511a4e343c17d83c7006904ee8fd813b0dce11ec76f416584e20a820a7c061010e27b2086c061010e01e4046823b13da049c38087f90fb21eb40b84087810e03c62c98e74810f023412282af0e8501863378079048e04fc3ff847d00c20bfc000825f069e353c0e88d0e80770434005818501e2043437c814f010e0c0401d83390c3648ec07c412d8eb6038a086c0f100762554043865b029e24c41d2839f04260e3407184b70b5d03c604380f10aae061c3b2830f148a29ac0048643031a084445a40f1830e002c0438187103e488409c8119007601e4069ce5301a61b9c057c66f0e4e02ba069c1930e4e1bac3378e08815f068c050cd2706aa2c4a043c087001603c437d81ad010e0c048f392210076034c0c289bf0aca0e1c33d80af000605942cb88950141034e18087e9025a196c1c3810d01a63bc445a861502f5043610c81af0cde040a078c087001606b401d8087126203c42af92bf0602479c91081850df202bc1c38003014203e633d816481e3021c00580870602479c91080570492218c3f481ad0dc600ec07c818501e2158c1c3800281f304341ac835501f226b20d6c0870602479c124922100ae1b8c0d6830f134629ac13c800b116a1fec3728cfd072506b649880872442049409c92270602479c124805702321b8c01d8079030a1be435c800b0e9a042608486e70dd634e41aa8b1e8213056c380866f0ff220043d685010326068c08482d91b91068e9098431162e0d5469641938f8634ac1aa8b14813b04241aa8192810f053c01d80791262061c4aa83a5073e0e340f783770ade068c043895b04ca19ec76f924710021a0c28086af09460dec04e408786ee0e3403c84d518b2196c0d686af01fa085c34987850da60dec39d808719a506b6341861925421e0492341a38ade25541cf8377074a07bc49882c31dbe2024923880101ca1a0c2808c590d5e256c251837b0cf602761b6809c830f00ec0a78931030e196c03983a5073e0e34106837b0b5e038a0c3c03b030d01ce3378072830f061c04692cd007d061e01f8ead074a0e7c1069285259a18f20c2c03b0cb505ce1d2820d0c79053e01d865e823719d4131835906a62afa057c3010dc61be443d91bb0222185400480030dbd025e1dd83511f8100fe33d89a8807701e4033803b007e02bc32a893102e6025c30292c31d5a0e7c181814706ee0e3407184b70b621abc3418223063643e42278735048a0a7426f934f1db218f42969247023606b47549198812f019c03c82e30bd61ba404b858f097248ec34181851e1e0b6c10e814f033a14b414f870104be4b4a0c2c06705c61ba42f58f6100f208ec0c2857b0a8e0f1c1f78700830b09341228067051a154c3c28513040105ce32a80670aae0cbc080815f0606036c04682d524760da48ea415f8aae0814063818d05363e8a06dc067049a0a6414e8fa30592031c0a540af807e00ec03380790cae09d40578cdd0c0a4b0c1cf8377071a036c2c7844f049a0a740af81471262038c25985b107da177c87c837f0a5a1a0c923811b035a3aa4385415f8dc24a5c65240db873e0e34961860519ba019c1d783b307a2051c7f9815f0136036c40c84c5039219d4482415f849a09d407185b107da43e435c873506fe1eac72540af8cae00fc01d8067047e02ae13a85570666381452f86a6807f00ec01f80af02e6057c05582d505b6087419d40ab873e0e34498837b0d5e05cc1d28655048a093414e80ab0aca0cbc0f191e3269502ae055878682bf00ec01f80af02e63ab40af831b089d057e0578655007600fc0b9815f0aca0cbc1cf838d074a24c437d80790e6a137c0c29363008e038c1f384f514924a843574185937e0e7c1bb83a500ce478c340818482bf00ec01f80af02e6057c04682d5089e3bcc3c2415f807e02bc01d8173074a195414e815f01561e120c2c6af0d06491c33d824e82e70e7c1c689311d5a180407180c306f604d678286af04464a84524831b0381030e30092cd10da0bd2057c03f0076019c32b8275015e04d44df8565044a005c227829d0006091432b928304ea1bec38791bb271e1b2418680c2826b00ec01f80af0cae05cc0c285931d1a04d20c2c03f007602bc128417384ea113a09ac2450dc2195c13a86fb0e1e46ec9c7838d0dae0c3409a40af8cae4a0c13a86fb1a820ccc7d18843232e4e3c36b86c90616021405780170186299416a40c38cae093439a81d507d6035c9508569036a081c05980c2815f24d432b808507a24b3405741358cae093439a81d507d6115406b40af810a09d47d1830b0d921b5c9c786fb10863504033808d049a0a7439a8e9f03aa) (q (ReplayFast.packedGroup 6 0x18610180b680bb09d432a84ad049a0a8202bc59701760d24019917280a708ec787404780a6245a01fc735054100f62d0862f25e100ce10f81f908e500c61bd933106f6038c1a58bbe803f01fc12d86b90062496200bc5950dc21c2c365810d25ea0cda004c009002e19bc33e8884802f005c005800923ca002400f867d0cde0d4c4b9401f802e002c00b8cdd003d00be10885e11d8e3504037818c804b038c357838d05e60cca00fc009003e19f43378aa706a2479200fc0090cfa00bc151802f007a005c0048079003e35045d48025006600fc1bd86af0d661a0c9508655248e0ddc4d1839d1ede0834119403f8cf619f41cc80ff16de047450e40338cfa19d409881f5172a04745bf402580f23b7c3fc8009002e350401f80251e0a0dec07186af041a1a0c11840258cf619f41cc80ff16b20094019403f8cfa19d40fa8b7f07520f1c019401f805e19f40048079007e007c76f403f97022e2c1968b6a805f19f40048027005e2d741d3402f8012009c01e8159002e01e40178ba91d5a3b7c3fc808b0cfa00fc0238b8d170a2d342d1856c808f1b9c041804383ca2022017c6e10b0e3be403c8009002e009c01e8ba91dbe1fe43ec867d0cde00bc02191e4805f135c2c386e1009606a40a68019005e0f741e085fd0bd217ac19286aa808701e40ac803f09ae161c18b80791dbe1fe43be857f009606440de81ef073a0ddc97e8b4e807f288450d883d143e20ec76f88010a021fdc8c886e725e216843f7838109961724245819a807b4b3400b403b80ce1d72019c7d90f5a13b427886bb1ea100ae18581be804f009c0788865061609dc7d14027a42e1f1437d80bf011a08ac1494017802e0024337867d16ae019c1aa8aa6803f1fe43d6817d0795005e0048b57002b0d3c8f2400d987a0002004c931001a00543b28067007601e400f80270012005c02e826f033d00263b2830100ce20b48dd8009117d005e01d801f002a0e1c03c8017137615843d3800d004e2624166802b036602ec052835501a100ae00f801500ce03bc11a86e7002e01e40e7866f04821c9c0508b1d1d7a258a013c015001600fc00fc015001601e401d801524421d94124802b002e003408c8067103e034a00bc00d002a1b8c01d807911620e1c0cf9199002a0034458800b0065003600a800b002e00543b2922100ae1b8c00f8027013622d400680430e16164c39e401f802a005c11a86e70eca092491080570602019c371803b00f2007c3f487590086165c01e86fb0c6e3be40cf827f03ed00f608c92bf018202ba00fc015002e08d43b2922100ae00ec03c8043003e0514088803d148a0ddc4df85651012166c903403d84324afc2af866f0206441a00fc44d04321d94124922100ae0c04371807909ce218c07983cd0cde040c78e90fb070e158c80485050df600f43bc8f0921fa43fc1ff83270f1e007a021c017007f0054019c06701f1005e00a800b002a488409c92270eca092408c8067007601e4498802b002e1434084402b824a015c18086e3061e29ac37286b70012067a00bc015126248840928139244e1d94124805706021b8c01d8079002e1be435c874d0b321e2477c819f04fe33a200bc079002a019c3b292210272005c3738119061e056c33787270139005e3378dc0802b00ec01580a3002a046c01583a50076005400b8255021605e200bc01700564b0c00a8079007600cc0a3839f006a1814051828b0d3218f41c8858f0e163afc33a811e80670e7c3708ca5033e067494440178056005401d80a30236005c16d8015007621fa00bc015005600ec051811b006600ac122801702923b5a019c03b0056028c00a811b002e0e941cf82450712085c9a78cfe802f005401d802b0146089200ac02b19ba0054015803b0146025a00ac03b0056028c03c8285006a005437c8275250605e41998843049a0e3400b80330f2a3e8c8eb869d179500ce2ff82cd2326156c89482cb226619bc15a4017805600ec00a827506660ddc0518079010a19d43f383050e0219bc3fb8e071c6245d47234015807600ac01a80a300f2005401f8675002e0adc154807f0086032c0194043811e0f441b381a10086459c18b8181213d005e00a80a3011e01e411d8043002e011c3378e40808f08ec6a080790bd63bd43fc87ff0fb211f42fe83c100c21bec040800901c6210c0e0938f008e10e49a940618dd21414142815900f20a9c12f87e3038e12243a89024806735046b180331e0a038a021c08f024e0684380919d03a500ce37d832f2602137c019403f807600ac00a80790fd5005601a80a3056200fc2c98e8d05c200540b282a905aa060c1ce83890595005603c80a3089200d4170852d0e021fe43ec8675100214043fb91910b2608ec126866f008617ac2fe83c1002a05fc1ce83771c0e391c9788e3080873914717822d1c0500fe0518dbe806b09b412282a0805708e40398035007609d4150824d005624c4256402b807600d413a82570d5a1a5c021802b047a00fc92c4043806a095c01d80790df209d442182a1049a0a9c02186ad0d2e1acc25b808101c5010e123813f0fee464433782ff00020d3c02188eb1aaa2cf431840478e6a021a01fc39302f500d603980350076094c35984b70d5a1a7c9a58312806b01e40308035242e011c5ec803f145602ec2a289231dbe1fe43f087d90d76) (ReplayFast.packedGroup 6 0x49849948683176e1ad201ec009000600cc419800d10e214f4375807900de48ec35a868307b620e476f87ff08fa183c12f81628067000c0068079001233741cf80d10f161c943028377071a038c29e8017a48e12dc8d4400d80f200240068833212a005c4e288390dd614e438088010a02168449c8870802f0024001800d106601e484a8015059a113441c86eb0a721c0440085010fee464435092331f0a1684978803d0d06122c174842711c6237c49284a30d62195435a8b45033100360018015001205041d2839f089207bc1bb800d0186008c94e80d110461c92006c003002a0e7c1c6837701460504224800900f20dec3578683001a464c38092470ff203446ff8c391c7236346ef87ad259a014419a400d871a3ab418d8330800736fc00b8003002a00341028ce3024604642c780bb006602dc0048cdd106602d441c803f0df209d435c86350c76209406c40178012000c0068cdd1066005c41c80791062036441281211f8100fe004883908c61ad4419807d10e1005e0018015001a33740708003001a1564170826d00123374419887108c620e419983770d6a14f47d7400d80120054001800d0096165c05d803310e2425441985370692005c2ad80570df209d431a88430be200fa02bc0091066425443885370aea015c1ed86b48097165c05d82031d02018416d8ce303ae0e24122812302550036004800d006b2384231400d801200348c980692506012c03280351c2e38ac6ee8c37150a03b4678404ba5061be413a8843035216248cb804a80d315d48c9855b0cae4542006c0150006002400686f904ea4a0c42182b900ca00d471581031b1501960048e2d04f637fc03c86eb011500d6004845900f200d46f880691ae500d63738459006a35fc29c808a806b1b9c8fc853d0d0e38a2006c5930012195c2ba803505c200346138dfd1b1638fc71b80ef1c750036006852d0d3215d432b86e70e021fdc8c88087236e11640678064810f389c6fc8d870b4201a2032c689236e45dc86d850f0cda37ea006c66d1c79000e004837d1b7e002400a800d107e18141cf838d01c64b0c1d2858f0966019413a8fb3089e0c5414e8147128e26ec2b08003011d01962c7865700ca092c1c881950f0e26ea032c561142601946524023985a0d4c4fa400d8046002494e80d1001a021c387837700f2491c404868301ca162c046408789824a742b186570aea45f441f80b90f150036004801506fa034494e8563004606cc14282cd0176165c76b821d0452021c6e881330d32042c32b8575013a00340524023804600241be402380460024068800900f220fc11b8edf1002140404a86770429008e01192bf028e157c00489472121008e00a82cf001201e441f929d0f161c9413980d10ffe11f4011401f907204642a3810e802b007c00a407d8dd614f48d187ff08fa01e41ed8faf0d12029c307401f803e3374004837d001201ac03e8009076101f600f80e92586163c4c4865500f9008e37380f906a6008c61940f993fa48744fd40e9801220fc004867902c1033e67c80cf05020edc1ae40df8b1a1d0a017c02f010901f63ad8030805f16342ac802e803f0f8400f80090cc1007e00f807c801b0d4c006401f803e005206dcd3d069e3092026c8311dbe20042808043131a03e2021c34f0242009e0878d3c803f007c5ce80270caa09d40dd80df009a12b2013c01f0a9601e4004802700864b3413980d10aca0e941cf87f7100207bc1bb91910a022eac91592470b36036c3e34043a0d200245ce801f00862e843398e3c80873ab42a580790dce03a426e8f05036a0c8c524859b008503a603c8edf0fee46440048d4106f61abc3418c4f171e19cc70a4027803e152c013800901a201e413988010a021fdc8c88c5901d20e941a981ef01f32eac61240e993de27ec5d58cdf0ddd007e00f807d801201f2069c99706aa0d445ed407d83d2479200fc0d301d2005413a86550df206ec00f80df1f6607cc03e825a81d3034c2a58079001211243808801020e03e4074883901b213f441940e980f2152c3808801001203a407f818f09fa04a2074c0e9001201e438087f90f5a48648f281b111062e1c3398dfa81a3034461c40e98b124d8c8d0839f052a0d741c1838d087603a2083cc5901f1005600a832081f301e42a584490e021fdc3db800901f21ad441c8459099620241cd8d31265234f207cc4490a9601e40048ead01164b3407281fb0749022e38087f9011603e422c804281f337fc5438cf305223862069c0d3001203e45978351186d03e606980f9020709d403c854b0fce1c043fb9191001238fc1348dfc81f3034c03c854b0fce1c043ff847d001238fc71b8dfd243a38ea077c6f101dd03ce1bd847081df2d14297921c81db0484403810681b741ec5e392a481b34c4469240698a963b7c40085011012337c03440d38d422e72068c3531401032e1bd847481831a5432d40bf99960e6c66b40af8b120dca053c3770ed502764df85650139028616b82db04520a2a046c275271e1be431c821f13c207041ae408580ce0234426870d010a050a04ec5750cae460a047ceb70e150236961828c810f029c2ea83cf027a0c7a042c30d03cd020e18486b30d5a12dc69040738aae0cbc015923b13120bbc06d82d480df19544c4401f80ce1be40a082750376195406f8843003d)))) (q (q (ReplayFast.packedGroup 6 0x7600181688037000c49e4019803600645f7401b800631b4033800b15ee0d0c6854019800603aa007c0510041001600c8005000e162438181a5001d001e00287030b121e2400c819700ae001c24b800f8e161b242d440078032001438185890f12065c3c38007164a11b2003cb25008e11ca002c589000a001c38187890b8210f424b801a800f3acc003837b000a007438185890f1200c41c58022800f1624238846d00aa001400c800f177e1abc359802d0c3600d40d385ff01ea0f0473d87030f121c2c79180070f0e052a003cf7102a63db47a78f371d523c3472d8481050e10140b7800700c500c638586c9056500762c4801d13120a3c35686b30a420dea00ec019000a003c2c48655003a2f2477c88950d920acc1c58030803b001400e80490caa00640078589005a12e425a84bd0d520a3c09b82f706f500b69988bbe801f06940079304803b001438185890f1217042bb801b801e1c2a002c7030f0e16243c48005003200b438586c917320b0425d843b003a10f436483710b4e483c3648b9900360b0404c837b019219541ea847524b60e94011402d8e0615dc38586e30b8100763598019003a0b0404c837a803b422416240058b121c0c38585890ace113436387d3212e0d741b580051ef611cc25a84bd06520da4356801d050a19548d78f231f023db479b8f69044200f4792401d8d821b24371833d013e0962002c6c70fa60dac0d3858906ba425c37086e3003239ec4c0802d097212d425e89170d7a0ca41b4801d1f9a1ab41d1803f000a3c3201fc6e3004500161428fb71d523d947c08e5b1e6e3da41ff816f000900b63639097003216245df846d01aa02b4370863f0589006602b893100320b6c16a80b3057a0da405e401980321624381870b1262015c01682bd05a600fa016c6c912620b5c15980b30ad21abc25a81370bb2012200cc0570b121c0c2bb843b00321c2c364837106ea169c05984bd00a5006602b843d087615dc04d8589005a0064188807506ea169c15e80b305b6032c00c87030099015e02b858916420d7202bc50d0b81014e16b82db08ea0afc281402f838600bc028c00303860aea01bc003006d005e00b8003025e2612017c067005d013614b8b248097175c8f540439d823afc385403f86f63dea01ec5ab012500ee001812f04b100d63e9810509c900ce0018ca6805f000c0aa402b800622b2013c0030575004e00180128023000c05840058912181c0038f25002200140ab83de804b000c2e2402380062b0a010c0030091007e00181c3009100260e1800908b237fa00bc00305c900560018868801f1b241ba400d8c323942004c45900e1000e4408003001a003c004870500162914535827907250026006800306021b8c00792b3001229ac3fd803a801f003410580028013000c03380090016003a006c00300ce00240068015244204640108017103e01e41aa801f1a9a009c692401780f2005a010c009004601e4010402395ca2c6c5938b31017e2c42010c3551a9a34c44128d24803f0d540ed4017963606dc598401580060c040068cab00ce0024007c511041d00360058003800600240698009000601ac96680030012034c0048015000600341cf838d074a028c035820d01c6028406086af06f603dc007400d812e000e0048003001a007c00b92c3018e0df4055815f1f46268c04183b4802f0054006801f0006002403c801706fa20c4438826701560c0c06c88390a8e00840218e9a802f01e4006801f0006002466e839f0c0a00bc068878b06ee04b442880168043155c0808267131248ec03991d5058e0da40f6401f803e01e40068003002a0024010837d212a21c490b805d0112152c06c86b5138a3bd425283c30ff21ffc40087ad0896140427884251ce204640368f4c8043007c03c800d000600241d2839f259a081c1bb838d01c6008c0688091101233542cf85f513de0d4c612401f803e002400a800d00060df402e86b51062425403c88710a963bd43fc88010f5a140401089c50f1a4a2c5ed859b10e603641e1889080430024006801f00f20054001837d00ba1ad484a88710a963bd440085010fee464441886fb01e220e406c804d0b123b8c2cd8b451ad6352200fc079002a00340018009074a028c1cf8ead071a007c061820d06f604d4012401f873e0ddc1d280d1042e024407e81b8801b01e400680212586000c004837d0aae099c90b820501b603640c4801f10e1008603c802100060034004837d08c6155c055802b0d6a037c06c883910e21a242a38faf1c4a282a010c00d0012337441f803300f2002466e800301a20e7c0428947071a0ddc0a384b30f1621442c186a4801b36fc00180210056219400a8009022600d40068463212a21c42548009212a165c03c8839084e04342cd859f03ce3ba406d400d8056367c0064035801200d4001802100562194004811300f200546a08d9f007a38ac61b8e3f19e23774542812101da3b7c70b87f91e0a1dc43d680e300a639ba01ec009000600840158865022600546cf8d410cda0b2c0ff8fc11c7a38a46778ddb19fe03b40718f051c2900860048021107d00ce06e839680430024336802113f90036740934f1dad000e001800d00f200240198833007a20e44e288710a7a0df476f87f90fee1eb48c887b725ae0364370858d0ab2045477c81ab01b6) (ReplayFast.packedGroup 6 0x54004801f002a123c00280fb001e0044296800d0d821b8436383a511020e7c1018cdd00ca176402b91930e761ab47db81b5260100560078019002214b436086e10d8e007400a802114f20e9200ec6e107a20064008800d00b23da491d840700263df200ac00f0032004400680050dc63e4c2038fa10026007466e80230536195479e80150c0e3e9200ec00f0022001437086e3008627b47658eae80233dd4008801d001a494435685751ef90076008801d001a001436486e100261abc2e9806100ae156c0c1829b074a3e8c0244013801a004a008c01d0dc2004422185190032158466e801e803b003c00e8005018a00343568038803b003c002805700fe007400280570052195c00686e11eea471c1d2802b07a21c5491d8f890ab500a6002801d001a1b14360829b0caa18e400783d9091e0194002806d0c76007425180190846112c3ff86e31dbe00c200ec0051eea0074282800f030200a4754401d800a1c24370856103ba156a009c0050d82197c14d804a801b1a0c002806d0e121b843718003001e00640068cdd0042004c2418547003a192c04f8edf141608143ff859b089648a42f1402b8032007e0108f64801b003c00286e3001a060c1d2801f0025003600780050d821b8437186c700ae02047ba919313da0e7c44085690a49002600286e11d850016016800d000a00640048409082a106c01b802b09723eaa016c00500320024370800d006e00b425c83d100b500b635986af0c5a3cca006c059000900267268009000a006401b86b30d5e398c200840d1cc218b472f4009800a14b4007818d0006002438486e10dc6175c016919313da319c44a86f5073e0cac02e40059cb600147ba8009006e146400885d30d66003435740118dc214642ad400580320014008802b8dc20f447b24005803200147b2801187fe3da2002cf69003200dc202800509723dc2002c019080a3dc400c840b1efa3dd40048491006e004400285b88023119c00486e10aca05ac38486e3002248fc8d381d905d50046233845b0dc215942ad85050e12225422680370ace03cc16e8f6d00aa056402f84810756024c3d08041247a1cac01d83e30bfe196c1428a4d0c9e39cc0bf81df1cf1002672d80690d821b8c36380090a0a14947c4848f00323de40088035001e155c4a48021073e0e94106806302fe038c1788ed51e6e3aa47a781eb02a249bc19f40218dc21b8c01e40119eca01a40048f890dc21b8c8d783ad164a0e140104009801200447e7800f00061b842ad8cdd009100460048e5b00d201bc7d8842900563e7a004ce5b00d20024008806b1dba01be204801880d710a476d802b882a0062008c009001e01a401b80111dc900260348037001214240078f7500231b842ad86e1097233741e8802b1ec90026034806b0e121b1436086c90dc21b8c363800f000600444408601073e0e94004855b070607840c58791091a1762035c06b19ba003a035c6e3002101a60348e4d006e1acc357806900d63b847c480190c5a104476d406b80d200dc35786b3001a393400c8ee1080a3b72034c0370d661abc035800d00d21b84371800f00e239a4732806f1cc101c600786b30d5e003400c86e10dc63da42028fc31f8e01be2ad850f19ba0042035c0370d66015c32a82851f122f1c03580370d423dc472d827d1ed901ae01b86af0d663e243168f6480d31c2436086e10d8e14b42ef85252325010e37081750a0a464a01bc06b050a010c01b86e11ee2396c79b89c300d21ca494680190822101420e8f651ed23df453f862d0cae3c8c17388d680d31b8c03480771eca1b842028f69075a228423b8ea90c9e057476a406b8cbe02a47be40438dc60084035804305f901ae00182270532010c389804880d300d403d4043808600dc7be8f711cb6187c7b484050031010e01b8e5b1ee2107400c4037808618ec01b82a90151018e07e85a68087010c72d405d85e2395a021c03700c6010c32f8657070a01747ba40439cd63f4c021805c80c7018c01cc6e30071018e37080fd07e61774264855b091e3e22030c6e10aca15842e98f8880bb00642048f6880b7396c20a8f6480b30064370804c8087123c384801900ba1d1c6f0850500b205d4021405581ce3a1201bc061006e3d9201cc3a500a900de01c806300b6378438486c50d821b84371801907a2225401b80d7019a015201bc6e31cd64944066803680c7195c2ba8e6a80731b841e886e300c6065c16680350066113423380391d09018e02d8f5a80c3015c37086e300c60e941cf80fd00c2000c44080690532089c178828324a2123c071406980c21b1436082a700d2123c06b4069801e019666e84d080c30f04384849300c201949ba80cc80cb1b8437180638026120c1e3801880c3003c0158cdd098d00ae37086e30026120c1e4802a806f00dc324801280bb107c20a8fa080af1b8c010400f8dc6003a02ac2530025006600f8018809b151c0264053872e0d040bb405188ba1aba026c54b1251012e36286fe807700ec3a04033850a00cc023c00b004100ce142801f006500fe001835106822b2a01ec013078e120a01dc003007a00ec1a783551112019c42f403d868a00ee01d800b0006070c45e8341113900ee001803b115e22341a3806710c100ee0018341115d00d60ac800e8063000c5be402d81fa012a010c03b0045)) (q (ReplayFast.packedGroup 3 0x943368efe8027070c7cd4011838600340008f9b0386002c00c854b00221b9c62c80090b3e47e401283a5045e07ea008c1c304120002007c00b03864b34013400d8016070c00640018386002c7e2800b03860004985400d99ba009a000c0190016011c00681c318720114000839f02820ddc87b8c32801b15442a5801719ba249a004c003001200340e18c90801b00340338003038649b2006c033007e002c55b40098036002c001806700662b82002c0190022003400286e100121abc0078f65009e1c5400992510aea3ed42008fca801f00240078019002214b40028709081a00841d28ec723be010c75a40098032) (q (ReplayFast.packedGroup 2 0x1c2a58f9a800f070c10481c30682325c63c84a5000e166c2d0859f1912002426e805302e60e7c30085a70fb6335415640078cee109c1178024800b0014007800d0002070c00c80470022013410486e7002600541d2822f073e07bc1bb8ccd248e166c2cf868300120e440288007015d005600580010386) (ReplayFast.packedGroup 0 0x18049000a00041a086d8800b00040e1800b003200340078005005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33939 : (runProg 6 (evenMask 217) (s33939,get4 s33939 0) p33939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h46 h54 h60 h64 h75 h79 h88 h94 h100 h114 h117 h124 h127 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s33939 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z6766,(R u1 Z4 1)⟩,⟨Z795,(R (R Z4893 u114 114) u127 127),Z795,Z795⟩,⟨Z1823,(R Z5367 u114 114),Z1823,Z1823⟩,⟨Z2616,(R Z5807 u117 117),Z2616,Z2616⟩⟩,⟨⟨Z184,(R Z4232 u114 114),(R Z7049 u75 75),Z184⟩,⟨Z968,(R Z5042 u114 114),Z968,Z968⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u54 Z2795 54),Z6052,(R u54 Z2795 54),(R u54 Z2795 54)⟩⟩,⟨⟨Z387,(R (R Z4512 u100 100) u127 127),Z7480,Z387⟩,⟨(R u121 Z1265 121),Z5138,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R Z5587 u100 100),Z2187,Z2187⟩,⟨(R (R u60 (R Z3092 u58 58) 60) u64 64),Z6284,(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R u60 (R Z3092 u58 58) 60) u64 64)⟩⟩,⟨⟨Z587,Z4791,Z7849,Z587⟩,⟨Z1568,(R Z5276 u127 127),Z1568,Z1568⟩,⟨Z2346,(R (R Z5689 u100 100) u117 117),Z2346,Z2346⟩,⟨Z3594,(R (R Z6530 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3988,(R (R Z6834 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4930,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1839,(R Z5389 u127 127),Z1839,Z1839⟩,⟨Z2651,(R Z5832 u117 117),Z2651,Z2651⟩⟩,⟨⟨Z264,Z4296,Z7153,Z264⟩,⟨(R (R Z1018 u88 88) u92 92),Z5065,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2024,(R (R Z5498 u114 114) u127 127),Z2024,Z2024⟩,⟨Z2878,Z6112,Z2878,Z2878⟩⟩,⟨⟨Z459,(R Z4618 u127 127),Z7615,Z459⟩,⟨(R Z1339 u94 94),Z5167,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2236,Z5608,Z2236,Z2236⟩,⟨Z3325,Z6350,Z3325,Z3325⟩⟩,⟨⟨Z631,Z4815,Z631,Z631⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5302 u114 114) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2407,Z5717,Z2407,Z2407⟩,⟨Z3665,Z6622,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,Z6876,(R u1 Z41 1)⟩,⟨Z879,(R Z4967 u100 100),Z879,Z879⟩,⟨(R Z1918 u117 117),(R Z5412 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2672,(R Z5863 u117 117),Z2672,Z2672⟩⟩,⟨⟨Z296,Z4350,(R (R (R Z7244 u24 24) u75 75) u88 88),Z296⟩,⟨Z1060,(R Z5087 u127 127),Z1060,Z1060⟩,⟨(R Z2077 u100 100),(R (R Z5531 u100 100) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2949 121),Z6164,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,Z4736,(R (R Z7713 u24 24) u88 88),Z486⟩,⟨(R u60 (R u28 Z1398 28) 60),(R Z5210 u100 100),(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,⟨(R u60 Z2252 60),(R Z5631 u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3390,Z6424,Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4843 u100 100) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨Z2459,(R (R Z5749 u117 117) u127 127),Z2459,Z2459⟩,⟨Z3737,Z6672,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4139,Z6941,(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,(R (R Z5001 u100 100) u127 127),Z928,Z928⟩,⟨Z1957,(R Z5439 u117 117),Z1957,Z1957⟩,⟨(R u54 Z2720 54),Z6002,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4446 u114 114),(R (R Z7349 u24 24) u88 88),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5119,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z5562 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6214 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z550,(R Z4762 u114 114),Z7810,Z550⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5251 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5660 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3498,Z6492,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R Z4867 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z5349,Z1789,Z1789⟩,⟨(R Z2503 u128 128),Z5780,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3805,Z6725,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z6791,(R u1 Z12 1)⟩,⟨Z799,Z4904,Z799,Z799⟩,⟨Z1827,Z5373,Z1827,Z1827⟩,⟨Z2634,(R (R Z5813 u117 117) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R Z191 u100 100),Z4255,Z7079,(R Z191 u100 100)⟩,⟨Z974,(R Z5047 u117 117),Z974,Z974⟩,⟨(R u7 Z1996 7),(R Z5475 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,Z6066,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z404 1),Z4562,(R (R Z7490 u24 24) u88 88),(R u1 Z404 1)⟩,⟨(R u121 Z1274 121),(R Z5144 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R Z5591 u100 100),Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6300,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z4795 u117 117),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1580,(R Z5281 u117 117),Z1580,Z1580⟩,⟨(R u126 Z2382 126),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,Z6580,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u100 100),Z6856,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4937,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,Z5394,Z1873,Z1873⟩,⟨Z2657,(R (R Z5839 u114 114) u117 117),Z2657,Z2657⟩⟩,⟨⟨Z270,(R Z4310 u127 127),Z7164,Z270⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5072 u127 127),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2047,(R (R Z5505 u117 117) u127 127),Z2047,Z2047⟩,⟨Z2910,(R (R Z6126 u24 24) u88 88),Z2910,Z2910⟩⟩,⟨⟨Z472,(R Z4658 u117 117),Z7628,Z472⟩,⟨(R u28 Z1347 28),(R Z5174 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2240 u75 75),Z5614,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3351,Z6374,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u79 79),Z4828,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5309 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,(R Z5726 u114 114),Z2425,Z2425⟩,⟨Z3692,Z6632,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4076 u100 100),Z6881,(R u65 Z62 65)⟩,⟨Z895,(R Z4975 u117 117),Z895,Z895⟩,⟨(R Z1922 u117 117),Z5420,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2678,Z5958,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z309 7),(R Z4366 u127 127),(R Z7267 u75 75),(R u7 Z309 7)⟩,⟨(R Z1074 u117 117),Z5093,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2081 u100 100),Z5535,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2953 121),(R Z6174 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z490,(R Z4747 u117 117),(R (R Z7719 u24 24) u88 88),Z490⟩,⟨(R u60 (R u28 Z1404 28) 60),Z5217,(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩,⟨(R u60 Z2258 60),(R (R Z5639 u114 114) u117 117),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3427,Z6436,Z3427,Z3427⟩⟩,⟨⟨Z682,(R (R Z4848 u100 100) u127 127),Z682,Z682⟩,⟨Z1729,(R Z5334 u114 114),Z1729,Z1729⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5757 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3754,Z6680,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4154,(R (R Z6983 u24 24) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z5017 u117 117),Z942,Z942⟩,⟨Z1965,(R Z5445 u100 100),Z1965,Z1965⟩,⟨Z2738,Z6018,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),(R Z4454 u117 117),(R (R Z7435 u24 24) u88 88),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5124,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,(R Z5568 u117 117),Z2140,Z2140⟩,⟨(R u60 (R u57 Z3020 57) 60),(R Z6224 u75 75),(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩,⟨⟨(R u28 Z554 28),Z4769,Z7814,(R u28 Z554 28)⟩,⟨Z1485,(R Z5255 u100 100),Z1485,Z1485⟩,⟨Z2310,(R (R Z5666 u100 100) u114 114),Z2310,Z2310⟩,⟨Z3505,(R (R Z6506 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z4873,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1803,(R Z5354 u100 100),Z1803,Z1803⟩,⟨Z2507,Z5791,Z2507,Z2507⟩,⟨Z3824,Z6733,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,Z6812,(R u1 Z17 1)⟩,⟨Z803,Z4911,Z803,Z803⟩,⟨Z1831,Z5379,Z1831,Z1831⟩,⟨Z2640,(R Z5822 u127 127),Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4270,(R (R Z7124 u24 24) u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5053 u117 117) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2012 71),(R Z5482 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2850,Z6084,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z422 65),(R Z4574 u117 117),(R (R Z7582 u24 24) u88 88),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5151 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R Z5595 u100 100),Z2210,Z2210⟩,⟨(R (R Z3233 u61 61) u64 64),Z6314,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4801 u100 100),Z599,Z599⟩,⟨(R (R Z1602 u79 79) u127 127),Z5287,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2390 126),(R Z5699 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,Z6600,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4022,Z6861,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4948 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5402 u127 127),Z1893,Z1893⟩,⟨Z2661,(R Z5847 u117 117),Z2661,Z2661⟩⟩,⟨⟨Z288,(R Z4322 u100 100),(R (R (R Z7191 u24 24) u75 75) u88 88),Z288⟩,⟨Z1038,Z5077,Z1038,Z1038⟩,⟨Z2055,(R Z5515 u114 114),Z2055,Z2055⟩,⟨(R (R Z2929 u88 88) u128 128),Z6142,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨Z478,(R (R Z4680 u114 114) u117 117),Z7663,Z478⟩,⟨Z1385,(R (R Z5182 u114 114) u127 127),Z1385,Z1385⟩,⟨Z2244,(R Z5619 u114 114),Z2244,Z2244⟩,⟨Z3372,Z6394,Z3372,Z3372⟩⟩,⟨⟨(R Z651 u79 79),Z4833,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),Z5316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,(R Z5737 u127 127),Z2432,Z2432⟩,⟨Z3712,Z6642,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4098 u114 114),Z6896,(R u65 Z66 65)⟩,⟨Z907,(R Z4987 u117 117),Z907,Z907⟩,⟨Z1928,(R Z5431 u100 100),Z1928,Z1928⟩,⟨(R u60 Z2684 60),Z5968,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u71 Z318 71),Z4390,(R Z7278 u75 75),(R u71 Z318 71)⟩,⟨(R u54 Z1083 54),Z5099,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2089 57),Z5544,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z6184 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,Z4752,(R (R Z7728 u24 24) u88 88),Z515⟩,⟨(R u60 (R u28 Z1409 28) 60),(R Z5235 u100 100),(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,⟨(R u60 Z2262 60),(R Z5646 u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3443,(R (R Z6452 u24 24) u88 88),Z3443,Z3443⟩⟩,⟨⟨Z693,(R Z4855 u117 117),Z693,Z693⟩,⟨(R (R Z1759 u100 100) u114 114),Z5341,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2482,(R Z5767 u127 127),Z2482,Z2482⟩,⟨Z3760,Z6692,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z160,(R Z4173 u117 117),(R (R Z6991 u24 24) u88 88),Z160⟩,⟨Z948,(R Z5023 u114 114),Z948,Z948⟩,⟨(R Z1974 u118 118),(R (R Z5450 u100 100) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6032,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4478 u100 100),(R (R Z7443 u24 24) u88 88),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5129 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5574 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6240,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4778 u114 114),Z7827,(R u28 Z558 28)⟩,⟨(R Z1496 u94 94),(R Z5262 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5673 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R (R Z6514 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z768,(R Z4879 u117 117),Z768,Z768⟩,⟨(R Z1814 u100 100),(R Z5358 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2547 121),(R Z5796 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3837,Z6743,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R (R Z6818 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R Z807 u79 79),Z4921,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1835,(R Z5384 u114 114),Z1835,Z1835⟩,⟨Z2645,(R (R Z5827 u114 114) u127 127),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4282,Z7146,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1000,(R Z5061 u100 100),Z1000,Z1000⟩,⟨(R u71 Z2019 71),(R Z5490 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6100,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z440,Z4595,Z7608,Z440⟩,⟨(R (R Z1313 u30 30) u58 58),Z5158,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,Z5600,Z2220,Z2220⟩,⟨Z3320,Z6334,Z3320,Z3320⟩⟩,⟨⟨Z620,(R Z4807 u114 114),Z620,Z620⟩,⟨Z1606,(R Z5294 u117 117),Z1606,Z1606⟩,⟨Z2396,(R (R Z5706 u100 100) u127 127),Z2396,Z2396⟩,⟨Z3649,Z6612,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4050,Z6867,(R u1 Z37 1)⟩,⟨Z859,Z4957,Z859,Z859⟩,⟨Z1898,(R (R Z5407 u114 114) u127 127),Z1898,Z1898⟩,⟨Z2665,(R (R Z5856 u114 114) u127 127),Z2665,Z2665⟩⟩,⟨⟨Z292,Z4338,(R (R (R Z7239 u24 24) u75 75) u88 88),Z292⟩,⟨Z1049,Z5081,Z1049,Z1049⟩,⟨Z2070,(R Z5524 u100 100),Z2070,Z2070⟩,⟨(R u57 Z2941 57),Z6156,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z482,(R Z4710 u117 117),(R (R Z7705 u24 24) u88 88),Z482⟩,⟨(R (R Z1391 u75 75) u92 92),Z5197,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u60 Z2248 60),(R Z5624 u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3384,(R (R Z6408 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4838 u100 100),Z657,Z657⟩,⟨(R u65 Z1701 65),Z5320,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5742 u114 114) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3719,Z6652,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4118 u127 127),(R Z6911 u75 75),(R u65 Z70 65)⟩,⟨(R Z914 u114 114),(R Z4995 u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u54 Z1940 54),Z5435,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2715 u100 100) u114 114),Z5984,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z325 71),Z4430,(R Z7288 u75 75),(R u71 Z325 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5115 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z5553 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z6200 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,Z4757,Z7799,Z546⟩,⟨(R u60 (R u28 Z1414 28) 60),(R Z5247 u100 100),(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩,⟨Z2281,(R Z5654 u100 100),Z2281,Z2281⟩,⟨Z3456,Z6472,Z3456,Z3456⟩⟩,⟨⟨(R Z703 u94 94),Z4861,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨Z2493,(R Z5774 u114 114),Z2493,Z2493⟩,⟨Z3776,Z6708,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z165,Z4194,Z7032,Z165⟩,⟨Z961,(R Z5032 u117 117),Z961,Z961⟩,⟨(R u7 Z1981 7),(R Z5458 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6042,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4490 u100 100) u114 114),Z7465,(R u71 Z365 71)⟩,⟨Z1235,(R Z5133 u100 100),Z1235,Z1235⟩,⟨Z2180,(R Z5580 u127 127),Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6260,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4787 u100 100),Z7837,(R u28 Z565 28)⟩,⟨Z1554,Z5270,Z1554,Z1554⟩,⟨Z2339,(R Z5680 u100 100),Z2339,Z2339⟩,⟨Z3585,(R (R Z6522 u24 24) u88 88),Z3585,Z3585⟩⟩,⟨⟨Z777,(R Z4888 u127 127),Z777,Z777⟩,⟨Z1819,Z5363,Z1819,Z1819⟩,⟨(R u54 Z2572 54),(R Z5802 u114 114),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3859,(R (R (R Z6753 u24 24) u75 75) u88 88),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z6767,(R u1 Z5 1)⟩,⟨Z796,(R Z4897 u127 127),Z796,Z796⟩,⟨Z1824,(R Z5369 u117 117),Z1824,Z1824⟩,⟨Z2619,Z5808,Z2619,Z2619⟩⟩,⟨⟨Z188,(R Z4238 u117 117),(R Z7050 u75 75),Z188⟩,⟨Z969,(R (R Z5043 u114 114) u117 117),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5467 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6056,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4528,Z7482,(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5139,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,(R Z5588 u100 100),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6292,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z590,Z4792,Z7851,Z590⟩,⟨Z1574,Z5277,Z1574,Z1574⟩,⟨Z2347,(R Z5690 u100 100),Z2347,Z2347⟩,⟨Z3595,(R (R Z6532 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3990,(R (R Z6835 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4931 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1843,Z5390,Z1843,Z1843⟩,⟨Z2652,(R (R Z5834 u117 117) u127 127),Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4298 u117 117),Z7155,Z267⟩,⟨(R Z1019 u88 88),Z5066,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2030,(R Z5499 u117 117),Z2030,Z2030⟩,⟨(R u54 Z2879 54),Z6118,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z467,(R Z4626 u114 114),Z7623,Z467⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5168 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2237 u75 75),Z5610,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3326,(R (R Z6358 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z632,(R Z4822 u117 117),Z632,Z632⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5303 u117 117),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2413,Z5718,Z2413,Z2413⟩,⟨Z3670,Z6624,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,Z6878,(R u1 Z42 1)⟩,⟨Z882,Z4968,Z882,Z882⟩,⟨Z1919,(R (R Z5414 u117 117) u127 127),Z1919,Z1919⟩,⟨(R u60 Z2674 60),(R (R Z5865 u117 117) u127 127),(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z297,(R Z4354 u117 117),(R (R (R Z7247 u24 24) u75 75) u88 88),Z297⟩,⟨Z1070,Z5089,Z1070,Z1070⟩,⟨(R Z2078 u100 100),Z5532,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2950 121),Z6166,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z487,Z4738,(R (R Z7714 u24 24) u88 88),Z487⟩,⟨(R u28 Z1399 28),Z5211,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2253,(R Z5632 u114 114),Z2253,Z2253⟩,⟨Z3422,Z6428,Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4844 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,(R Z5326 u127 127),Z1723,Z1723⟩,⟨Z2461,(R Z5751 u127 127),Z2461,Z2461⟩,⟨Z3738,Z6674,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4142 u100 100),Z6943,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z5006 u114 114),Z935,Z935⟩,⟨Z1959,Z5440,Z1959,Z1959⟩,⟨(R u54 Z2722 54),Z6010,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4447 u114 114),Z7373,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1145 7),Z5120,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5563,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6216 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,(R Z4764 u117 117),Z7811,Z551⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5252 u100 100) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5662 u100 100) u127 127),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3500,(R (R Z6500 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),Z4868,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z5351 u127 127),Z1790,Z1790⟩,⟨(R Z2504 u128 128),(R Z5783 u117 117),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3806,Z6726,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R (R Z6795 u24 24) u88 88),(R u1 Z14 1)⟩,⟨Z800,Z4905,Z800,Z800⟩,⟨Z1828,Z5375,Z1828,Z1828⟩,⟨Z2635,(R Z5815 u127 127),Z2635,Z2635⟩⟩,⟨⟨(R Z193 u100 100),Z4262,(R (R Z7119 u24 24) u88 88),(R Z193 u100 100)⟩,⟨(R u28 Z978 28),Z5048,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1997 7),Z5476,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,Z6068,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z405 1),(R Z4566 u114 114),(R (R Z7518 u24 24) u88 88),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),Z5145,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R Z5592 u100 100) u114 114),Z2198,Z2198⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6304,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4796,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1581,(R Z5284 u127 127),Z1581,Z1581⟩,⟨(R u126 Z2384 126),(R (R Z5695 u100 100) u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,Z6584,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4010,Z6857,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4938,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5396 u127 127),Z1879,Z1879⟩,⟨Z2658,(R Z5840 u114 114),Z2658,Z2658⟩⟩,⟨⟨Z271,Z4314,Z7167,Z271⟩,⟨Z1023,Z5073,Z1023,Z1023⟩,⟨Z2052,(R Z5509 u100 100),Z2052,Z2052⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z6128 u24 24) u88 88),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z473,(R Z4670 u127 127),(R (R Z7636 u24 24) u88 88),Z473⟩,⟨(R u28 Z1349 28),(R Z5178 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2241 u75 75),(R Z5616 u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3353,Z6380,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u79 79),Z4829,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5311 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2427,(R Z5731 u127 127),Z2427,Z2427⟩,⟨Z3707,Z6634,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R (R Z6890 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z901,(R Z4979 u100 100),Z901,Z901⟩,⟨(R Z1923 u117 117),Z5423,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u60 Z2680 60),Z5960,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4376 u100 100),(R Z7268 u75 75),(R u7 Z314 7)⟩,⟨(R Z1075 u117 117),Z5094,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2082 u100 100),Z5537,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2954 121),(R Z6176 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z491,Z4748,(R (R Z7723 u24 24) u88 88),Z491⟩,⟨(R u28 Z1405 28),(R Z5218 u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u60 Z2259 60),(R Z5640 u114 114),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3428,Z6440,Z3428,Z3428⟩⟩,⟨⟨Z683,Z4851,Z683,Z683⟩,⟨Z1734,(R Z5336 u117 117),Z1734,Z1734⟩,⟨(R (R Z2477 u46 46) u64 64),Z5758,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3756,Z6682,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4158,(R (R Z6985 u24 24) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z5018,Z943,Z943⟩,⟨Z1968,(R Z5447 u100 100),Z1968,Z1968⟩,⟨(R Z2745 u61 61),Z6022,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4456 u117 117),(R (R Z7436 u24 24) u88 88),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5126 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z5571 u127 127),Z2151,Z2151⟩,⟨(R u60 (R u57 Z3021 57) 60),(R Z6226 u75 75),(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩,⟨⟨Z555,(R Z4772 u100 100),Z7823,Z555⟩,⟨Z1487,(R (R Z5257 u100 100) u127 127),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5668 u100 100) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,(R (R Z6508 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R Z4875 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,(R Z5355 u100 100),Z1805,Z1805⟩,⟨(R u57 Z2509 57),(R Z5792 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3830,Z6735,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z6813,(R u1 Z18 1)⟩,⟨Z804,Z4912,Z804,Z804⟩,⟨Z1832,(R Z5381 u127 127),Z1832,Z1832⟩,⟨Z2642,(R Z5823 u114 114),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4274,(R (R Z7127 u24 24) u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R Z5055 u127 127),Z986,Z986⟩,⟨(R u71 Z2013 71),(R Z5484 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,Z6086,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z430 65),(R Z4586 u127 127),(R (R Z7584 u24 24) u88 88),(R u65 Z430 65)⟩,⟨Z1288,(R Z5153 u117 117),Z1288,Z1288⟩,⟨Z2212,(R (R Z5597 u100 100) u127 127),Z2212,Z2212⟩,⟨(R (R Z3234 u61 61) u64 64),Z6318,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z609,Z4802,Z609,Z609⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5288 u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z5701 u100 100) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,Z6602,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4026 u114 114),Z6864,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z4949,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5403 u114 114),Z1894,Z1894⟩,⟨Z2662,(R (R Z5849 u117 117) u127 127),Z2662,Z2662⟩⟩,⟨⟨Z289,Z4326,(R Z7197 u75 75),Z289⟩,⟨Z1044,Z5078,Z1044,Z1044⟩,⟨Z2058,(R Z5517 u117 117),Z2058,Z2058⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6148,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z479,(R Z4682 u114 114),Z7683,Z479⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5187 u117 117),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u60 Z2245 60),Z5620,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3373,Z6400,Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z4834 u117 117),Z652,Z652⟩,⟨(R u65 Z1695 65),Z5317,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,(R Z5738 u114 114),Z2438,Z2438⟩,⟨Z3713,Z6644,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R Z6902 u75 75),(R u65 Z67 65)⟩,⟨Z911,Z4988,Z911,Z911⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨(R u60 Z2686 60),Z5972,(R u60 Z2686 60),(R u60 Z2686 60)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4408 u117 117),(R Z7284 u75 75),(R u71 Z319 71)⟩,⟨Z1108,(R Z5101 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z5545 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R Z6188 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z517,Z4753,(R (R Z7729 u24 24) u88 88),Z517⟩,⟨(R u60 (R u28 Z1410 28) 60),Z5236,(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩,⟨Z2269,(R Z5647 u117 117),Z2269,Z2269⟩,⟨Z3451,Z6460,Z3451,Z3451⟩⟩,⟨⟨(R Z699 u94 94),Z4856,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5342,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2485,(R Z5768 u114 114),Z2485,Z2485⟩,⟨Z3762,Z6694,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z162,(R Z4174 u117 117),Z7018,Z162⟩,⟨Z950,Z5024,Z950,Z950⟩,⟨(R Z1975 u118 118),(R Z5451 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6034 u75 75),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4484 u100 100),Z7456,(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5130 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R (R Z5576 u114 114) u127 127),Z2171,Z2171⟩,⟨(R u57 Z3031 57),Z6244,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4780 u117 117),Z7828,(R u28 Z560 28)⟩,⟨(R Z1497 u94 94),(R Z5264 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2321 u61 61),(R (R Z5674 u100 100) u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3566,(R (R Z6516 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z770,(R Z4882 u127 127),Z770,Z770⟩,⟨(R Z1815 u100 100),(R (R Z5359 u100 100) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2548 121),(R Z5798 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3840,Z6744,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,Z6825,(R u65 Z22 65)⟩,⟨(R Z808 u79 79),Z4923,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1836,Z5385,Z1836,Z1836⟩,⟨Z2646,(R Z5828 u117 117),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4290 u114 114),Z7147,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1006,Z5062,Z1006,Z1006⟩,⟨(R u71 Z2021 71),(R Z5494 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6102 u75 75),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z452,(R Z4598 u114 114),Z7609,Z452⟩,⟨Z1322,(R Z5159 u114 114),Z1322,Z1322⟩,⟨Z2221,(R Z5602 u114 114),Z2221,Z2221⟩,⟨Z3321,Z6342,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4809 u117 117),Z621,Z621⟩,⟨(R u28 Z1612 28),(R Z5298 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2401,(R Z5711 u114 114),Z2401,Z2401⟩,⟨Z3651,Z6614,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4053,Z6869,(R u1 Z38 1)⟩,⟨Z864,(R Z4960 u114 114),Z864,Z864⟩,⟨Z1899,(R Z5408 u117 117),Z1899,Z1899⟩,⟨Z2666,(R (R Z5857 u114 114) u117 117),Z2666,Z2666⟩⟩,⟨⟨Z293,(R Z4346 u114 114),(R (R (R Z7240 u24 24) u75 75) u88 88),Z293⟩,⟨Z1050,(R Z5082 u114 114),Z1050,Z1050⟩,⟨Z2071,(R Z5525 u100 100),Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z6158,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,(R Z4712 u117 117),(R (R Z7707 u24 24) u88 88),Z483⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5202 u114 114),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2249,Z5625,Z2249,Z2249⟩,⟨Z3385,Z6416,Z3385,Z3385⟩⟩,⟨⟨Z663,(R Z4839 u100 100),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5321 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5744,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3722,Z6656,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R Z6912 u75 75),(R u65 Z71 65)⟩,⟨(R Z915 u114 114),(R (R Z4996 u100 100) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1951,Z5436,Z1951,Z1951⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R Z5986 u24 24) u88 88),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z326 71),Z4432,(R Z7292 u75 75),(R u71 Z326 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5116,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z5558 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),(R Z6202 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,Z4758,Z7801,Z547⟩,⟨(R u28 Z1415 28),(R Z5248 u100 100),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5656 u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3469,Z6476,Z3469,Z3469⟩⟩,⟨⟨(R Z704 u94 94),(R Z4862 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,(R Z5346 u114 114),Z1773,Z1773⟩,⟨Z2495,(R (R Z5775 u114 114) u117 117),Z2495,Z2495⟩,⟨Z3780,(R Z6714 u75 75),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z166,Z4214,(R Z7038 u75 75),Z166⟩,⟨Z964,(R Z5036 u114 114),Z964,Z964⟩,⟨(R u7 Z1984 7),(R Z5460 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6044,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4494 u100 100),Z7466,(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R (R Z5134 u100 100) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z5581 u117 117),Z2183,Z2183⟩,⟨(R u121 Z3060 121),Z6268,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4788,Z7843,(R u28 Z566 28)⟩,⟨Z1557,(R Z5271 u114 114),Z1557,Z1557⟩,⟨Z2342,(R (R Z5683 u100 100) u117 117),Z2342,Z2342⟩,⟨Z3589,(R (R Z6524 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z778,(R Z4889 u114 114),Z778,Z778⟩,⟨Z1820,Z5364,Z1820,Z1820⟩,⟨(R u54 Z2579 54),(R (R Z5803 u114 114) u117 117),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3860,(R Z6759 u75 75),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z6776,(R u1 Z6 1)⟩,⟨Z797,(R Z4898 u117 117),Z797,Z797⟩,⟨Z1825,Z5370,Z1825,Z1825⟩,⟨Z2623,(R Z5810 u127 127),Z2623,Z2623⟩⟩,⟨⟨(R Z189 u100 100),(R Z4240 u117 117),Z7077,(R Z189 u100 100)⟩,⟨Z970,(R Z5044 u114 114),Z970,Z970⟩,⟨(R u7 Z1993 7),(R Z5469 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,(R (R Z6058 u24 24) u88 88),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4544,Z7483,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5141,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5589 u100 100),Z2189,Z2189⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6296,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z4793 u114 114),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1577,Z5278,Z1577,Z1577⟩,⟨(R u126 Z2377 126),(R (R Z5692 u100 100) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,Z6570,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3994,(R (R Z6837 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z4933 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1844,(R Z5391 u114 114),Z1844,Z1844⟩,⟨Z2655,(R Z5836 u127 127),Z2655,Z2655⟩⟩,⟨⟨Z268,(R Z4299 u117 117),Z7158,Z268⟩,⟨(R Z1020 u92 92),(R Z5067 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2041,(R Z5502 u127 127),Z2041,Z2041⟩,⟨(R u54 Z2881 54),Z6120,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z469,(R Z4646 u127 127),Z7624,Z469⟩,⟨Z1341,(R Z5171 u127 127),Z1341,Z1341⟩,⟨(R Z2238 u75 75),(R Z5611 u114 114),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3328,(R (R Z6360 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z635,(R Z4826 u100 100),Z635,Z635⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5304,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2418,(R Z5719 u114 114),Z2418,Z2418⟩,⟨Z3689,Z6626,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,Z6879,(R u1 Z43 1)⟩,⟨Z891,Z4971,Z891,Z891⟩,⟨(R Z1920 u117 117),(R Z5416 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u60 Z2675 60),(R Z5867 u127 127),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4356 u117 117),(R Z7260 u75 75),(R u7 Z304 7)⟩,⟨(R Z1072 u117 117),(R Z5090 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2079 u100 100),Z5533,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2951 121),Z6168,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z488,Z4740,(R (R Z7715 u24 24) u88 88),Z488⟩,⟨(R u60 (R u28 Z1401 28) 60),Z5215,(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩,⟨(R u60 Z2254 60),(R Z5634 u117 117),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3424,Z6432,Z3424,Z3424⟩⟩,⟨⟨Z679,(R (R Z4845 u100 100) u117 117),Z679,Z679⟩,⟨Z1724,(R Z5328 u100 100),Z1724,Z1724⟩,⟨Z2463,Z5754,Z2463,Z2463⟩,⟨Z3739,Z6676,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4146,Z6974,(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z5007,Z938,Z938⟩,⟨Z1961,(R Z5442 u127 127),Z1961,Z1961⟩,⟨(R u54 Z2729 54),Z6014,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z334,(R Z4448 u114 114),Z7380,Z334⟩,⟨(R u7 Z1146 7),(R Z5121 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z5565 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z6218 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u28 Z552 28),Z4765,Z7812,(R u28 Z552 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5253 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5663 u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3501,(R (R Z6502 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),Z4869,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z5352 u100 100),Z1791,Z1791⟩,⟨(R Z2505 u128 128),(R (R Z5785 u117 117) u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3817,Z6727,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R (R Z6807 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z801,Z4908,Z801,Z801⟩,⟨Z1829,(R Z5376 u114 114),Z1829,Z1829⟩,⟨Z2637,(R Z5817 u114 114),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4263,(R (R Z7121 u24 24) u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z979 28),(R Z5050 u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2007 71),(R Z5477 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2842,Z6076,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R (R Z7520 u24 24) u88 88),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5148,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R Z5593 u100 100),Z2204,Z2204⟩,⟨Z3231,(R (R Z6306 u24 24) u88 88),Z3231,Z3231⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z4798 u127 127),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1584,Z5285,Z1584,Z1584⟩,⟨(R u126 Z2386 126),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z6588,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4012,Z6858,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4940 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5397 u114 114),Z1885,Z1885⟩,⟨Z2659,(R (R Z5842 u114 114) u127 127),Z2659,Z2659⟩⟩,⟨⟨Z286,Z4318,(R Z7176 u75 75),Z286⟩,⟨Z1027,Z5075,Z1027,Z1027⟩,⟨Z2053,Z5510,Z2053,Z2053⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6134,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z476,(R Z4674 u114 114),(R (R Z7639 u24 24) u88 88),Z476⟩,⟨Z1358,(R (R Z5179 u114 114) u117 117),Z1358,Z1358⟩,⟨Z2242,Z5617,Z2242,Z2242⟩,⟨Z3355,Z6382,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u79 79),Z4831,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1689 65),Z5314,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,(R Z5732 u114 114),Z2428,Z2428⟩,⟨Z3708,Z6636,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,Z6893,(R u65 Z64 65)⟩,⟨Z902,Z4982,Z902,Z902⟩,⟨Z1924,(R Z5425 u114 114),Z1924,Z1924⟩,⟨(R u60 Z2681 60),(R Z5962 u75 75),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u7 Z316 7),Z4382,(R Z7270 u75 75),(R u7 Z316 7)⟩,⟨Z1076,(R Z5096 u114 114),Z1076,Z1076⟩,⟨Z2083,(R Z5538 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z6178 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z492,(R Z4750 u127 127),(R (R Z7726 u24 24) u88 88),Z492⟩,⟨(R u28 Z1406 28),Z5228,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2260,(R (R Z5642 u114 114) u127 127),Z2260,Z2260⟩,⟨Z3430,Z6448,Z3430,Z3430⟩⟩,⟨⟨Z689,Z4852,Z689,Z689⟩,⟨Z1743,(R Z5339 u127 127),Z1743,Z1743⟩,⟨(R Z2479 u64 64),(R Z5760 u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3758,Z6688,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R Z4166 u114 114),(R (R Z6988 u24 24) u88 88),Z141⟩,⟨Z945,(R Z5020 u127 127),Z945,Z945⟩,⟨(R Z1971 u118 118),(R (R Z5448 u100 100) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6024,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4466 u127 127),(R (R Z7437 u24 24) u88 88),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5127 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5572 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u60 (R u57 Z3022 57) 60),(R Z6232 u75 75),(R u60 (R u57 Z3022 57) 60),(R u60 (R u57 Z3022 57) 60)⟩⟩,⟨⟨(R u28 Z556 28),Z4773,Z7825,(R u28 Z556 28)⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5669 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R (R Z6510 u24 24) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z4876,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,(R Z5356 u100 100),Z1808,Z1808⟩,⟨(R u57 Z2512 57),Z5793,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3833,Z6740,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3935,Z6814,(R u65 Z19 65)⟩,⟨(R Z805 u79 79),(R Z4915 u114 114),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1833,Z5382,Z1833,Z1833⟩,⟨Z2643,(R (R Z5824 u114 114) u117 117),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4276,Z7137,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z990 28),Z5058,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2016 71),(R Z5487 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,Z6092,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R (R Z7586 u24 24) u88 88),(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),(R Z5156 u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2213,Z5598,Z2213,Z2213⟩,⟨Z3318,Z6328,Z3318,Z3318⟩⟩,⟨⟨Z615,Z4803,Z615,Z615⟩,⟨(R (R Z1604 u79 79) u127 127),Z5289,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2393 126),(R (R Z5702 u100 100) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,Z6604,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4030,Z6865,Z35⟩,⟨(R u65 Z854 65),(R Z4951 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R (R Z5404 u114 114) u117 117),Z1895,Z1895⟩,⟨Z2663,(R Z5851 u127 127),Z2663,Z2663⟩⟩,⟨⟨Z290,Z4330,(R Z7198 u75 75),Z290⟩,⟨Z1046,Z5079,Z1046,Z1046⟩,⟨Z2059,(R Z5521 u100 100),Z2059,Z2059⟩,⟨(R u57 Z2939 57),Z6150,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z480,(R Z4684 u114 114),(R (R Z7701 u24 24) u88 88),Z480⟩,⟨(R Z1389 u92 92),(R (R Z5189 u117 117) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,(R Z5621 u117 117),Z2246,Z2246⟩,⟨Z3375,Z6404,Z3375,Z3375⟩⟩,⟨⟨Z653,Z4835,Z653,Z653⟩,⟨(R u65 Z1698 65),Z5318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u79 79),(R (R Z5739 u114 114) u117 117),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3715,Z6646,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R (R (R Z6906 u24 24) u75 75) u88 88),(R u65 Z68 65)⟩,⟨(R Z912 u114 114),(R Z4992 u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u54 Z1934 54),Z5433,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2699,Z5974,Z2699,Z2699⟩⟩,⟨⟨(R u71 Z321 71),(R Z4418 u127 127),(R Z7286 u75 75),(R u71 Z321 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5103 u100 100),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R Z5547 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2959 121),(R (R (R Z6190 u24 24) u75 75) u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z518,Z4755,Z7772,Z518⟩,⟨(R u60 (R u28 Z1412 28) 60),(R Z5241 u114 114),(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩,⟨Z2272,(R (R Z5649 u117 117) u127 127),Z2272,Z2272⟩,⟨Z3452,Z6464,Z3452,Z3452⟩⟩,⟨⟨(R Z701 u94 94),(R Z4858 u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5343,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2487,(R Z5770 u117 117),Z2487,Z2487⟩,⟨Z3763,Z6696,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R Z4176 u117 117),Z7028,Z163⟩,⟨Z952,(R Z5028 u127 127),Z952,Z952⟩,⟨(R Z1976 u118 118),Z5454,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6036 u75 75),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4486 u100 100),Z7463,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5131 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2175,(R Z5577 u117 117),Z2175,Z2175⟩,⟨(R u57 Z3032 57),Z6248,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4784,Z7830,(R u28 Z562 28)⟩,⟨(R Z1498 u94 94),Z5265,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2334,(R (R Z5676 u100 100) u117 117),Z2334,Z2334⟩,⟨Z3570,(R (R Z6518 u24 24) u88 88),Z3570,Z3570⟩⟩,⟨⟨Z771,(R Z4883 u114 114),Z771,Z771⟩,⟨(R Z1816 u100 100),(R Z5360 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u54 Z2561 54),Z5799,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3854,(R Z6749 u75 75),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R (R Z6831 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R Z809 u79 79),Z4926,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1837,(R Z5386 u117 117),Z1837,Z1837⟩,⟨Z2647,Z5829,Z2647,Z2647⟩⟩,⟨⟨Z247,(R Z4291 u114 114),Z7149,Z247⟩,⟨Z1012,Z5063,Z1012,Z1012⟩,⟨(R u71 Z2022 71),(R (R Z5495 u114 114) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6104 u75 75),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z453,Z4602,Z7610,Z453⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5161 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2223,(R Z5604 u117 117),Z2223,Z2223⟩,⟨Z3322,Z6344,Z3322,Z3322⟩⟩,⟨⟨Z623,Z4810,Z623,Z623⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5299 u114 114) u117 117),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2402,Z5712,Z2402,Z2402⟩,⟨Z3656,Z6616,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,Z6870,(R u1 Z39 1)⟩,⟨Z875,(R Z4962 u117 117),Z875,Z875⟩,⟨Z1902,Z5409,Z1902,Z1902⟩,⟨(R u60 Z2668 60),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z294,(R Z4347 u114 114),(R (R (R Z7241 u24 24) u75 75) u88 88),Z294⟩,⟨Z1051,(R Z5084 u117 117),Z1051,Z1051⟩,⟨Z2072,(R (R Z5526 u100 100) u114 114),Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z6160,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,(R (R Z4718 u117 117) u127 127),(R (R Z7708 u24 24) u88 88),Z484⟩,⟨(R Z1393 u75 75),(R Z5204 u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u60 Z2250 60),(R Z5626 u114 114),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3386,Z6418,Z3386,Z3386⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4840 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5322,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5746 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3733,Z6660,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,Z4130,Z6928,Z88⟩,⟨(R Z916 u114 114),(R Z4997 u100 100),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1952,(R Z5437 u114 114),Z1952,Z1952⟩,⟨(R (R Z2717 u100 100) u124 124),(R (R Z5988 u24 24) u88 88),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z328 71),Z4434,Z7302,(R u71 Z328 71)⟩,⟨Z1129,Z5117,Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z5559,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),(R Z6206 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4759,Z7808,Z548⟩,⟨Z1461,(R Z5249 u100 100),Z1461,Z1461⟩,⟨(R Z2290 u100 100),(R (R Z5657 u100 100) u114 114),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3471,Z6480,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R Z4864 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,Z5347,Z1787,Z1787⟩,⟨Z2498,(R Z5776 u114 114),Z2498,Z2498⟩,⟨Z3786,Z6718,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z179,Z4218,(R Z7040 u75 75),Z179⟩,⟨Z966,Z5037,Z966,Z966⟩,⟨(R u7 Z1986 7),(R Z5463 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6048,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4498 u100 100) u117 117),Z7472,(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z5135 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,(R (R Z5583 u117 117) u127 127),Z2185,Z2185⟩,⟨(R (R Z3069 u124 124) u127 127),Z6272,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z583,Z4789,Z7844,Z583⟩,⟨Z1560,(R Z5273 u117 117),Z1560,Z1560⟩,⟨Z2344,(R (R Z5686 u100 100) u127 127),Z2344,Z2344⟩,⟨Z3591,(R (R Z6526 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z779,(R (R Z4890 u114 114) u117 117),Z779,Z779⟩,⟨Z1821,Z5365,Z1821,Z1821⟩,⟨(R Z2584 u58 58),(R Z5804 u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3861,(R Z6760 u75 75),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z6789,(R u1 Z7 1)⟩,⟨Z798,(R (R Z4900 u117 117) u127 127),Z798,Z798⟩,⟨Z1826,(R Z5372 u127 127),Z1826,Z1826⟩,⟨Z2632,(R Z5811 u117 117),Z2632,Z2632⟩⟩,⟨⟨(R Z190 u100 100),Z4254,Z7078,(R Z190 u100 100)⟩,⟨Z973,(R (R Z5046 u114 114) u127 127),Z973,Z973⟩,⟨(R u7 Z1995 7),Z5474,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2827,(R (R Z6060 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),Z4554,Z7484,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z5142 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5590 u100 100),Z2194,Z2194⟩,⟨(R u126 Z3198 126),Z6298,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z594 u75 75),Z4794,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1579,(R Z5279 u114 114),Z1579,Z1579⟩,⟨(R u126 Z2380 126),(R (R Z5693 u100 100) u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3608,Z6576,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3998,(R (R Z6838 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4934,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5393 u117 117),Z1871,Z1871⟩,⟨Z2656,(R Z5838 u114 114),Z2656,Z2656⟩⟩,⟨⟨Z269,(R Z4300 u117 117),Z7163,Z269⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5069 u117 117),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2042,(R Z5503 u117 117),Z2042,Z2042⟩,⟨Z2884,Z6124,Z2884,Z2884⟩⟩,⟨⟨Z470,(R Z4650 u114 114),Z7627,Z470⟩,⟨(R u28 Z1346 28),(R Z5172 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2239 u75 75),(R Z5613 u117 117),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3337,Z6370,Z3337,Z3337⟩⟩,⟨⟨Z644,Z4827,Z644,Z644⟩,⟨Z1659,(R Z5307 u117 117),Z1659,Z1659⟩,⟨Z2420,(R Z5724 u127 127),Z2420,Z2420⟩,⟨Z3691,Z6628,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4074 u100 100),Z6880,(R u1 Z44 1)⟩,⟨Z892,(R Z4973 u114 114),Z892,Z892⟩,⟨(R Z1921 u117 117),(R Z5419 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u60 Z2677 60),(R (R Z5870 u117 117) u127 127),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u7 Z305 7),Z4358,(R Z7266 u75 75),(R u7 Z305 7)⟩,⟨(R Z1073 u117 117),Z5091,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2080,Z5534,Z2080,Z2080⟩,⟨(R u121 Z2952 121),(R Z6172 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z489,(R Z4745 u114 114),(R (R Z7717 u24 24) u88 88),Z489⟩,⟨(R u60 (R u28 Z1403 28) 60),(R Z5216 u114 114),(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩,⟨(R u60 Z2256 60),(R Z5638 u114 114),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3425,Z6434,Z3425,Z3425⟩⟩,⟨⟨Z680,(R Z4846 u100 100),Z680,Z680⟩,⟨Z1726,Z5332,Z1726,Z1726⟩,⟨Z2472,Z5756,Z2472,Z2472⟩,⟨Z3741,Z6678,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4150,Z6977,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z5015 u114 114),Z940,Z940⟩,⟨Z1963,(R Z5444 u100 100),Z1963,Z1963⟩,⟨Z2735,Z6016,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4450,Z7392,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5123 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z5566 u114 114),Z2136,Z2136⟩,⟨(R u60 (R u57 Z3019 57) 60),(R Z6220 u75 75),(R u60 (R u57 Z3019 57) 60),(R u60 (R u57 Z3019 57) 60)⟩⟩,⟨⟨Z553,(R Z4767 u127 127),Z7813,Z553⟩,⟨Z1484,(R (R Z5254 u100 100) u117 117),Z1484,Z1484⟩,⟨Z2295,(R Z5665 u100 100),Z2295,Z2295⟩,⟨Z3503,(R (R Z6504 u24 24) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),(R Z4870 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1802,(R Z5353 u100 100),Z1802,Z1802⟩,⟨(R Z2506 u128 128),(R Z5790 u114 114),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3823,(R Z6731 u75 75),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z6810,(R u1 Z16 1)⟩,⟨Z802,(R Z4909 u100 100),Z802,Z802⟩,⟨Z1830,(R Z5378 u117 117),Z1830,Z1830⟩,⟨Z2638,Z5820,Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4266 u100 100),(R (R Z7123 u24 24) u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,(R Z5051 u117 117),Z980,Z980⟩,⟨(R u71 Z2010 71),(R Z5480 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2843,Z6080,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z421 65),Z4572,(R (R Z7567 u24 24) u88 88),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5150,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R (R Z5594 u100 100) u117 117),Z2207,Z2207⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6308 u24 24) u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),Z4800,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1590,(R Z5286 u114 114),Z1590,Z1590⟩,⟨(R u126 Z2388 126),(R (R Z5698 u100 100) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3632,Z6592,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,Z6859,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4946 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5399 u117 117),Z1888,Z1888⟩,⟨Z2660,Z5844,Z2660,Z2660⟩⟩,⟨⟨Z287,Z4319,(R Z7183 u75 75),Z287⟩,⟨Z1032,(R Z5076 u100 100),Z1032,Z1032⟩,⟨Z2054,Z5513,Z2054,Z2054⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6138,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z477,(R (R Z4678 u114 114) u117 117),(R (R Z7641 u24 24) u88 88),Z477⟩,⟨Z1378,(R Z5180 u114 114),Z1378,Z1378⟩,⟨Z2243,Z5618,Z2243,Z2243⟩,⟨Z3357,Z6392,Z3357,Z3357⟩⟩,⟨⟨Z650,(R Z4832 u114 114),Z650,Z650⟩,⟨(R u65 Z1692 65),(R Z5315 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z5735,Z2429,Z2429⟩,⟨Z3710,Z6638,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,Z6895,(R u65 Z65 65)⟩,⟨Z904,(R Z4985 u114 114),Z904,Z904⟩,⟨Z1925,(R Z5427 u117 117),Z1925,Z1925⟩,⟨(R u60 Z2683 60),(R Z5964 u75 75),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u7 Z317 7),Z4386,(R Z7275 u75 75),(R u7 Z317 7)⟩,⟨Z1082,(R Z5098 u117 117),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5541 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R Z6180 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4751,(R (R Z7727 u24 24) u88 88),Z514⟩,⟨(R u60 (R u28 Z1407 28) 60),(R Z5231 u117 117),(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩,⟨(R u60 Z2261 60),(R Z5643 u117 117),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3441,(R (R Z6450 u24 24) u88 88),Z3441,Z3441⟩⟩,⟨⟨Z691,(R Z4853 u114 114),Z691,Z691⟩,⟨Z1756,(R Z5340 u100 100),Z1756,Z1756⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5764 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3759,Z6690,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,Z4170,(R (R Z6990 u24 24) u88 88),Z159⟩,⟨Z947,Z5022,Z947,Z947⟩,⟨(R Z1973 u118 118),(R Z5449 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6030,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4474 u100 100),(R (R Z7440 u24 24) u88 88),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5128 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5573 u114 114) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6236,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z557,Z4774,Z7826,Z557⟩,⟨(R Z1495 u94 94),Z5260,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5672 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,(R (R Z6512 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z758,(R Z4877 u114 114),Z758,Z758⟩,⟨(R Z1813 u100 100),(R (R Z5357 u100 100) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2518 57),(R Z5795 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3835,Z6741,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3974,Z6815,(R u65 Z20 65)⟩,⟨(R Z806 u79 79),(R Z4917 u117 117),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1834,Z5383,Z1834,Z1834⟩,⟨Z2644,(R Z5825 u114 114),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4278,Z7145,(R u71 (R u65 Z231 65) 71)⟩,⟨Z999,Z5059,Z999,Z999⟩,⟨(R u71 Z2018 71),(R Z5488 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,Z6094,Z2858,Z2858⟩⟩,⟨⟨(R Z436 u75 75),Z4594,(R (R Z7587 u24 24) u88 88),(R Z436 u75 75)⟩,⟨(R u28 Z1302 28),Z5157,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2217,Z5599,Z2217,Z2217⟩,⟨Z3319,Z6332,Z3319,Z3319⟩⟩,⟨⟨Z618,Z4804,Z618,Z618⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5292 u114 114),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u126 Z2394 126),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,Z6610,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u127 127),Z6866,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4955,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5405 u114 114),Z1897,Z1897⟩,⟨Z2664,(R Z5854 u114 114),Z2664,Z2664⟩⟩,⟨⟨Z291,Z4334,(R Z7224 u75 75),Z291⟩,⟨Z1047,Z5080,Z1047,Z1047⟩,⟨Z2064,(R Z5522 u100 100),Z2064,Z2064⟩,⟨(R u57 Z2940 57),Z6154,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,(R Z4706 u127 127),(R (R Z7704 u24 24) u88 88),Z481⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5196 u100 100),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2247,Z5622,Z2247,Z2247⟩,⟨Z3382,(R (R Z6406 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4837 u127 127),Z654,Z654⟩,⟨(R u65 Z1700 65),Z5319,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5740 u114 114),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3716,Z6648,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4106 u117 117),(R Z6909 u75 75),(R u65 Z69 65)⟩,⟨(R Z913 u114 114),(R Z4994 u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1937,Z5434,Z1937,Z1937⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z5978,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4422 u100 100),(R Z7287 u75 75),(R u71 Z322 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5111 u117 117),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5551,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),(R (R (R Z6192 u24 24) u75 75) u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z519,(R Z4756 u100 100),Z7798,Z519⟩,⟨(R u60 (R u28 Z1413 28) 60),(R Z5243 u117 117),(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩,⟨Z2275,(R Z5651 u127 127),Z2275,Z2275⟩,⟨Z3454,Z6468,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u94 94),Z4859,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5344,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2489,Z5771,Z2489,Z2489⟩,⟨Z3775,Z6700,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z164,(R Z4186 u127 127),Z7031,Z164⟩,⟨Z958,Z5031,Z958,Z958⟩,⟨Z1977,Z5457,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6040,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4488 u100 100),Z7464,(R u71 Z364 71)⟩,⟨(R Z1177 u88 88),(R (R Z5132 u100 100) u114 114),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2177,Z5578,Z2177,Z2177⟩,⟨(R u121 Z3058 121),(R (R Z6252 u24 24) u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4786,Z7832,(R u28 Z563 28)⟩,⟨Z1553,(R Z5267 u127 127),Z1553,Z1553⟩,⟨Z2336,(R (R Z5679 u100 100) u127 127),Z2336,Z2336⟩,⟨Z3581,(R (R Z6520 u24 24) u88 88),Z3581,Z3581⟩⟩,⟨⟨Z774,(R Z4885 u117 117),Z774,Z774⟩,⟨Z1817,(R (R Z5362 u100 100) u127 127),Z1817,Z1817⟩,⟨(R u54 Z2566 54),(R Z5801 u127 127),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3858,(R Z6752 u75 75),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3986,(R (R Z6833 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z811,Z4928,Z811,Z811⟩,⟨Z1838,Z5387,Z1838,Z1838⟩,⟨Z2649,(R Z5831 u127 127),Z2649,Z2649⟩⟩,⟨⟨Z261,Z4294,Z7150,Z261⟩,⟨(R (R Z1017 u88 88) u92 92),Z5064,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u71 Z2023 71),(R Z5496 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6108,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z456,Z4603,Z7614,Z456⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5164 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2232,Z5605,Z2232,Z2232⟩,⟨Z3324,Z6348,Z3324,Z3324⟩⟩,⟨⟨Z625,(R Z4814 u100 100),Z625,Z625⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5300 u114 114),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2404,Z5714,Z2404,Z2404⟩,⟨Z3663,Z6618,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4058,Z6874,(R u1 Z40 1)⟩,⟨Z877,Z4966,Z877,Z877⟩,⟨Z1908,(R Z5411 u127 127),Z1908,Z1908⟩,⟨(R u60 Z2671 60),(R (R Z5861 u114 114) u127 127),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨Z295,(R Z4348 u114 114),(R (R (R Z7243 u24 24) u75 75) u88 88),Z295⟩,⟨Z1054,Z5085,Z1054,Z1054⟩,⟨Z2076,(R (R Z5528 u100 100) u117 117),Z2076,Z2076⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6162,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z485,Z4733,(R (R Z7712 u24 24) u88 88),Z485⟩,⟨(R u28 Z1395 28),Z5205,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2251,(R Z5628 u117 117),Z2251,Z2251⟩,⟨Z3388,Z6420,Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4842 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1706,(R Z5323 u117 117),Z1706,Z1706⟩,⟨Z2454,(R Z5747 u117 117),Z2454,Z2454⟩,⟨Z3735,Z6664,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R (R Z6935 u24 24) u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R (R Z4998 u100 100) u117 117),Z917,Z917⟩,⟨Z1954,Z5438,Z1954,Z1954⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z5998,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4445 u114 114),(R (R Z7346 u24 24) u88 88),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5118,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5561,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2964 121),(R Z6212 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4761,Z7809,(R u28 Z549 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5250 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2291 u124 124),(R (R Z5659 u100 100) u117 117),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3472,Z6484,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),Z4865,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5348 u117 117),Z1788,Z1788⟩,⟨(R Z2501 u128 128),(R (R Z5778 u114 114) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3789,Z6723,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z181,(R Z4230 u114 114),(R Z7048 u75 75),Z181⟩,⟨Z967,(R Z5038 u117 117),Z967,Z967⟩,⟨(R u7 Z1987 7),Z5464,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6050,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4510 u100 100) u127 127),Z7477,(R Z386 u88 88)⟩,⟨(R u57 Z1254 57),(R (R Z5137 u100 100) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2186,(R Z5585 u127 127),Z2186,Z2186⟩,⟨(R u60 (R u28 Z3091 28) 60),Z6276,(R u60 (R u28 Z3091 28) 60),(R u60 (R u28 Z3091 28) 60)⟩⟩,⟨⟨Z585,Z4790,Z7847,Z585⟩,⟨Z1566,Z5274,Z1566,Z1566⟩,⟨Z2345,(R (R Z5687 u100 100) u114 114),Z2345,Z2345⟩,⟨Z3593,(R (R Z6528 u24 24) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z780,(R Z4891 u114 114),Z780,Z780⟩,⟨Z1822,Z5366,Z1822,Z1822⟩,⟨Z2613,(R (R Z5806 u114 114) u127 127),Z2613,Z2613⟩,⟨Z3862,(R Z6761 u75 75),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33939 ok33939)
